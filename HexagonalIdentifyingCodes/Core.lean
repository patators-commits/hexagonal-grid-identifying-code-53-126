module

public import HexagonalIdentifyingCodes.Defs
public import Mathlib.Algebra.Order.CompleteField
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace HexagonalIdentifyingCodes

open Filter

section Hex126

set_option maxHeartbeats 0
set_option maxRecDepth 10000

abbrev P := ℤ × ℤ

def raw (p : P) : ℤ :=
  3 * p.1 + 23 * p.2

def tag (p : P) : ℤ :=
  raw p % 126

def idx (p : P) : ℕ :=
  (tag p).toNat

def marked (k : ℤ) : Bool :=
  Nat.testBit 23330643997836598879720661231969289445 k.toNat

def hexCode126 : Set P :=
  {p | marked (tag p) = true}

lemma idx_spec (p : P) :
    (idx p : ℤ) = tag p ∧ idx p < 126 := by
  unfold idx tag
  omega

lemma even_mod (z : ℤ) :
    Even z ↔ z % 2 = 0 := by
  constructor
  · rintro ⟨r, hr⟩
    omega
  · intro h
    exact ⟨z / 2, by omega⟩

lemma tag_shift (p q : P) (d : ℤ)
    (h : raw q = raw p + d) :
    tag q = (tag p + d) % 126 := by
  unfold tag
  rw [h, Int.add_emod (raw p) d 126,
    Int.add_emod (raw p % 126) d 126,
    Int.emod_emod]

lemma tag_parity (x y : ℤ) :
    tag (x, y) % 2 = (x + y) % 2 := by
  have h :
      tag (x, y) + 126 * (raw (x, y) / 126) =
        3 * x + 23 * y :=
    Int.emod_add_mul_ediv (raw (x, y)) 126
  omega

lemma narrow {p q : P} (h : tag p = tag q)
    (lo : -126 < raw p - raw q)
    (hi : raw p - raw q < 126) :
    raw p = raw q := by
  have hp :
      tag p + 126 * (raw p / 126) = raw p :=
    Int.emod_add_mul_ediv (raw p) 126
  have hq :
      tag q + 126 * (raw q / 126) = raw q :=
    Int.emod_add_mul_ediv (raw q) 126
  have hd : raw p / 126 = raw q / 126 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl | hl <;> omega
  omega


def points (p : P) : List P :=
  [p,
   (p.1 + 1, p.2),
   (p.1 - 1, p.2),
   (p.1, if (p.1 + p.2) % 2 = 0
     then p.2 + 1 else p.2 - 1)]

lemma points_iff (p q : P) :
    q ∈ closedNbhd p ↔ q ∈ points p := by
  rcases p with ⟨x, y⟩
  rcases q with ⟨a, b⟩
  change ((a, b) = (x, y) ∨ hexGrid.Adj (x, y) (a, b)) ↔ _
  simp only [hexGrid, SimpleGraph.fromRel, ne_eq,
    Prod.mk.injEq, even_mod, points,
    List.mem_cons, List.not_mem_nil, or_false]
  split <;> omega

lemma near_symm {p q : P}
    (h : q ∈ closedNbhd p) :
    p ∈ closedNbhd q := by
  change q = p ∨ hexGrid.Adj p q at h
  change p = q ∨ hexGrid.Adj q p
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr h.symm

lemma near_bounds {p w : P}
    (h : w ∈ closedNbhd p) :
    p.1 - 1 ≤ w.1 ∧ w.1 ≤ p.1 + 1 ∧
    p.2 - 1 ≤ w.2 ∧ w.2 ≤ p.2 + 1 := by
  have hm := (points_iff p w).mp h
  rcases p with ⟨x, y⟩
  rcases w with ⟨a, b⟩
  simp only [points, List.mem_cons, List.not_mem_nil,
    or_false, Prod.mk.injEq] at hm
  split at hm <;> omega

lemma center_unique {p q w : P}
    (ht : tag p = tag q)
    (hp : w ∈ closedNbhd p)
    (hq : w ∈ closedNbhd q) :
    p = q := by
  have bp := near_bounds hp
  have bq := near_bounds hq
  have hr : raw p = raw q := by
    apply narrow ht
    · unfold raw
      omega
    · unfold raw
      omega
  unfold raw at hr
  have hy : p.2 = q.2 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hl | hl <;> omega
  exact Prod.ext (by omega) hy


def slots (k : ℤ) : List ℤ :=
  [k,
   (k + 3) % 126,
   (k + (-3)) % 126,
   if k % 2 = 0 then (k + 23) % 126
   else (k + (-23)) % 126]

lemma map_points (p : P) :
    (points p).map tag = slots (tag p) := by
  rcases p with ⟨x, y⟩
  have hr := tag_shift (x, y) (x + 1, y) 3
    (by dsimp only [raw]; omega)
  have hl := tag_shift (x, y) (x - 1, y) (-3)
    (by dsimp only [raw]; omega)
  have hu := tag_shift (x, y) (x, y + 1) 23
    (by dsimp only [raw]; omega)
  have hd := tag_shift (x, y) (x, y - 1) (-23)
    (by dsimp only [raw]; omega)
  simp only [points, List.map_cons, List.map_nil,
    slots, hr, hl, tag_parity]
  by_cases h : (x + y) % 2 = 0
  · simp only [if_pos h, hu]
  · simp only [if_neg h, hd]

def visible (k : ℤ) : List ℤ :=
  (slots k).filter marked

lemma mem_visible (p : P) (t : ℤ) :
    t ∈ visible (tag p) ↔
      ∃ w ∈ closedNbhd p ∩ hexCode126, tag w = t := by
  rw [visible, List.mem_filter, ← map_points p, List.mem_map]
  constructor
  · rintro ⟨⟨w, hw, rfl⟩, hm⟩
    exact ⟨w, ⟨(points_iff p w).mpr hw, hm⟩, rfl⟩
  · rintro ⟨w, ⟨hw, hm⟩, rfl⟩
    exact ⟨⟨w, (points_iff p w).mp hw, rfl⟩, hm⟩


def included (a b : ℤ) : Bool :=
  (visible a).all fun t => decide (t ∈ visible b)

def separationTest (a : ℤ) : Bool :=
  (visible a).all fun t =>
    (slots t).all fun b =>
      decide (included a b = true →
        included b a = true → a = b)

lemma coverage_certificate :
    (List.range 126).all
      (fun i => decide (visible (i : ℤ) ≠ [])) = true := by
  decide +kernel

lemma separation_certificate :
    (List.range 126).all
      (fun i => separationTest (i : ℤ)) = true := by
  decide +kernel

lemma visible_nonempty (p : P) :
    ∃ t, t ∈ visible (tag p) := by
  have h : decide (visible (idx p : ℤ) ≠ []) = true :=
    List.all_eq_true.mp coverage_certificate (idx p)
      (List.mem_range.mpr (idx_spec p).2)
  have hn : visible (idx p : ℤ) ≠ [] :=
    of_decide_eq_true h
  rw [(idx_spec p).1] at hn
  generalize visible (tag p) = l at hn ⊢
  cases l with
  | nil => exact (hn rfl).elim
  | cons a l => exact ⟨a, by simp⟩

lemma dominated (p : P) :
    (closedNbhd p ∩ hexCode126).Nonempty := by
  obtain ⟨t, ht⟩ := visible_nonempty p
  obtain ⟨w, hw, _⟩ := (mem_visible p t).mp ht
  exact ⟨w, hw⟩

lemma included_of_eq {p q : P}
    (h : closedNbhd p ∩ hexCode126 =
      closedNbhd q ∩ hexCode126) :
    included (tag p) (tag q) = true := by
  unfold included
  apply List.all_eq_true.mpr
  intro t ht
  apply decide_eq_true
  apply (mem_visible q t).mpr
  rw [← h]
  exact (mem_visible p t).mp ht

lemma separation_at (p : P) :
    separationTest (tag p) = true := by
  have h : separationTest (idx p : ℤ) = true :=
    List.all_eq_true.mp separation_certificate (idx p)
      (List.mem_range.mpr (idx_spec p).2)
  rw [(idx_spec p).1] at h
  exact h

lemma identifying : IsIdentifyingCode hexCode126 := by
  refine ⟨dominated, ?_⟩
  intro p q he
  obtain ⟨w, hw⟩ := dominated p
  have hwq : w ∈ closedNbhd q ∩ hexCode126 := by
    rw [← he]
    exact hw
  have hwp : tag w ∈ visible (tag p) :=
    (mem_visible p (tag w)).mpr ⟨w, hw, rfl⟩
  have hqw : tag q ∈ slots (tag w) := by
    rw [← map_points w]
    exact List.mem_map.mpr
      ⟨q, (points_iff w q).mp (near_symm hwq.1), rfl⟩
  have hs := separation_at p
  unfold separationTest at hs
  have hs₁ := List.all_eq_true.mp hs (tag w) hwp
  have hs₂ := List.all_eq_true.mp hs₁ (tag q) hqw
  have hsep :
      included (tag p) (tag q) = true →
      included (tag q) (tag p) = true →
      tag p = tag q :=
    of_decide_eq_true hs₂
  have ht := hsep (included_of_eq he) (included_of_eq he.symm)
  exact center_unique ht hw.1 hwq.1


def palette : Finset ℕ :=
  (Finset.range 126).filter fun i => marked (i : ℤ) = true

lemma palette_card : palette.card = 53 := by
  decide +kernel


noncomputable def box (n : ℕ) : Finset P :=
  Finset.Icc (-(n : ℤ)) (n : ℤ) ×ˢ
    Finset.Icc (-(n : ℤ)) (n : ℤ)

noncomputable def pieces (n : ℕ) : Finset P :=
  (box n).filter fun p => marked (tag p) = true

lemma mem_box (p : P) (n : ℕ) :
    p ∈ box n ↔
      (-(n : ℤ) ≤ p.1 ∧ p.1 ≤ (n : ℤ)) ∧
      (-(n : ℤ) ≤ p.2 ∧ p.2 ≤ (n : ℤ)) := by
  simp only [box, Finset.mem_product, Finset.mem_Icc]

lemma box_card (n : ℕ) :
    (box n).card = (2 * n + 1) ^ 2 := by
  have hc :
      (Finset.Icc (-(n : ℤ)) (n : ℤ)).card = 2 * n + 1 := by
    rw [Int.card_Icc]
    omega
  rw [box, Finset.card_product, hc, pow_two]

lemma count_eq (n : ℕ) :
    (hexCode126 ∩
      (Set.Icc (-(n : ℤ)) n ×ˢ
       Set.Icc (-(n : ℤ)) n)).ncard =
      (pieces n).card := by
  have he :
      hexCode126 ∩
        (Set.Icc (-(n : ℤ)) n ×ˢ
         Set.Icc (-(n : ℤ)) n) =
        (↑(pieces n) : Set P) := by
    apply Set.ext
    intro p
    change
      (marked (tag p) = true ∧
        ((-(n : ℤ) ≤ p.1 ∧ p.1 ≤ (n : ℤ)) ∧
         (-(n : ℤ) ≤ p.2 ∧ p.2 ≤ (n : ℤ)))) ↔
      p ∈ pieces n
    rw [pieces, Finset.mem_filter, mem_box]
    exact and_comm
  rw [he]
  simp


def encodePair (z : P × ℕ) : P × ℕ :=
  ((z.1.1 + 8 * (z.2 : ℤ),
    z.1.2 - (z.2 : ℤ)), idx z.1)

lemma encode_inj {p q : P} {i j : ℕ}
    (hi : i < 126) (hj : j < 126)
    (he : encodePair (p, i) = encodePair (q, j)) :
    (p, i) = (q, j) := by
  simp only [encodePair, Prod.mk.injEq] at he
  obtain ⟨⟨hx, hy⟩, hk⟩ := he
  have ht : tag p = tag q := by
    rw [← (idx_spec p).1, ← (idx_spec q).1, hk]
  have hd :
      raw p - raw q = (j : ℤ) - (i : ℤ) := by
    unfold raw
    linarith only [hx, hy]
  have hr : raw p = raw q :=
    narrow ht (by omega) (by omega)
  have hij : i = j := by omega
  subst j
  apply Prod.ext
  · change p = q
    exact Prod.ext (by omega) (by omega)
  · rfl

lemma count_estimate (n : ℕ) :
    (pieces n).card * 126 ≤
      (2 * (n + 1000) + 1) ^ 2 * 53 := by
  have hc :
      (pieces n ×ˢ Finset.range 126).card ≤
      (box (n + 1000) ×ˢ palette).card := by
    refine Finset.card_le_card_of_injOn encodePair ?_ ?_
    · rintro ⟨p, i⟩ hi
      change (p, i) ∈ pieces n ×ˢ Finset.range 126 at hi
      simp only [Finset.mem_product, pieces, Finset.mem_filter,
        mem_box, Finset.mem_range] at hi
      change encodePair (p, i) ∈ box (n + 1000) ×ˢ palette
      apply Finset.mem_product.mpr
      constructor
      · rw [mem_box]
        dsimp only [encodePair]
        omega
      · change idx p ∈ palette
        rw [palette, Finset.mem_filter, Finset.mem_range,
          (idx_spec p).1]
        exact ⟨(idx_spec p).2, hi.1.2⟩
    · rintro ⟨p, i⟩ hi ⟨q, j⟩ hj he
      change (p, i) ∈ pieces n ×ˢ Finset.range 126 at hi
      change (q, j) ∈ pieces n ×ˢ Finset.range 126 at hj
      simp only [Finset.mem_product, Finset.mem_range] at hi hj
      exact encode_inj hi.2 hj.2 he
  simpa only [Finset.card_product, Finset.card_range,
    box_card, palette_card] using hc


noncomputable def fracAt (n : ℕ) : ℝ :=
  ((pieces n).card : ℝ) / (2 * (n : ℝ) + 1) ^ 2

lemma count_real (n : ℕ) :
    ((pieces n).card : ℝ) * 126 ≤
      (2 * ((n : ℝ) + 1000) + 1) ^ 2 * 53 := by
  exact_mod_cast count_estimate n

lemma eventual_bound (b : ℝ)
    (hb : (53 : ℝ) / 126 < b) :
    ∀ᶠ n : ℕ in atTop, fracAt n ≤ b := by
  have hd : 0 < b - 53 / 126 := sub_pos.mpr hb
  obtain ⟨N, hN⟩ :=
    exists_nat_gt ((2000000 : ℝ) / (b - 53 / 126))
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn0 : 0 ≤ (n : ℝ) := by positivity
  have hNn : (N : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hn
  have hbig :
      (2000000 : ℝ) / (b - 53 / 126) ≤
        2 * (n : ℝ) + 1 := by
    linarith only [hN, hNn, hn0]
  have hside : (0 : ℝ) ≤ 2 * (n : ℝ) + 1 := by
    positivity
  have hmul :=
    mul_le_mul_of_nonneg_right
      ((div_le_iff₀ hd).mp hbig) hside
  have hsq : 0 < (2 * (n : ℝ) + 1) ^ 2 := by
    positivity
  have hc := count_real n
  unfold fracAt
  apply (div_le_iff₀ hsq).mpr
  calc
    ((pieces n).card : ℝ)
        ≤ 53 / 126 * (2 * (n : ℝ) + 1) ^ 2 +
          2000000 * (2 * (n : ℝ) + 1) := by
            ring_nf at hc ⊢
            linarith only [hc, hn0]
    _ ≤ 53 / 126 * (2 * (n : ℝ) + 1) ^ 2 +
          ((2 * (n : ℝ) + 1) * (b - 53 / 126)) *
            (2 * (n : ℝ) + 1) :=
          add_le_add le_rfl hmul
    _ = b * (2 * (n : ℝ) + 1) ^ 2 := by
          ring

lemma density :
    upperDensity hexCode126 ≤ (53 : ℝ) / 126 := by
  unfold upperDensity
  simp only [count_eq]
  try push_cast
  change
    sInf {b : ℝ | ∀ᶠ n : ℕ in atTop, fracAt n ≤ b} ≤
      (53 : ℝ) / 126
  have hbd :
      BddBelow {b : ℝ | ∀ᶠ n : ℕ in atTop, fracAt n ≤ b} := by
    refine ⟨0, ?_⟩
    intro b hb
    change ∀ᶠ n : ℕ in atTop, fracAt n ≤ b at hb
    obtain ⟨n, hn⟩ := hb.exists
    have hn0 : 0 ≤ fracAt n := by
      unfold fracAt
      positivity
    exact hn0.trans hn
  by_contra h
  obtain ⟨b, hb, hlt⟩ := exists_between (lt_of_not_ge h)
  have hm :
      b ∈ {a : ℝ | ∀ᶠ n : ℕ in atTop, fracAt n ≤ a} :=
    eventual_bound b hb
  exact (not_le_of_gt hlt) (csInf_le hbd hm)

end Hex126

theorem hex_identifying_code_upper_bound :
    ∃ (c_rec : ℚ) (C : Set (ℤ × ℤ)),
      c_rec ≤ 53 / 126 ∧
      IsIdentifyingCode C ∧
      upperDensity C ≤ (c_rec : ℝ) := by
  refine ⟨53 / 126, hexCode126, le_rfl,
    identifying, ?_⟩
  have hcast :
      ((53 / 126 : ℚ) : ℝ) = (53 : ℝ) / 126 := by
    norm_num
  rw [hcast]
  exact density

theorem exists_identifying_code_density_le_53_126 :
    ∃ C : Set (ℤ × ℤ), IsIdentifyingCode C ∧ upperDensity C ≤ (53 : ℝ) / 126 :=
  ⟨hexCode126, identifying, density⟩

lemma upperDensity_nonneg (C : Set (ℤ × ℤ)) : 0 ≤ upperDensity C := by
  let u : ℕ → ℝ := fun n =>
    ((C ∩ (Set.Icc (-(n : ℤ)) n ×ˢ Set.Icc (-(n : ℤ)) n)).ncard : ℝ) / (2 * n + 1) ^ 2
  change 0 ≤ limsup u atTop
  rw [Filter.limsup_eq]
  have hbox (n : ℕ) :
      Set.Icc (-(n : ℤ)) n ×ˢ Set.Icc (-(n : ℤ)) n = (↑(box n) : Set P) := by
    ext p
    exact (mem_box p n).symm
  have hu_le_one (n : ℕ) : u n ≤ 1 := by
    dsimp only [u]
    have hsub : C ∩ (↑(box n) : Set P) ⊆ (↑(box n) : Set P) := Set.inter_subset_right
    have hnc : (C ∩ (↑(box n) : Set P)).ncard ≤ (box n).card := by
      simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub (box n).finite_toSet
    rw [hbox n, box_card n] at *
    have hcast : ((C ∩ (↑(box n) : Set P)).ncard : ℝ) ≤ (2 * (n : ℝ) + 1) ^ 2 := by
      exact_mod_cast hnc
    have hpos : (0 : ℝ) < (2 * (n : ℝ) + 1) ^ 2 := by positivity
    exact (div_le_one hpos).mpr hcast
  have hne : ({a : ℝ | ∀ᶠ n : ℕ in atTop, u n ≤ a}).Nonempty :=
    ⟨1, Filter.Eventually.of_forall hu_le_one⟩
  refine le_csInf hne fun a ha => ?_
  obtain ⟨n, hn⟩ := ha.exists
  have hu0 : 0 ≤ u n := by
    dsimp only [u]
    positivity
  exact hu0.trans hn

theorem hex_grid_identifying_code_density_le :
    sInf {d : ℝ | ∃ C, IsIdentifyingCode C ∧ d = upperDensity C} ≤ (53 : ℝ) / 126 := by
  have hbd : BddBelow {d : ℝ | ∃ C, IsIdentifyingCode C ∧ d = upperDensity C} := by
    refine ⟨0, ?_⟩
    rintro d ⟨C, _, rfl⟩
    exact upperDensity_nonneg C
  have hmem : upperDensity hexCode126 ∈ {d : ℝ | ∃ C, IsIdentifyingCode C ∧ d = upperDensity C} :=
    ⟨hexCode126, identifying, rfl⟩
  exact (csInf_le hbd hmem).trans density

end HexagonalIdentifyingCodes
