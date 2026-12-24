module

public import Mathlib.Algebra.Order.CompleteField
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.LiminfLimsup

@[expose] public section

/-!
# Explicit Periodic `53 / 126` Upper Bound on the Identifying Code Density of the Hexagonal Grid

Standalone statement surface formalizing an explicit `126`-periodic identifying code on the
infinite brick-wall hexagonal grid `ℤ × ℤ` (`FormalConjectures/Arxiv/2610.32192/HexagonalIdentifyingCodes.lean`,
Rudini Sampaio, `arXiv:2610.32192`) with asymptotic square-box upper density at most `53 / 126`,
thereby bounding the infimum identifying-code density of the hexagonal grid by `53 / 126`.
-/

namespace HexagonalIdentifyingCodes

open Filter

/-- The hexagonal grid in the brick-wall representation on `ℤ × ℤ`. -/
def hexGrid : SimpleGraph (ℤ × ℤ) :=
  SimpleGraph.fromRel fun p q =>
    (q.2 = p.2 ∧ q.1 = p.1 + 1) ∨ (q.1 = p.1 ∧ q.2 = p.2 + 1 ∧ Even (p.1 + p.2))

/-- The closed neighborhood of a vertex of the hexagonal grid. -/
def closedNbhd (v : ℤ × ℤ) : Set (ℤ × ℤ) :=
  insert v (hexGrid.neighborSet v)

/-- A set `C` of vertices is an identifying code of the hexagonal grid if it dominates every
vertex and the sets `N[v] ∩ C` are pairwise distinct. -/
def IsIdentifyingCode (C : Set (ℤ × ℤ)) : Prop :=
  (∀ v, (closedNbhd v ∩ C).Nonempty) ∧
    ∀ u v, closedNbhd u ∩ C = closedNbhd v ∩ C → u = v

/-- The upper density of a set `C` of vertices, measured in the square boxes `[-n, n]²`. -/
noncomputable def upperDensity (C : Set (ℤ × ℤ)) : ℝ :=
  limsup (fun n : ℕ =>
    ((C ∩ (Set.Icc (-(n : ℤ)) n ×ˢ Set.Icc (-(n : ℤ)) n)).ncard : ℝ) / (2 * n + 1) ^ 2) atTop

/-- Rational-witness upper bound `c_rec ≤ 53 / 126` on the upper density of an explicit identifying
code on the brick-wall hexagonal grid `ℤ × ℤ`. -/
theorem hex_identifying_code_upper_bound :
    ∃ (c_rec : ℚ) (C : Set (ℤ × ℤ)),
      c_rec ≤ 53 / 126 ∧
      IsIdentifyingCode C ∧
      upperDensity C ≤ (c_rec : ℝ) := by
  sorry

/-- Direct real-density existence of an identifying code on `hexGrid` with `upperDensity C ≤ 53 / 126`. -/
theorem exists_identifying_code_density_le_53_126 :
    ∃ C : Set (ℤ × ℤ), IsIdentifyingCode C ∧ upperDensity C ≤ (53 : ℝ) / 126 := by
  sorry

/-- Upper bound `≤ 53 / 126` on the exact infimum identifying-code density expression in
`FormalConjectures/Arxiv/2610.32192/HexagonalIdentifyingCodes.lean`. -/
theorem hex_grid_identifying_code_density_le :
    sInf {d : ℝ | ∃ C, IsIdentifyingCode C ∧ d = upperDensity C} ≤ (53 : ℝ) / 126 := by
  sorry

end HexagonalIdentifyingCodes
