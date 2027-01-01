# Explicit Periodic `53 / 126` Identifying Code Density Upper Bound on the Hexagonal Grid

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25634335.svg)](https://doi.org/10.5281/zenodo.25634335)
[![ORCID 0009-0001-8385-9704](https://img.shields.io/badge/ORCID-0009--0001--8385--9704-a6ce39)](https://orcid.org/0009-0001-8385-9704)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

Unconditional **Lean 4.37.1 + Mathlib v4.37.1** formalization constructing an explicit `126`-periodic identifying code `(3x + 23y) mod 126` on the infinite brick-wall hexagonal grid $\mathbb{Z} \times \mathbb{Z}$ (`arXiv:2610.32192`, `FormalConjectures/Arxiv/2610.32192/HexagonalIdentifyingCodes.lean`) and proving that its square-box `limsup` density and the global infimum identifying-code density are at most **`53 / 126`**.

- **Author:** Aleksei Voskresenskii ([ORCID `0009-0001-8385-9704`](https://orcid.org/0009-0001-8385-9704))
- **Toolchain:** `leanprover/lean4:v4.37.1` + `mathlib4` `v4.37.1`
- **Verification Kernels:** `Lean` (`v4.37.1`), `con-ron`, and `NanoDa` via `lake comparator`
- **Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`0` `sorry`, `0` `native_decide`)
- **License:** Apache-2.0

---

## Advertised Theorems (`Challenge.lean` / `Solution.lean`)

1. **`HexagonalIdentifyingCodes.hex_identifying_code_upper_bound`** — exhibits `c_rec = 53 / 126 : ℚ` and `C : Set (ℤ × ℤ)` with `IsIdentifyingCode C` and `upperDensity C ≤ c_rec`.
2. **`HexagonalIdentifyingCodes.exists_identifying_code_density_le_53_126`** — `∃ C : Set (ℤ × ℤ), IsIdentifyingCode C ∧ upperDensity C ≤ (53 : ℝ) / 126`.
3. **`HexagonalIdentifyingCodes.hex_grid_identifying_code_density_le`** — `sInf {d : ℝ | ∃ C, IsIdentifyingCode C ∧ d = upperDensity C} ≤ (53 : ℝ) / 126`.

---

## Repository Structure

- `Challenge.lean` — standalone human-auditable statement surface importing only `Mathlib`.
- `Solution.lean` — exports all proved theorems matching `Challenge.lean` and `comparator.json`.
- `HexagonalIdentifyingCodes/Defs.lean` — shared definitions (`hexGrid`, `closedNbhd`, `IsIdentifyingCode`, `upperDensity`) matching `FormalConjectures`.
- `HexagonalIdentifyingCodes/Core.lean` — complete machine-checked proof (`0 sorry`, `0 native_decide`).
- `HexagonalIdentifyingCodes.lean` — top-level library module.
- `comparator.json` — `lake comparator` verification contract.
- `formalization.yaml` — Palomar `v0.4` formalization metadata.

---

## Building and Verifying

```bash
python3 scripts/check-lean-sources.py
lake exe cache get
lake build
ruby scripts/validate-formalization.rb
./scripts/verify-comparator.sh
```

Submissions to Palomar use [https://submit.palomar-registry.org/](https://submit.palomar-registry.org/).
