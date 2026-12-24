import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.ZMod.Basic
/-! # A key on small groups, renewed: the test on dealt shares

Rounds 4 and 5 in section 3 of proofs/glaze-renewal.md, and the first claim of Lemma R5. Old places `i` in `D` deal values `G i j` to new places `j`, with `n`
entries modulo `p'` (that file has `n = 256 ℓ`). A new place adds
them under the Lagrange weights of `D`, and it sends `v_j`, their sum under a random word `η` of the dual code and a random vector `γ`.

**Beside that file.** The set `D` and the dealt values are fixed before `θ` and `γ` are drawn, and these are uniform. This is one call of the random oracle
under test, and the lemma sums over `Q_h` classical calls. All else may
read `θ` and `γ`: the key, the true dealers `A` with their polynomials, the set `B` and the list outside `B`. The dual is described over the integers modulo `p'`, while the run draws `θ` in `𝔼`.
**Outside.** Signatures, hashes and ciphertexts, which give all of `B` one `D`, one `dv`, one list and the points of true parcels, are not stated, and the types stand for the tests on lengths and ranges. Nor are the second claim of
the lemma, on loss, and Lemma R4 (d): no claim says that parcels or values `v` hide the key. -/
noncomputable section
namespace Glaze.Game.Joined.Renewal
open Finset Polynomial

/-- The integers modulo `p' = 2²⁰ - 3`, and the ring `𝔼`. -/
abbrev Fp := ZMod 1048573
abbrev Ext := AdjoinRoot (X ^ 11 + X + 7 : Fp[X])
/-- The chance of an event on a uniform draw. -/
def chance {Ω : Type} (P : Ω → Prop) : ℝ := Nat.card {ω // P ω} / Nat.card Ω

variable {N N' n d : ℕ}
/-- The point `x_i = i + 1`, and the Lagrange weight `λ_i^D` at 0. -/
def pt (i : Fin N) : Fp := i.val + 1
def lam (D : Finset (Fin N)) (i : Fin N) : Fp := ∏ u ∈ D.erase i, pt u * (pt u - pt i)⁻¹
/-- The weight `η_i`. -/
def dualWeight {M : Type} [AddCommGroup M] [Module Fp M] (D : Finset (Fin N)) (θ : Fin d → M) (i : Fin N) : M := (∏ u ∈ D.erase i, (pt i - pt u))⁻¹ • ∑ k, pt i ^ k.val • θ k
/-- The share of the new place `j`, and its value `v_j`. -/
def taken (D : Finset (Fin N)) (G : Fin N → Fin N' → Fin n → Fp) (j : Fin N') (c : Fin n) : Fp := ∑ i ∈ D, lam D i * G i j c
def sent (D : Finset (Fin N)) (G : Fin N → Fin N' → Fin n → Fp) (θ : Fin d → Ext) (γ : Fin n → Ext) (j : Fin N') : Ext := ∑ i ∈ D, dualWeight D θ i * ∑ c, G i j c • γ c
/-- **(R5)**: all points of the list and `(0, 0)` lie on one polynomial of degree under `T'`. -/
def Passes (T' : ℕ) (v : Fin N' → Ext) : Prop := ∃ f : Ext[X], f.degree < T' ∧ f.eval 0 = 0 ∧ ∀ l, f.eval (algebraMap Fp Ext (pt l)) = v l
/-- The shares `y` of the places `B` are **true**: in each entry they lie on one polynomial of degree under `T` with `s` at 0. -/
def OnKey (T : ℕ) (s : Fin n → Fp) (B : Finset (Fin N)) (y : Fin N → Fin n → Fp) : Prop := ∀ c, ∃ f : Fp[X], f.degree < T ∧ f.eval 0 = s c ∧ ∀ i ∈ B, f.eval (pt i) = y i c
/-- The parcels of the places `A` are true (step P2): `g_i` has degree under `T'` and the own share at 0. -/
def Parcels (T' : ℕ) (A : Finset (Fin N)) (y : Fin N → Fin n → Fp) (g : Fin N → Fin n → Fp[X]) : Prop := ∀ i ∈ A, ∀ c, (g i c).degree < T' ∧ (g i c).eval 0 = y i c
/-- The places `B` took the points of these parcels. -/
def Took (A : Finset (Fin N)) (B : Finset (Fin N')) (g : Fin N → Fin n → Fp[X]) (G : Fin N → Fin N' → Fin n → Fp) : Prop := ∀ i ∈ A, ∀ j ∈ B, ∀ c, G i j c = (g i c).eval (pt j)
/-- A word on `D` is in the dual of degree under `T`. -/
def InDual (T : ℕ) (D : Finset (Fin N)) (w : Fin N → Fp) : Prop := ∀ f : Fp[X], f.degree < T → ∑ i ∈ D, w i * f.eval (pt i) = 0

/-- **The field.** The ring `𝔼` is a field of `p'¹¹` elements. -/
def ExtField : Prop := IsField Ext ∧ Nat.card Ext = 1048573 ^ 11
/-- **The dual.** Its words are the weights `η`, each for one `θ`, and `λ^D - λ^A` is one of them for each `A` of `T` or more places in `D`. -/
def Dual : Prop := ∀ (N T : ℕ) (D : Finset (Fin N)), N < 1048573 → T ≤ #D →
  (∀ θ : Fin (#D - T) → Fp, InDual T D (dualWeight D θ)) ∧ (∀ w, InDual T D w → ∃! θ : Fin (#D - T) → Fp, ∀ i ∈ D, dualWeight D θ i = w i) ∧
  ∀ A ⊆ D, T ≤ #A → InDual T D fun i => lam D i - if i ∈ A then lam A i else 0
/-- **True dealers pass.** If all of `D` hold true shares and deal true parcels, the list passes for all `θ` and `γ`, and all new shares are true. -/
def Honest : Prop := ∀ (N N' n T T' : ℕ) (D : Finset (Fin N)) (s : Fin n → Fp) y g (G : Fin N → Fin N' → Fin n → Fp), N < 1048573 → T ≤ #D →
  OnKey T s D y → Parcels T' D y g → Took D univ g G → (∀ (θ : Fin (#D - T) → Ext) γ, Passes T' (sent D G θ γ)) ∧ OnKey T' s univ (taken D G)
/-- `T` or more dealers `A` in `D` hold true shares of a key and form true parcels. A set `B` of `T'` or more new places took these parcels, has its own values in a list that passes, and holds **false shares**. -/
def Slips (T T' : ℕ) (D : Finset (Fin N)) (G : Fin N → Fin N' → Fin n → Fp) (θ : Fin d → Ext) (γ : Fin n → Ext) : Prop :=
  ∃ s A y g B v, A ⊆ D ∧ T ≤ #A ∧ OnKey T s A y ∧ Parcels T' A y g ∧ T' ≤ #B ∧ Took A B g G ∧ (∀ j ∈ B, v j = sent D G θ γ j) ∧ Passes T' v ∧ ¬OnKey T' s B (taken D G)
/-- **Lemma R5, the tie.** Whatever is dealt, this has chance at most `2 C(N', T') p'⁻¹¹`. At `|D| = T` no value is sent (here all are 0), and the chance is 0, since then `A = D` and no dealer is false. -/
def Ties : Prop := ∀ (N N' n T T' : ℕ) (D : Finset (Fin N)) (G : Fin N → Fin N' → Fin n → Fp), N < 1048573 → N' < 1048573 → 1 ≤ T' →
  let bad := chance fun z : (Fin (#D - T) → Ext) × (Fin n → Ext) => Slips T T' D G z.1 z.2
  bad ≤ 2 * N'.choose T' / 1048573 ^ 11 ∧ (#D = T → bad = 0)
/-- **The figures** at 17 of 25 and 17 of 28. -/
def Figures : Prop := (2 * (25 : ℕ).choose 17 / 1048573 ^ 11 : ℝ) < 2 ^ (-198.8 : ℝ) ∧ (2 * (28 : ℕ).choose 17 / 1048573 ^ 11 : ℝ) < 2 ^ (-194.5 : ℝ)

end Glaze.Game.Joined.Renewal
