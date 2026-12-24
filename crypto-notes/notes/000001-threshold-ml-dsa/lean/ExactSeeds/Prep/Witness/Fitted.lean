import ExactSeeds.Prep.Witness.Placed
import SeedEngine.Witness.ProgramFrame
import SeedEngine.Proof.Game.ErrorsTree
/-! # Places that fit, and the numbers of leaves -/
noncomputable section
namespace ExactSeeds.Prep.Witness
open Classical Finset Function Batch Lines Design
open SeedEngine (Setting)
open SeedEngine.Setting (Wire Form)
open SeedEngine.Proof.Plain
open scoped BigOperators

section Fitted
variable {G : Setting} [G.Chosen] {P : G.Program} {p : G.Place}
theorem fitted_idle (h : P.role p = .idle) (a : P.round p = 0) : P.Fitted p := by
  unfold Setting.Program.Fitted
  rw [h]
  exact a
theorem fitted_input {j v} (h : P.role p = .input j v) (a : 1 ≤ P.round p) (b : j ∈ P.preparers) : P.Fitted p := by
  unfold Setting.Program.Fitted
  rw [h]
  exact ⟨a, b⟩
theorem fitted_kept {S φ} (h : P.role p = .kept S φ) (a : 1 ≤ P.round p) (b : P.Panel S φ) (c : ∀ t, φ.All (P.Placed t))
    (d : P.Checks (G.sort p)) : P.Fitted p := by
  unfold Setting.Program.Fitted
  rw [h]
  exact ⟨a, b, c _, d⟩
theorem fitted_opened {S φ how} (h : P.role p = .opened S φ how) (a : 1 ≤ P.round p) (b : P.Panel S φ)
    (c : ∀ t, φ.All (P.Placed t)) (d : P.Checks (G.sort p)) : P.Fitted p := by
  unfold Setting.Program.Fitted
  rw [h]
  exact ⟨a, b, c _, d⟩
theorem fitted_sum {S term ws cut fixed} (h : P.role p = .sum S term ws cut fixed) (a : 1 ≤ P.round p) (b : S ⊆ P.preparers)
    (c : ∀ w ∈ ws, P.Placed False w) (d : G.f + 1 ≤ #S) : P.Fitted p := by
  unfold Setting.Program.Fitted
  rw [h]
  exact ⟨a, b, c, fun _ => d⟩
/-- Bits into the field that checks them. -/
def bitInto (h : G.Ok) : G.bits.Into G.K := ⟨G.embE, h.pointE, h.slotE, 1, by
  rintro _ ⟨v, rfl⟩
  rw [one_mul, show G.bits.pr (ZMod.castHom (dvd_refl 2) G.E v) = v from G.bits.pr_up v]
  rcases (by decide : ∀ v : ZMod 2, v = 0 ∨ v = 1) v with rfl | rfl <;> simp⟩
/-- Residues into the ring of their modulus. -/
def resInto (h : G.Ok) (m : G.Mod) : (G.residue m).Into (G.F m) := ⟨G.embQ m, h.pointQ m, h.slotQ m, 1, fun w _ => by
  have : Fact (G.modulus m).p.Prime := ⟨(h.sizes m).prime⟩
  rw [one_mul, map_eq_zero_iff _ (G.embQ m).injective]
  rfl⟩
end Fitted

theorem all_lin {G : Setting} {k} {T : G.Wire k → Prop} {w : G.Wire k} (h : T w) : Form.All ⟨[], [w]⟩ T :=
  ⟨nofun, fun _ hw => List.mem_singleton.1 hw ▸ h⟩

variable {N : ℕ} (D : Design N)
instance : Fintype D.setting.Leaf := Fintype.ofEquiv _ (SeedEngine.Proof.Game.Errors.leafEquiv (G := D.setting))
theorem card_num : Fintype.card D.setting.Num = 11 * (D.n * Fintype.card D.ι) + D.n * D.base.f := by
  have : Fintype.card Stock = 11 := (Fintype.card_congr (proxy_equiv% Stock)).symm.trans (by decide)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, this]
theorem card_leaf : Fintype.card D.setting.Leaf = Fintype.card D.setting.Num * 23 +
    (∑ m, (D.base.modulus m).sums * (D.base.modulus m).nbits + ∑ m, (D.base.modulus m).sums * (D.base.modulus m).kbits) := by
  rw [← Fintype.card_congr (SeedEngine.Proof.Game.Errors.leafEquiv (G := D.setting)), Fintype.card_sum, Fintype.card_sum,
    Fintype.card_prod]
  simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.sum_sigma, sum_const, card_univ, smul_eq_mul]
end ExactSeeds.Prep.Witness
