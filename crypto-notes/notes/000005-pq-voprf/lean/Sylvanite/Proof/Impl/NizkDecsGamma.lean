import Sylvanite.Proof.Impl.NizkDecsBase
import Sylvanite.Gen.Tags
/-! The matrix of the degree test. -/
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Hash Impl.Merkle
variable {q B : ℕ} {z : zq.Zq} {p : nizk_decs.Decs}

theorem ext0_fin {α : Type} [Zero α] {n : ℕ} (f : Fin n → α) {i : ℕ} (h : i < n) : ext0 f i = f ⟨i, h⟩ :=
  dif_pos h

theorem ext2_fin {α : Type} [Zero α] {a b : ℕ} (M : Fin a → Fin b → α) {i j : ℕ} (hi : i < a) (hj : j < b) :
    ext2 M i j = M ⟨i, hi⟩ ⟨j, hj⟩ := by rw [ext2, ext0_fin _ hi, ext0_fin _ hj]

/-- A vector read row by row. -/
theorem ext0_prod {α : Type} [Zero α] {a b : ℕ} (v : Fin (a * b) → α) {i j : ℕ} (hi : i < a) (hj : j < b) :
    ext0 v (i * b + j) = ext2 (fun i j => v (finProdFinEquiv (i, j))) i j := by
  have h : i * b + j < a * b := by nlinarith
  rw [ext2_fin _ hi hj, ext0_fin _ h]
  congr 1
  ext
  simp [finProdFinEquiv]; ring

theorem gamma_rows_spec (h : Zq.WF z q) (hp : Decs.WF q p B) {ι : Type} {n η : ℕ} (ix : ι ≃ Fin n)
    (hn : p.nr.val = n) (hη : p.eta.val = η) (s : Dg) :
    nizk_decs.gamma_rows z p s ⦃ r => Option.Rel
      (fun (v : alloc.vec.Vec VecU) Γ => IsMat q η n v.val (ext2 fun j i => Γ j (ix.symm i))) r
      ((rawChal (Decs.dom p) B 0 (digestV s)).mat q z.bits.val η ix) ⦄ := by
  subst hn hη
  unfold nizk_decs.gamma_rows
  have h5 : tags.N_CHAL.val = 5 := by unfold tags.N_CHAL; rfl
  have hb := usize_big
  have hm : p.eta.val * p.nr.val ≤ 2 ^ 8 * 2 ^ 12 := Nat.mul_le_mul hp.rows.2.2 hp.rows.2.1
  step with dtag_spec hp as ⟨t, ht⟩
  step as ⟨n, hn⟩
  rw [h5] at ht
  step with uniform_chal_spec (B := B) h t s n ht (by simp) (hn ▸ hp.blocks.1) hp.blocks.2.2 as ⟨o, ho⟩
  unfold Raw.mat
  have e : n.val = p.eta.val * p.nr.val := hn
  generalize rawChal (Decs.dom p) B 0 (digestV s) = x at ho ⊢
  revert ho
  generalize n.val = N at e
  subst e
  intro ho
  generalize x.unif q z.bits.val (p.eta.val * p.nr.val) = u at ho
  cases ho with
  | none => simp
  | some hv =>
    step with cut_spec (hv := (deref_val _).symm ▸ hv) as ⟨m, hm⟩
    refine .some (hm.congr fun i hi j hj => ?_)
    simp only [Equiv.apply_symm_apply]
    simpa using ext0_prod _ hi hj

end Sylvanite.Impl
