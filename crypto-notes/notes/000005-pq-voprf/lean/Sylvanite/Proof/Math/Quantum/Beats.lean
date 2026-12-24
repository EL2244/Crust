import Sylvanite.Spec.Final.QClaimsBeats
import Sylvanite.Proof.Math.Quantum.PrfPwClaims
import Sylvanite.Proof.Math.Quantum.AlgSparse
import Sylvanite.Proof.Math.Cost.Pub
/-! `Thin.Pair.Beats` from the claims for all forgers. -/
open ENNReal
namespace Sylvanite.Final
open Model Scheme Quantum Seeding Bridge Sylvanite.Cost
variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} {U : Thin C N} {k : Numbers} {g : ℕ} {Leak : Type}
  (r : U.Pair Leak) (S : Scheme Bytes (RB Bytes Block) Leak)

variable (k g) in
/-- Both claims, for every register and order. -/
def Thin.Pair.Holds (good : Bytes → Bytes → Comp Bytes (RB Bytes Block) Bool) : Prop :=
  ∀ M (K₁ K₂ : Type) [LinearOrder K₁] [LinearOrder K₂] (κ₁ : (carve U.β U.E).dom M ↪ K₁) (κ₂ : M.D ↪ K₂),
    U.Unforgeable κ₁ κ₂ (S.play good (Qrom M)) S k (r.one M) g ∧
    U.UnforgeableAll κ₁ κ₂ (S.play good (Qrom M)) S k (r.all M)

variable {r S} {M : Reg Bytes} {G RG α} {B : (Qrom M).Adv Srv (Srv.Ans Leak) Forgery} {A : (Qrom M).Adv G RG α}

theorem Thin.Pair.Holds.beats {good} (h : r.Holds k g S good) {n} (b : AtServers B n) (c : Forwards (fun _ => False) B A) {le}
    (l : ∀ T x, n.work ≤ T → S.omuAdv B ≤ x → le T x) : r.Beats k g B A n le := by
  intro K₁ K₂ _ _ κ₁ κ₂ T
  have c' {v : ((Qrom M).E ⊕ Bytes) ⊕ G → ℕ} {v' : ((Qrom M).E ⊕ Bytes) ⊕ Srv → ℕ} {m} (a : A.Cost v m)
      (e : ∀ x, v' (.inl x) ≤ v (.inl x)) (e' : ∀ x, v' (.inr x) ≤ 0) : B.Cost v' m :=
    (c (fun x => v (.inl x)) m nofun (a.mono_weight (by rintro (_ | _); exacts [le_rfl, Nat.zero_le _]))).mono_weight
      (by rintro (_ | _); exacts [e _, e' _])
  refine ⟨fun a₁ a₂ a₃ a₄ t => ?_, fun u a t => ?_⟩
  · obtain ⟨x, y, z⟩ := (h M K₁ K₂ κ₁ κ₂).1 B n T b a₁ a₂ a₃ a₄ (by unfold Count.work at t; omega)
    exact ⟨l _ _ t x, y, fun p v m a => z p v m (c' a (by rintro (_ | _) <;> exact le_rfl) fun _ => le_rfl)⟩
  · obtain ⟨x, y⟩ := (h M K₁ K₂ κ₁ κ₂).2 B n u T b a t
    exact ⟨l _ _ (by omega) x, y.start, y.counts, fun p v m a => y.plain p v m (c' a (by rintro (_ | _) <;> exact le_rfl) fun _ => le_rfl)⟩

end Sylvanite.Final
