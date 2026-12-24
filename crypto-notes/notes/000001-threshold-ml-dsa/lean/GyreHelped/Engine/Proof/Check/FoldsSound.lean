import GyreHelped.Engine.Proof.Check.FoldSound
import GyreHelped.Engine.Proof.Check.Bounded
/-! # The folds and the last opening are sound

A fold keeps a false claim false off its coin's bad set, so along the folds a false claim reaches the last opening, where true
lists and the test `f(ρ) g(ρ) = H(ρ)` in each lane refute it. -/
noncomputable section
namespace GyreHelped.Engine
open Common Classical Finset Polynomial Function
set_option linter.constructorNameAsVariable false

variable {α : Type}

theorem safe_fold (g : Geometry) (τ' : ℕ → Fin g.κ → Fq) (f K lo : ℕ) (a b : Ext (Fin g.κ → Fq)) (i len m : ℕ)
    (u v : ℕ → Ext (Fin g.κ → Fq)) (z : Ext (Fin g.κ → Fq))
    (k : ℕ → Ext Fq → (ℕ → Ext (Fin g.κ → Fq)) → (ℕ → Ext (Fin g.κ → Fq)) → Ext (Fin g.κ → Fq) → Plan g.κ (Fin g.κ → Fq) α)
    (P : α → Prop) (hK : 1 ≤ K) (hK16 : K ≤ 16) (hlo : lo ≤ 1) (hlen : len ≤ m * K)
    (hk : ∀ off i' r u' v' z', Safe off (fun a' => P a' ∧ ∀ s, LaneClaim s m u' v' z') (k i' r u' v' z')) (off : ℕ) :
    Safe off (fun a' => P a' ∧ ∀ s, LaneClaim s len u v z) (fold g LinearMap.id τ' f K lo a b i len u v z k) := by
  unfold fold
  dsimp only
  refine safe_show fun o _ => safe_echo ?_
  unfold coinPlan
  refine safe_list fun _ _ => ?_
  refine safe_fold_coin K lo len m f _ u v a b z _ ?_ k P hK hK16 hlo hlen fun r => hk _ _ _ _ _ _
  rw [if_pos rfl]
  congr 1
  exact sum_congr rfl fun c hc => (if_neg (by simp at hc; omega)).symm

theorem safe_folds (g : Geometry) (τ' : ℕ → Fin g.κ → Fq)
    (last : ℕ → Ext (Fin g.κ → Fq) → Ext (Fin g.κ → Fq) → Ext (Fin g.κ → Fq) → Plan g.κ (Fin g.κ → Fq) α) (P : α → Prop)
    (hlast : ∀ off i F G H, Safe off (fun a => P a ∧ ∀ s, (F.lane s).ev * (G.lane s).ev = (H.lane s).ev) (last i F G H)) :
    ∀ fuel f i len u v z off, Safe off (fun a => P a ∧ ∀ s, LaneClaim s len u v z)
      (foldsTo g LinearMap.id τ' last fuel f i len u v z) := by
  intro fuel
  induction fuel with
  | zero => intro f i len u v z off; exact safe_stop _ _
  | succ fuel ih =>
    intro f i len u v z off
    unfold foldsTo
    split_ifs with h16
    · exact safe_fold g τ' f 16 1 0 0 i len ((len + 15) / 16) u v z _ P (by norm_num) le_rfl le_rfl (by omega)
        (fun off i' r u' v' z' => ih (f + 1) i' ((len + 15) / 16) u' v' z' off) off
    · exact safe_fold g τ' f (max len 1) 0 _ _ (i + 32) len 1 u v z _ P (le_max_right _ _) (by omega) (by norm_num)
        (by simp) (fun off i' r u' v' z' => (hlast off i' (u' 0) (v' 0) z').mono fun a h =>
          ⟨h.1, fun s => by simpa [LaneClaim] using h.2 s⟩) off
end GyreHelped.Engine
