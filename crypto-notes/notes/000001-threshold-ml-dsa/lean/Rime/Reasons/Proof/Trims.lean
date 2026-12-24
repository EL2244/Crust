import Rime.Reasons.Statement
import Rime.Proof.Adaptive.LiftTree
import Quantum.Proof.LoggedCut
import Quantum.Proof.BaseTop
/-! # A cap on messages on the branches that can happen, made a cap on all branches -/
noncomputable section
namespace Rime.Reasons
open Classical Common Quantum
variable {I Q α : Type} {R : Q → Type} {S : Regs}

theorem live_of_sends {o : Q → Bool} {j} (t : Tree S Q R α) : ∀ q d n N ψ, t.Caps o (Law.Plain o · j) q d n →
    Law.Calls (!o ·) (t.shadow ψ) N → t.Live (!o ·) ψ N := by
  induction t with
  | ret b => exact fun _ _ _ _ _ _ _ => trivial
  | draw p k ih => exact fun q d n N ψ u v b hb => ih b q d n N ψ (u b hb) (v b hb)
  | ask x k ih => exact fun q d n N ψ u v => ⟨v.1, fun r => ih r _ _ _ _ ψ (u.2 r) (v.2 r)⟩
  | act m op k ih => exact fun q d n N ψ u v i hi => ih i q d n N _ (u.2 i) (v i hi)
  | layer l f k ih =>
    exact fun q d n N ψ u v => Live.imp (Model.Adaptive.Lifting.marked_leaves (Live.marked_every fun x => Live.of_plain (u.1 x)) v)
      fun b hb => ih _ _ n N _ u.2.2.2 hb
theorem chance_alike (Γ : Game I R α) {A A' : I → Prog Q R α} (h : ∀ i, Alike (A i) (A' i)) : Γ.chance A = Γ.chance A' := by
  have a : Alike (Γ.run A ()) (Γ.run A' ()) :=
    ((Alike.bind_right _ fun y : I × Γ.σ => ((h y.1).serve_left Γ.host y.2).bind_left _).serve_left _ _).fmap _
  unfold Game.chance odds
  rw [fixed_eq_lawWith, fixed_eq_lawWith, a.lawWith_eq]
theorem trims : Trims := fun _ _ _ _ F _ out q d c N u n =>
  have a (i) := Log.cut_alike (a := out) (live_of_sends (F.tree i) q d c N F.start (u.2 i) (n i))
  ⟨⟨u.1, fun i => Log.cut_caps (u.2 i)⟩, fun _ v => ⟨v.1, fun i => Log.cut_caps (v.2 i)⟩, fun i => (Log.cut_counts (u.2 i)).skel,
    fun i => ((a i).calls_iff _).2 (n i), fun _ f Γ => chance_alike Γ fun i => (a i).fmap f⟩
end Rime.Reasons
