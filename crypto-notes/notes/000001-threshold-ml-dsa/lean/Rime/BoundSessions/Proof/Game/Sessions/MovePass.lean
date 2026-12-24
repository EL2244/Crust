import Common.Hops.Proof.PassTop
import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Rime.BoundSessions.Proof.Game.Sessions.Down
import Rime.BoundSessions.Statement.Loose
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
namespace Rime.BoundSessions.Model.Moves
open Classical Function Shared.Games Shared.GamesRime Common
section
variable {I Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} (e : Q → Q') (back : (x : Q) → R' (e x) → R x) (f : α → β)
def named (A : I → Prog Q R α) (i : I) : Prog Q' R' β := f <$> (A i).via fun x => .ask (e x) fun r => .ret (back x r)
def layer (I : Type) : Layer I R α I R' β := { rename (I := I) (α := α) R' e back with last := fun a _ => pure (f a) }
theorem run_layer (A : I → Prog Q R α) : (layer e back f I).run A = named e back f A := funext fun i => by
  have g (p : Prog Q R α) (T) : Prod.fst <$> (p.serve (layer e back f I).host () >>= fun r =>
      (layer e back f I).last r.1 r.2).serve (keeps (layer e back f I).ν) T =
      f <$> p.via fun x => .ask (e x) fun r => .ret (back x r) := by
    induction p with
    | ret x => rfl
    | draw l k ih => exact congrArg _ (funext ih)
    | ask x k ih => exact congrArg _ (funext fun r => ih _)
  exact g (A i) _
variable {o : Q → Bool} {o' : Q' → Bool} (same : ∀ x, o' (e x) = o x)
include same
theorem named_bounds (A : I → Prog Q R α) (v : Gains) (hv : v.Bounds o A) : v.Bounds o' (named e back f A) := by
  have pr : (layer e back f I).Profile o o' id := fun x s hx =>
    ⟨.ask (.inl (e x)) fun r => .ret (back x r), rfl, fun k => ⟨(same x).trans hx, le_rfl, fun _ => trivial⟩⟩
  have own : (layer e back f I).Own o (onBelow o') A 0 := fun i => by
    show (layer e back f I).Mine _ _ (A i) () 0
    induction A i with
    | ret x => trivial
    | draw l k ih => exact fun y _ => ih y
    | ask x k ih =>
      by_cases hx : o x
      · exact (if_pos hx).mpr ih
      · refine (if_neg hx).mpr ⟨?_, fun r => (Nat.zero_sub _).symm ▸ ih _⟩
        show (o' (e x)).toNat ≤ 0
        rw [same, Bool.eq_false_iff.2 hx]; rfl
  exact run_layer e back f A ▸ (Hop.Pass.passes _ _ _ _ _ _ _ _ (layer e back f I) _ _ _ pr).1 ⟨()⟩ A v 0 own hv
theorem named_sends (A : I → Prog Q R α) (N : ℕ) (hN : Sends o A N) : Sends o' (named e back f A) N := fun i => by
  have g (p : Prog Q R α) : ∀ n, Law.Calls (!o ·) p n →
      Law.Calls (!o' ·) (f <$> p.via fun x => .ask (e x) fun r => .ret (back x r)) n := by
    induction p with
    | ret x => exact fun _ _ => trivial
    | draw l k ih => exact fun n c y hy => ih y n (c y hy)
    | ask x k ih =>
      intro n c
      show (!o' (e x)).toNat ≤ n ∧ ∀ r, Law.Calls _ _ (n - (!o' (e x)).toNat)
      rw [same]; exact ⟨c.1, fun r => ih _ _ (c.2 _)⟩
  exact g _ _ (hN i)
end
end Rime.BoundSessions.Model.Moves
