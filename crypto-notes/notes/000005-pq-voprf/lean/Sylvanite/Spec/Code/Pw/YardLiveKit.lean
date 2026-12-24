import Sylvanite.Spec.Code.Pw.LiveKit
import Sylvanite.Spec.Passwords.YardLive
/-! Code games behind `Yard.keeper`. -/
open Aeneas Aeneas.Std
namespace Sylvanite.Impl.Pw
open Sylvanite.Pw Sylvanite.Pw.Yard Final
variable {η α : Type} (r : Rate) (u t₀ t₁ : ℕ)
/-- The ledgers' numbers lie beside the state, and each call runs on the ledger that it names. -/
noncomputable def CodeGame.kept (c : CodeGame η Op Op.Ans α) : CodeGame η (Timed Op u t₀ t₁) (·.1.Ans) α where
  σ := (Fin u → ℕ) × c.σ
  init := (fun _ => 0, ·) <$> c.init
  step q s := (c.step (q.1.desk (holding r q.2.2 (s.1 q.2.1))) s.2).map (Functor.map fun o =>
    let a := cast (q.1.desk_ans _) o.1
    (a, Function.update s.1 q.2.1 ((q.1.written a).getLastD (s.1 q.2.1)), o.2))
  tick n s := (s.1, c.tick n s.2)
  judge a s := c.judge a s.2
  small q := c.small (q.1.desk (holding r q.2.2 0))
  refuse q := c.refuse q.1

end Sylvanite.Impl.Pw
