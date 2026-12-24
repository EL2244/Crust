import Rime.Estimates.Repair.Proof.Guarded.Plan
import Rime.Proof.Tools.All
noncomputable section
namespace Rime.Estimates.Repair.Strict
open Rime.Estimates.Strict
open Classical Function Shared.Games Common Rime.Tool
variable {G : Setting} {T : Signer G} {L : Type} {e : L} {st} {α : Type}
def pass (x : Dealt.Call (T.redo L e st)) : Prog (Dealt.Call T) (Dealt.Call.Reply (T := T)) x.Reply := .ask (lax x) fun r => .ret (back x r)
theorem lax_isOra (x : Dealt.Call (T.redo L e st)) : (lax x).isOra = x.isOra := by cases x <;> rfl
theorem run_lax (B : Player (T.redo L e st)) (i) : (toLax T L e st).run B i = (B i).via pass := by
  have k (p : Prog (Dealt.Call (T.redo L e st)) Dealt.Call.Reply Dealt.Output) (t) : Prod.fst <$> (p.serve (toLax T L e st).host () >>=
      fun r => (toLax T L e st).last r.1 r.2).serve (keeps (toLax T L e st).ν) t = p.via pass := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg _ (funext ih)
    | ask x k ih => exact congrArg (Prog.ask (lax x)) (funext fun r => ih _)
  exact k (B i) _
theorem calls_pass {p : Prog (Dealt.Call (T.redo L e st)) Dealt.Call.Reply α} {N : ℕ} (h : Law.Calls (!·.isOra) p N) :
    Law.Calls (!·.isOra) (p.via pass) N := by
  induction p generalizing N with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => cases x <;> exact ⟨h.1, fun r => ih _ (h.2 _)⟩
theorem reads_lax : (toLax T L e st).Reads Dealt.Call.isOra Dealt.Call.isOra (fun _ => ())
    (fun _ x => .ask (.inl (lax x)) fun r => .ret (back x r)) id :=
  ⟨fun _ _ _ => rfl, fun _ x _ h => ⟨(lax_isOra x).trans h, le_rfl, fun _ => trivial⟩⟩
theorem steps_lax (c : Dealt.Call T ⊕ Empty → Bool) (w : ℕ) (h : ∀ x, ¬ x.isOra → (c (.inl x)).toNat ≤ w) :
    (toLax T L e st).Steps Dealt.Call.isOra c (fun _ => True) w :=
  ⟨fun _ => trivial, fun x _ hx _ => ⟨h _ (by rwa [lax_isOra]), fun _ => trivial⟩, fun _ _ _ => trivial⟩
theorem own_lax (p : Prog (Dealt.Call (T.redo L e st)) Dealt.Call.Reply Dealt.Output) :
    (toLax T L e st).Mine Dealt.Call.isOra (onBelow Dealt.Call.isOra) p () 0 := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b
  | ask x k ih =>
    cases x
    case s | f => exact (if_pos rfl).mpr ih
    all_goals exact (if_neg nofun).mpr ⟨le_rfl, fun _ => ih _⟩
theorem passed : Passed := fun G T L e st B => by
  refine ⟨fun v hv => ?_, fun N h i => run_lax B i ▸ calls_pass (h i)⟩
  have := (tools.passes _ _ _ _ _ _ _ _ (toLax T L e st) _ _ id (tools.solves _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ reads_lax).1).1
    ⟨()⟩ B v 0 (fun i => own_lax (B i)) hv
  simpa [Gains.under] using this
end Rime.Estimates.Repair.Strict
