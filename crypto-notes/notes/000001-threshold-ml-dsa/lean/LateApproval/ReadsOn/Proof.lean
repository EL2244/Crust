import LateApproval.ReadsOn.Statement
import MoulinTables.ReadsOn.Proof
noncomputable section
namespace LateApproval.ReadsOn
open Common Common.KeyOnly SeedEngine SeedEngine.Setting _root_.ReadsOn Classical
open MoulinTables MoulinTables.Run MoulinTables.Run.Frame Three Three.Run MoulinTables.ReadsOn
open MoulinCores (Costs costs_iff)

theorem costs_unmap {Q α β : Type} {R : Q → Type} {c : Q → ℕ} {x : Prog Q R α} {f : α → β} {n} (h : Costs c (f <$> x) n) : Costs c x n := by
  induction x generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask z k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem step : Step := fun p F C C' X N ν P h h' h'' m b c => by
  have e : Run.play (exactNoise 17 p.dev · 0) N (F.mailPorts C C') (fun _ => pure ()) ν (fun _ => P) = aside (fun _ => unif Common.Out) (body N ν P) := by
    unfold Run.play body; rfl
  rw [Run.onMessages, e]
  refine ⟨rfl, within_hosted _ alone (calls_aside (costs_iff.1 fun key _ _ _ υ _ => ?_))⟩
  show Costs onH (Prog.serve _ (Run.door.gated P) _ >>= _) _
  refine Costs.bind (b := 4) (Counted.serve_kept (I := fun t : F.Home => Counted.Short t.desk.book) ?_ (costs_unmap (priced c)) _ fun _ _ _ e => nomatch e)
    (fun r => (costs_accepts ..).bind (b := 0) (fun _ => trivial) le_rfl) le_rfl
  rintro (z | x) t i
  exacts [⟨(costs_hashed z).map, Hop.leaves_map _ fun _ => i⟩, with_kept N _ key υ _ x t i]
theorem lead_of (l : Run.Unforgeable) : Lead := fun p F C C' X N ν P k h h' h'' m b ε j n r c =>
  let s := (step p F C C' X N ν P h h' h'' m b c).2; let y := l p F C C' X N ν P k h h' h'' m b ε j n r c
  ⟨s.mono (add_le_add y.1 le_rfl), fun a => s.mono (add_le_add (y.2 a) le_rfl)⟩
end LateApproval.ReadsOn
