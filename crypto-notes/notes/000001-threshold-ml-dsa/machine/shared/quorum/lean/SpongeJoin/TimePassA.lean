import Moulin.TPass
import SpongeJoin.LJSim
/-! Commands that the clock of the model hands on unchanged. -/
namespace Threshold.Moulin.Ora
open Skel E2E E2E.RO Fields MM Spec Classical
noncomputable section

variable {α β : Type}
theorem askR_only {p : RCmd K → Prop} (h1 : ∀ x, p (.hash x)) (h2 : ∀ x, p (.ro x)) (E : Env) (pad : Tbl) (z : XQ) : Asks p (askR E pad z) := by
  unfold askR
  cases answerT E pad z with
  | inl y => trivial
  | inr z =>
    dsimp only [Sum.elim]
    split
    · exact ⟨h1 _, fun x => by dsimp only; split; trivial; exact LazyTools.asks_fail _⟩
    · exact ⟨h2 _, fun x => by dsimp only; split; trivial; exact LazyTools.asks_fail _⟩
    · exact LazyTools.asks_fail _
theorem onto_aside (E : Env) (pad : Tbl) (T : Orc α) : Asks Aside (onto (askR E pad) T) :=
  Blk.asks_onto _ (askR_only (fun _ => trivial) (fun _ => trivial) E pad) T
theorem onto_easy (E : Env) (pad : Tbl) (T : Orc α) : Asks Easy (onto (askR E pad) T) :=
  Blk.asks_onto _ (askR_only (fun _ => trivial) (fun _ => trivial) E pad) T

end
end Threshold.Moulin.Ora
