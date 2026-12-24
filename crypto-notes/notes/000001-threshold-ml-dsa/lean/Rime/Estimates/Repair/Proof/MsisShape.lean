import Rime.Estimates.Proof.MsisShape
import Rime.Estimates.Repair.Proof.MsisSpec
import Rime.Estimates.Repair.Proof.Via
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Sess
open Rime.Estimates.Sess
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {Q α ι : Type} {c : Q → Bool} {n : ℕ}
export Rime.Estimates.Sess (calls_mapM)
theorem serves_calls {G : Setting} {T : Signer G} (i : Party G) (k) (y : Ask G T.P) :
    Law.Calls (fun _ => true) (Dealt.serves i k y) 1 := by
  cases y <;> first | exact calls_one _ | exact calls_ite (calls_one _) trivial
theorem msisShape : MsisShape := by
  refine fun G T C' w hw => ⟨⟨fun s x h => ?_, fun _ x k h => ?_⟩, ⟨fun _ _ _ _ _ => trivial, fun x s h _ => ?_, fun _ _ _ => trivial⟩⟩
  · cases x <;> first | rfl | cases h
  · cases x <;> first | exact weigh_side _ (le_max_right ..) | exact weigh_below rfl (le_max_left ..) | cases h
  · refine Law.calls_iff.1 (Law.calls_mono (calls_via (c := fun _ => true) (k := 1) (n := max w (G.n * (G.n + 1))) ?_ fun z => ?_) (by omega))
    · cases x <;> simp only [Dealt.answer]
      case s | f => exact (h rfl).elim
      case tries => exact calls_ite (fun _ _ => trivial) trivial
      case deal | load => trivial
      case name =>
        split <;> [skip; trivial]
        refine calls_ite (Law.calls_map.2 (Law.calls_mono (calls_mapM (n := G.n + 1) fun i => ?_) (by simp [parties]))) trivial
        cases s.shares i with
        | none => trivial
        | some a => exact Law.calls_map.2 (Law.calls_mono (calls_via (k := 1) (noise_calls ..) (serves_calls i a.2)) (by omega))
      case request =>
        split <;> [skip; trivial]
        exact Law.calls_map.2 (Law.calls_mono (calls_via (k := 1) (hw ..) (serves_calls _ _)) (by omega))
    · cases z <;> exact calls_one _
theorem msisCodes : MsisCodes := by
  intro j hj S T G _ code
  refine ⟨fun z => code _, fun _ _ h => h, fun _ x hx => ?_⟩
  cases x with
  | s x => exact .inr ⟨rfl, by rw [if_neg (by omega)]; exact ⟨hj, fun _ => trivial⟩⟩
  | f y => exact .inl ⟨y, id, rfl, rfl, fun _ => rfl⟩
  | _ => cases hx
end Rime.Estimates.Repair.Sess
