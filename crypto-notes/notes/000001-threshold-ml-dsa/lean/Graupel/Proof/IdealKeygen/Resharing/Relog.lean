import Graupel.Proof.IdealKeygen.Resharing.Silent
/-! # Graupel across resharing after the ideal key generation: a log as one for other primitives -/
noncomputable section
namespace Graupel.Reshare.AfterKeygen
open Classical Function Common Common.Threshold
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} (F' : Prims E L kem.CT)
attribute [local irreducible] rings

def reevent : Event (scheme F) → Event (scheme F') | .step i r x o n => .step i r x o n | .corrupt i => .corrupt i
def relog (w : Log (scheme F)) : Log (scheme F') := ⟨w.pub, w.events.map (reevent F')⟩
def reconf (c : Config (scheme F)) : Config (scheme F') := ⟨relog F' c.log, c.state, c.shared⟩
theorem mem_relog (w : Log (scheme F)) (e) : reevent F' e ∈ (relog F' w).events ↔ e ∈ w.events :=
  List.mem_map_of_injective (LeftInverse.injective (g := reevent F) fun | .step .. | .corrupt _ => rfl)
variable (w : Log (scheme F))
theorem step_relog (i r x o n) : (Event.step (S := scheme F') i r x o n ∈ (relog F' w).events) =
    (Event.step (S := scheme F) i r x o n ∈ w.events) := propext (mem_relog F' w (.step i r x o n))
theorem corrupt_relog : (relog F' w).Corrupt = w.Corrupt := funext fun i => propext (mem_relog F' w (.corrupt i))
theorem started_relog : (relog F' w).Started = w.Started := by
  funext i r t
  exact propext (exists₂_congr fun o n => mem_relog F' w (.step i r (.inl t) o n))
theorem noted_relog : (relog F' w).Noted = w.Noted := by
  funext i r y
  exact propext (exists₃_congr fun x o n => and_congr_left' (mem_relog F' w (.step i r x o n)))
theorem party_relog : (relog F' w).Party = w.Party := by unfold Log.Party; rfl
theorem blocks_relog : blocks (relog F' w) = blocks w := by
  refine congrArg List.sum (List.map_map.trans (List.map_congr_left fun e _ => ?_))
  rcases e with ⟨i, r, (_ | _ | _ | _ | ((_ | _) | _)) | _, o, n⟩ | i <;> rfl
theorem requests_relog : requests (relog F' w) = requests w := by
  refine congrArg List.sum (List.map_map.trans (List.map_congr_left fun e _ => ?_))
  rcases e with ⟨i, r, (_ | _ | _ | _ | _) | _, o, n⟩ | i <;> rfl
theorem attempts_relog : attempts (relog F' w) = attempts w := by simp only [attempts, started_relog]
theorem allows_relog : (model F').allows (relog F' w) = (model F).allows w := by
  funext i r x
  let w' := w.add (.step i r x (Sum.inr Reshare.Reply.refused) [])
  show (blocks (relog F' w') ≤ _ ∧ (attempts (relog F' w')).ncard ≤ _ ∧ requests (relog F' w') ≤ _) = _
  rw [blocks_relog, attempts_relog, requests_relog]; rfl
theorem honest_relog : (model F').Honest (relog F' w) = (model F).Honest w := by
  funext h c
  simp only [Model.Honest, party_relog, corrupt_relog, noted_relog]; rfl
theorem enough_relog : (model F').Enough (relog F' w) = (model F).Enough w := by
  funext h P
  simp only [Model.Enough, honest_relog]
theorem fit_relog : (model F').Fit (relog F' w) = (model F).Fit w := by
  funext h
  simp only [Model.Fit, honest_relog]; rfl
theorem agreed_relog : (model F').Agreed (relog F' w) = (model F).Agreed w := by
  funext s h c
  simp only [Model.Agreed, party_relog, started_relog, enough_relog]
theorem reach_relog : (model F').Reach (relog F' w) = (model F).Reach w := by
  funext s h₀ h
  refine propext ⟨fun m => ?_, fun m => ?_⟩ <;> induction m with
  | first => exact .first
  | next _ a ih => exact .next ih (by simpa only [agreed_relog] using a)
theorem line_relog : (model F').Line (relog F' w) = (model F).Line w := by
  funext s h₀ h
  refine propext ⟨fun m => ?_, fun m => ?_⟩ <;> induction m with
  | first => exact .first
  | next _ a n k ih =>
    exact .next ih (by simpa only [agreed_relog] using a) n (by simpa only [party_relog, started_relog, noted_relog] using k)
theorem protects_relog : (model F').Protects (relog F' w) = (model F).Protects w := by
  funext s h
  simp only [Model.Protects, Log.Born, party_relog, started_relog, noted_relog, reach_relog, fit_relog]; rfl
theorem new_relog : (model F').New (relog F' w) = (model F).New w := by
  funext did e n f
  simp only [Model.New, Model.Trivial, Log.Answered, Log.Released, Log.Echoed, line_relog, enough_relog, honest_relog, party_relog,
    started_relog, noted_relog]
  rfl
theorem finished_relog : Finished (relog F' w) = Finished w := by
  funext y c r
  unfold Finished
  rw [started_relog, noted_relog]
  exact congrArg (_ ∧ ·) (propext (exists₃_congr fun _ _ _ => and_congr_right' (and_congr_right' (and_congr
    (iff_of_eq (step_relog ..)) (iff_of_eq (step_relog ..))))))
theorem unsigned_relog (l f) : Release.Unsigned F' l (relog F' w) f = Release.Unsigned F l w f := by
  have : Release.Released l (relog F' w) = Release.Released l w := by
    funext y z c r
    simp only [Release.Released, finished_relog, started_relog]
  simp only [Release.Unsigned, new_relog, this]
theorem forged_reconf (l f) (c : Config (scheme F)) :
    (model F').forged 4 (Release.Unsigned F' l) f (reconf F' c) = (model F).forged 4 (Release.Unsigned F l) f c := by
  simp only [Model.forged, Model.valid, reconf, unsigned_relog, protects_relog]; rfl
end Graupel.Reshare.AfterKeygen
