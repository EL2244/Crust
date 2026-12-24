import Gyre.Async.Proof.Model.OutputTrue
import Gyre.Async.Witness.Control.BaseGate
import Gyre.Async.Witness.Control.EndsBase

namespace Gyre.Async

namespace Wit

def raiseKey (o : Out ℕ Z) : Out ℕ Z := ⟨o.sid, { o.body with key := o.body.key.map fun y => (y.1, y.2 + 1) }⟩

def holdRaised : List (St → List Ac) := [fun σ => [.loc 0 (.out (.holdOut (raiseKey (keyedE σ)) committee2 [1, 2]))]]

def unshownB (σ : St) : Bool :=
  σ.procs.any fun x => x.mem.any fun y => match y with
    | .holds o => σ.sigs.all fun z => decide (z.x ≠ .out o)
    | _ => false

theorem not_heldShown_of_unshown {c : Ctx Z Z ℕ} {σ : St} (h : unshownB σ = true) : ¬ c.HeldShown σ := by
  obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
  obtain ⟨y, hy, h⟩ := List.any_eq_true.1 h
  cases y <;> simp only [Bool.false_eq_true] at h
  case holds o =>
    intro hH
    obtain ⟨-, -, -, -, _, -, -, ⟨z, hz, -, e⟩, -⟩ := hH o ⟨x, hx, hy⟩
    exact of_decide_eq_true (List.all_eq_true.1 h z hz) e

theorem oneDecision_of_unsplit {σ : St} (h : ControlBase.splitB σ = false) : σ.OneDecision := fun e e' he he' hd => by
  by_contra hne
  have k : ControlBase.splitB σ = true := List.any_eq_true.2 ⟨e, ControlBase.heldAll_of_had he,
    List.any_eq_true.2 ⟨e', ControlBase.heldAll_of_had he', decide_eq_true ⟨hd, hne⟩⟩⟩
  rw [h] at k
  cases k

theorem not_outputsTrue_of_twoKeys {c : Ctx Z Z ℕ} {σ : St} (hg : c.Good) (hb : c.BitsOk) (hD : σ.OneDecision)
    (h : twoKeysB σ = true) : ¬ c.OutputsTrue Faults.none σ := by
  obtain ⟨x, hx, h⟩ := List.any_eq_true.1 h
  obtain ⟨y, hy, h⟩ := List.any_eq_true.1 h
  cases y <;> simp only [Bool.false_eq_true] at h
  case holds o =>
    obtain ⟨x', hx', h⟩ := List.any_eq_true.1 h
    obtain ⟨y', hy', h⟩ := List.any_eq_true.1 h
    cases y' <;> simp only [Bool.false_eq_true] at h
    case holds o' =>
      simp only [decide_eq_true_eq] at h
      obtain ⟨ho, ha, ha', hne⟩ := h
      intro hO
      obtain ⟨-, -, ys, hv, hk, -⟩ := hO hb o ⟨x, hx, hy⟩
      obtain ⟨-, -, ys', hv', hk', -⟩ := hO hb o' ⟨x', hx', hy'⟩
      rw [← ho] at hv' hk'
      rw [Output.valuesAre_unique hg hD hv hv'] at hk
      rw [hk] at ha hne
      rw [hk'] at ha' hne
      split_ifs at ha ha' hne <;> simp_all

theorem raised_run : playK (ctxE false plan0) (Faults.only .holdOutOtherHash) (keygenPhasesE ++ resharePhasesE ++ holdRaised)
    State.init (fun σ => noLuckIn (ctxE false plan0) σ && (unshownB σ && twoKeysB σ && !ControlBase.splitB σ)) =
      true := by
  decide +kernel

theorem cards_need_hash : (ctxE false plan0).Fails (Faults.only .holdOutOtherHash) (ctxE false plan0).HeldShown ∧
    (ctxE false plan0).Fails (Faults.only .holdOutOtherHash) ((ctxE false plan0).OutputsTrue Faults.none) ∧
    (ctxE false plan0).Fails (Faults.only .holdOutOtherHash) (ctxE false plan0).OneKey := by
  refine ⟨fails_of_run goodE preFreeE raised_run fun _ h => ?_, fails_of_run goodE preFreeE raised_run fun _ h => ?_,
    fails_of_run goodE preFreeE raised_run fun _ h => ?_⟩ <;>
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
  · exact not_heldShown_of_unshown h.1.1
  · exact not_outputsTrue_of_twoKeys goodE bitsOkE (oneDecision_of_unsplit h.2) h.1.2
  · exact not_oneKey' bitsOkE h.1.2

end Wit

end Gyre.Async
