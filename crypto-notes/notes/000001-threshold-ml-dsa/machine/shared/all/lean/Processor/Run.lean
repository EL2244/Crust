import Processor.Call
/-! The relation Ends and the function result. -/
namespace Threshold.Processor
open Lang Classical

variable {c : Call} {move : State → Option (Events × State)} {s : State} {l l' : Events}
/-- **A state has at most one run.** -/
theorem Call.Ends.unique (h : c.Ends move s l) (h' : c.Ends move s l') : l = l' := by
  induction h generalizing l' with
  | back a => cases h' <;> first | rfl | contradiction
  | stuck a b =>
    cases h' with
    | back => contradiction
    | stuck => rfl
    | step _ e => rw [b] at e; cases e
  | step a b _ ih =>
    cases h' with
    | back => contradiction
    | stuck _ e => rw [b] at e; cases e
    | step _ e r => rw [b] at e; cases e; rw [ih r]
/-- **The events of a run are the result.** -/
theorem Call.Ends.result (h : c.Ends move s l) : c.result move s = l := by
  rw [Call.result, dif_pos ⟨l, h⟩]
  exact (choose_spec (⟨l, h⟩ : ∃ l, c.Ends move s l)).unique h
theorem Call.result_never (h : ¬ ∃ l, c.Ends move s l) : c.result move s = [.fault] := dif_neg h
theorem Call.ends_or (c : Call) (move) (s : State) : c.Ends move s (c.result move s) ∨ c.result move s = [.fault] :=
  (em _).imp (fun ⟨_, h⟩ => h.result ▸ h) Call.result_never
/-- **A result without fault comes from a run.** -/
theorem Call.ends_result (h : Ev.fault ∉ c.result move s) : c.Ends move s (c.result move s) :=
  (c.ends_or move s).resolve_right fun e => h (e ▸ List.mem_cons_self)
theorem Call.Ends.congr {c' : Call} (b : c.P.back = c'.P.back) (e : c.last = c'.last) (h : c.Ends move s l) : c'.Ends move s l := by
  induction h with
  | back a => exact e ▸ .back (b ▸ a)
  | stuck a z => exact .stuck (b ▸ a) z
  | step a z _ ih => exact .step (b ▸ a) z ih
theorem Call.result_congr {c' : Call} (b : c.P.back = c'.P.back) (e : c.last = c'.last) : c.result move s = c'.result move s :=
  (em _).elim (fun ⟨_, h⟩ => h.result.trans (h.congr b e).result.symm) fun n =>
    (Call.result_never n).trans (Call.result_never fun ⟨_, h⟩ => n ⟨_, h.congr b.symm e.symm⟩).symm

end Threshold.Processor
