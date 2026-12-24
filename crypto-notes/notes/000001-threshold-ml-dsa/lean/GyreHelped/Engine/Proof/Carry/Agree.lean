import GyreHelped.Engine.Proof.Steps
/-! # What a run reads of the table

Every value that the game computes for a run reads the table `ω` only at that run's places: its streams, its holders' keys and its
helpers' blinds. So two tables that agree at a run's places (`Table.Agree`) give the same processes, keys and moves in that run. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common
variable {p : Setup} {L : Layer.LockField}

/-- Two tables agree at the places of run `r`. -/
structure Table.Agree (r : Run p) (ω ω' : Table p L) : Prop where
  streams : ∀ (d : Dealing p) (k : Fin 8) (a b : Role p) (x : Fin p.len), ω.1 (r, d, k, a, b, x) = ω'.1 (r, d, k, a, b, x)
  keys : ∀ i e, ω.2.1 (r, i, e) = ω'.2.1 (r, i, e)
  blinds : ∀ a e, ω.2.2 (r, a, e) = ω'.2.2 (r, a, e)

/-- A process found for run `r` is of run `r`. -/
theorem keyProc_run {r : Run p} {s : State p L} {y : Role p} {x : Proc p 1} (hx : s.keyProc y r = some x) : x.run = r := by
  have := List.find?_some hx
  simp only [decide_eq_true_eq] at this
  exact this.2

namespace Table.Agree
variable {r : Run p} {ω ω' : Table p L} (h : Table.Agree r ω ω')
include h
theorem streams_eq : ω.streams r = ω'.streams r := by
  funext d k a b x
  unfold Table.streams
  split
  · exact h.streams _ _ _ _ _
  · rfl
theorem key_eq : ω.key r = ω'.key r := by funext i e; exact h.keys i e
theorem blind_eq : ω.blind r = ω'.blind r := by funext a e; exact h.blinds a e
theorem stream_eq {κ : ℕ} (x : Proc p κ) (hx : x.run = r) : x.stream ω = x.stream ω' := by
  funext d k a b
  unfold Proc.stream
  rw [hx, h.streams_eq]
theorem streams_proc_eq {κ : ℕ} (x : Proc p κ) (hx : x.run = r) : x.streams ω = x.streams ω' := by
  funext d k i j
  unfold Proc.streams
  rw [h.stream_eq x hx]
theorem held_eq {κ : ℕ} (x : Proc p κ) (hx : x.run = r) : x.held ω = x.held ω' := by
  funext d V k
  unfold Proc.held
  rw [h.streams_proc_eq x hx]
variable (expandA : Rho → Mat) (sl : Key.Slots L)
theorem signPlan_eq (x : Proc p p.κ) (hx : x.run = r) : x.signPlan expandA ω = x.signPlan expandA ω' := by
  funext V
  unfold Proc.signPlan
  rw [h.held_eq x hx]
theorem signAt_eq (x : Proc p p.κ) (hx : x.run = r) : x.signAt expandA ω = x.signAt expandA ω' := by
  funext V
  unfold Proc.signAt
  rw [h.signPlan_eq expandA x hx]
theorem dealtValues_eq : dealtValues sl ω r = dealtValues sl ω' r := by
  funext a
  unfold dealtValues keyValues
  rw [h.key_eq, h.blind_eq]
theorem forms_eq (x : Proc p 1) (hx : x.run = r) : x.forms sl ω = x.forms sl ω' := by
  funext V
  unfold Proc.forms
  rw [h.stream_eq x hx, hx, h.dealtValues_eq sl]
theorem formsSent_eq (x : Proc p 1) (hx : x.run = r) : formsSent sl ω x = formsSent sl ω' x := by
  funext b
  unfold formsSent
  rw [h.stream_eq x hx, hx, h.dealtValues_eq sl]
theorem keyBatch1_eq (x : Proc p 1) (hx : x.run = r) : keyBatch1 ω x = keyBatch1 ω' x := by
  funext j V
  unfold keyBatch1
  rw [h.held_eq x hx]
theorem keyPlan_eq (x : Proc p 1) (hx : x.run = r) : x.keyPlan expandA sl ω = x.keyPlan expandA sl ω' := by
  funext V
  unfold Proc.keyPlan
  rw [h.forms_eq sl x hx, h.held_eq x hx]
theorem keyAt_eq (x : Proc p 1) (hx : x.run = r) : x.keyAt expandA sl ω = x.keyAt expandA sl ω' := by
  funext V
  unfold Proc.keyAt
  rw [h.keyPlan_eq expandA sl x hx]
theorem helperKey_eq (s : State p L) (j : Fin p.M) : helperKey expandA sl ω s j r = helperKey expandA sl ω' s j r := by
  unfold helperKey
  exact Option.bind_congr fun x hx => by rw [h.keyAt_eq expandA sl x (keyProc_run hx)]
theorem batch1Out_eq (s : State p L) (j : Fin p.M) : batch1Out ω s j r = batch1Out ω' s j r := by
  unfold batch1Out
  exact Option.bind_congr fun x hx => by rw [h.keyBatch1_eq x (keyProc_run hx)]
theorem keyOf_eq (s : State p L) : keyOf expandA ω s r = keyOf expandA ω' s r := by
  unfold keyOf
  simp only [h.batch1Out_eq s]
theorem maskStreams_eq (x : Proc p 1) (hx : x.run = r) : x.maskStreams ω = x.maskStreams ω' := by
  unfold Proc.maskStreams
  rw [h.stream_eq x hx]
end Table.Agree
end GyreHelped.Engine
