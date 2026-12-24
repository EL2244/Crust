import ExactSeeds.Robust.Proof.RulesPlan
/-! # The steps of the parties under changed rules

A control changes one rule of the parties and shows that a claim then fails. This file names six rules that a control may change, and
repeats the steps of the bookkeeping with these rules as parameters. With the rules of the protocol they are the steps that the host
takes. The values that places show are free in these steps, and the true value of Top is 0. -/
noncomputable section
namespace ExactSeeds.Robust.Witness
open Classical Finset Function Common Robust.Proof
open Protocol (Hold Item Batch Val partsOf newOf topsIn)

/-- The rules that a control may change: the count of parties on which Top runs, the least number of online parties, whether the gate is
marked only at Low, whether a check passes once all honest online parties have committed, and whether a party starts on any gate or on
any attempt. -/
structure Knobs where (quorum online : ℕ) (late commit anyGate anyAttempt : Bool)
/-- The rules of the protocol. -/
def standard (f : ℕ) : Knobs := ⟨2 * f + 1, 2 * f + 1, false, false, false, false⟩

namespace Knobs
variable {Γ : Profile} (K : Knobs) (C : Finset (Fin Γ.N)) (cap : ℕ) (E : Request Γ → Option Reply → ℕ → Vec 6 ℤ)
def Quorum (st : State Γ Unit) (r : Request Γ) : Prop := K.quorum ≤ #{j ∈ r.O | j ∈ C ∨ ∃ x ∈ (st.party j).runs, x.req = r}
def MayStart (st : State Γ Unit) (i : Fin Γ.N) (r : Request Γ) : Prop :=
  let p := st.party i
  i ∈ r.O ∧ K.online ≤ #r.O ∧ r.attempts ≠ [] ∧ r.attempts.Nodup ∧ r.gates.Nodup ∧
  (r.gates ≠ [] ∧ (range r.gates.length).image r.gateSlot ⊆ (range r.attempts.length).image r.slot) ∧
  (K.anyAttempt = false → ∀ a ∈ r.attempts, p.ready a = true) ∧ (K.anyGate = false → ∀ g ∈ r.gates, p.hold .gate g = .free) ∧
  (∀ x ∈ r.attempts ++ r.gates, ∃ P ∈ st.preparers x, r.O ⊆ P) ∧ Γ.admits r.msg ∧ r.msg ∈ p.approves
def MayLook (st : State Γ Unit) (r : Request Γ) (v : List Reply) (a : ℕ) : Prop :=
  K.online ≤ #r.O ∧ Sent C st r v ∧ a < r.attempts.length ∧ ∃ y, st.owner y = some (r.name a)
/-- Under the late mark a reveal marks nothing, and the step of Low makes the mark that the reveal of check 1 makes in the protocol. -/
def act (p : Local Γ) (n : ℕ) (x : Run Γ) : Step → Local Γ
  | .reveal k a g => if K.late then { p with runs := p.runs.set n x } else p.act n x (.reveal k a g)
  | .low a g => p.act n x (if K.late then .reveal .first a g else .low a g)
  | s => p.act n x s
def replyAt (p : Local Γ) (n : ℕ) (r : Request Γ) (e : ℕ → Vec 6 ℤ) (v : List Reply) (x : Reply) : Local Γ :=
  let q := K.act p n ⟨r, v ++ [x], true⟩ (r.step e (v ++ [x]))
  { q with refused := ((List.range r.attempts.length).filter (r.Refuses e v x)).map (⟨r, v ++ [x], ·⟩) ++ q.refused }
/-- A check passes on true rows, once all honest online parties have sent their reveal, or only their commit, one round before. -/
def Allowed (st : State Γ Unit) (r : Request Γ) (v : List Reply) (x : Reply) : Prop :=
  ∀ k a g, stepAt E r v = .reveal k a g → x = .pass →
    Sent C st r (if K.commit then v.dropLast else v) ∧ MayPass univ st r v k a 0

/-- One ask that is not refused and changes the state, under the rules `K`. -/
inductive Move (st : State Γ Unit) : State Γ Unit → Prop
  | approve i msg : Move st (put st i { st.party i with approves := msg :: (st.party i).approves })
  | name r : Move st { st with batches := st.batches ++ [⟨r, false, false, false⟩] }
  | join i b B : st.batches[b]? = some B → i ∉ C → MayJoin st i b B.req → Move st (put st i (joinAt (st.party i) b B.req))
  | go b B : MayGo C cap st b B → Move st { st with
      batches := st.batches.set b { B with going := true }, count := st.count + B.req.attempts.length
      owner := fun x => if x ∈ partsOf B.req .kept then some (b, (partsOf B.req .kept).idxOf x) else st.owner x }
  | spoil b r : st.batches[b]? = some ⟨r, true, false, false⟩ →
      Move st { st with batches := st.batches.set b ⟨r, true, true, false⟩ }
  | verdict i b B (pass : Bool) : st.batches[b]? = some B → i ∉ C → (st.party i).joined b = some true →
      (pass → B.going ∧ !B.spoiled) → Move st { put st i ((st.party i).verdict b B.req pass) with
        batches := st.batches.set b { B with passed := B.passed || pass } }
  | start i r : i ∉ C → K.MayStart st i r → ¬ K.Quorum C (put st i (startAt (st.party i) r)) r →
      Move st (put st i (startAt (st.party i) r))
  | fire i r l : i ∉ C → K.MayStart st i r → K.Quorum C (put st i (startAt (st.party i) r)) r →
      SignedAfter r.attempts r.msg st l → Move st (settleAll r.attempts r.msg (put st i (startAt (st.party i) r)) l ())
  | shift r v a side named y : K.MayLook C st r v a → ShiftAt st r v a side → Move st { st with
      seen := (r, v, a, .shifts y) :: st.seen
      errors := update st.errors (r.name a) (update (st.errors (r.name a)) side (some ((st.errors (r.name a) side).getD named))) }
  | mark r v a side y : K.MayLook C st r v a → MarkAt v a side → st.errors (r.name a) side ≠ none →
      Move st { st with seen := (r, v, a, .marks y) :: st.seen }
  | reply i n r v x l gv : (st.party i).runs[n]? = some ⟨r, v, true⟩ → i ∉ C → K.Allowed C E st r v x → Adds E r (v ++ [x]) l →
      Move st { put st i (K.replyAt (st.party i) n r (E r (v ++ [x]).head?) v x) with seen := l ++ st.seen, given := gv }
  | audit i l : i ∉ C → (st.party i).MayAudit l → Move st (put st i (auditAt (st.party i) l))
  | closeRun i n x : (st.party i).runs[n]? = some x → x.live → Move st (put st i ((st.party i).closeRun n x))
  | closeAttempt i a : (st.party i).ready a → Move st (put st i ((st.party i).close [a]))
  | drop i k x : (st.party i).hold k x = .free → Move st (put st i (dropAt (st.party i) k x))
  | restart i : Move st (put st i (restartAt (st.party i)))
/-- The states that these steps reach from the start. -/
inductive Walk : State Γ Unit → Prop
  | start : Walk (State.start ())
  | step {st st'} : Walk st → K.Move C cap E st st' → Walk st'
end Knobs

section Standard
variable {Γ : Profile} {C : Finset (Fin Γ.N)} {cap : ℕ} {E : Request Γ → Option Reply → ℕ → Vec 6 ℤ} {st st' : State Γ Unit}
theorem mayStart_standard {i r} : (standard Γ.f).MayStart st i r ↔ MayStart st i r := by
  simp only [Knobs.MayStart, MayStart, standard, forall_const]
theorem replyAt_standard (p : Local Γ) (n r e v x) : (standard Γ.f).replyAt p n r e v x = replyAt p n r e v x := by
  unfold Knobs.replyAt replyAt
  cases r.step e (v ++ [x]) <;> rfl
theorem allowed_standard {r v x} : (standard Γ.f).Allowed C E st r v x ↔ Allowed C E (fun _ _ => 0) st r v x :=
  forall₅_congr fun _ _ _ _ _ => ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, fun j _ k => (k (mem_univ j)).elim, h.2⟩⟩
theorem move_standard : (standard Γ.f).Move C cap E st st' ↔ Next C cap E (fun _ _ => 0) st st' := by
  constructor <;> intro h
  · cases h with
    | approve i m => exact .approve i m
    | name r => exact .name r
    | join i b B h₁ h₂ h₃ => exact .join i b B h₁ h₂ h₃
    | go b B h => exact .go b B () h
    | spoil b r h => exact .spoil b r () h
    | verdict i b B p h₁ h₂ h₃ h₄ => exact .verdict i b B p h₁ h₂ h₃ h₄
    | start i r h₁ h₂ h₃ => exact .start i r h₁ (mayStart_standard.1 h₂) h₃
    | fire i r l h₁ h₂ h₃ h₄ => exact .fire i r l () h₁ (mayStart_standard.1 h₂) h₃ h₄
    | shift r v a s n y h₁ h₂ => exact .shift r v a s n y () h₁ h₂
    | mark r v a s y h₁ h₂ h₃ => exact .mark r v a s y () h₁ h₂ h₃
    | reply i n r v x l gv h₁ h₂ h₃ h₄ => rw [replyAt_standard]; exact .reply i n r v x l gv () h₁ h₂ (allowed_standard.1 h₃) h₄
    | audit i l h₁ h₂ => exact .audit i l h₁ h₂
    | closeRun i n x h₁ h₂ => exact .closeRun i n x h₁ h₂
    | closeAttempt i a h => exact .closeAttempt i a h
    | drop i k x h => exact .drop i k x h
    | restart i => exact .restart i
  · cases h with
    | approve i m => exact .approve i m
    | name r => exact .name r
    | join i b B h₁ h₂ h₃ => exact .join i b B h₁ h₂ h₃
    | go b B _ h => exact .go b B h
    | spoil b r _ h => exact .spoil b r h
    | verdict i b B p h₁ h₂ h₃ h₄ => exact .verdict i b B p h₁ h₂ h₃ h₄
    | start i r h₁ h₂ h₃ => exact .start i r h₁ (mayStart_standard.2 h₂) h₃
    | fire i r l _ h₁ h₂ h₃ h₄ => exact .fire i r l h₁ (mayStart_standard.2 h₂) h₃ h₄
    | shift r v a s n y _ h₁ h₂ => exact .shift r v a s n y h₁ h₂
    | mark r v a s y _ h₁ h₂ h₃ => exact .mark r v a s y h₁ h₂ h₃
    | reply i n r v x l gv _ h₁ h₂ h₃ h₄ => rw [← replyAt_standard]; exact .reply i n r v x l gv h₁ h₂ (allowed_standard.2 h₃) h₄
    | audit i l h₁ h₂ => exact .audit i l h₁ h₂
    | closeRun i n x h₁ h₂ => exact .closeRun i n x h₁ h₂
    | closeAttempt i a h => exact .closeAttempt i a h
    | drop i k x h => exact .drop i k x h
    | restart i => exact .restart i
/-- With the rules of the protocol, the steps under changed rules reach the states that the steps of the bookkeeping reach. -/
theorem walk_standard : (standard Γ.f).Walk C cap E st ↔ Reach C cap E (fun _ _ => 0) st := by
  constructor <;> intro h
  · induction h with
    | start => exact .start ()
    | step _ m ih => exact ih.step (move_standard.1 m) fun _ _ => rfl
  · induction h with
    | start _ => exact .start
    | step _ m _ ih => exact ih.step (move_standard.2 m)
end Standard
end ExactSeeds.Robust.Witness
