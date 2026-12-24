import Refine.MoulinHelpedSealed.ChosenMoves.Proof.Plan
import Refine.MoulinHelpedSealed.Proof.Still
/-! # The steps of a batch read no use of a key as a public point -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes
open MoulinHelped.Sessions (Still Need Shares still_step still_asked)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type}

def Faired : Steps G α → Prop | .ret _ => True | .draw .. => False | .ask x k => fair x = true ∧ ∀ r, Faired (k r)
structure Fair (p : Steps G α) : Prop where out : Faired p
theorem Fair.ret (a : α) : Fair (pure a : Steps G α) := ⟨trivial⟩
theorem Fair.bind {p : Steps G α} {f : α → Steps G β} (h : Fair p) (h' : ∀ a, Fair (f a)) : Fair (p >>= f) := by
  show Fair (p.bind f)
  induction p with
  | ret a => exact h' a
  | draw q k ih => exact h.1.elim
  | ask z k ih => exact ⟨h.1.1, fun v => (ih v ⟨h.1.2 v⟩).1⟩
theorem Fair.map {p : Steps G α} (f : α → β) (h : Fair p) : Fair (f <$> p) := h.bind fun _ => .ret _
theorem Fair.each {n : ℕ} {f : Fin n → Steps G α} (h : ∀ j, Fair (f j)) : Fair (each n f) := by
  induction n with
  | zero => exact .ret _
  | succ n ih => exact (h 0).bind fun _ => (ih fun j => h j.succ).bind fun _ => .ret _
theorem Fair.via {Z : Type} {W : Z → Type} {p : Prog Z W α} {r : (z : Z) → Steps G (W z)} (h : Still p) (h' : ∀ z, Fair (r z)) : Fair (p.via r) := by
  induction p with
  | ret a => exact .ret _
  | draw q k ih => exact h.1.elim
  | ask z k ih => exact Fair.bind (p := r z) (h' z) fun v => ih v ⟨h.1 v⟩
theorem fair_want {x : Want G} (h : fair x = true) : Fair (want x) := ⟨h, fun _ => trivial⟩
theorem fair_mapM {f : α → Steps G β} (h : ∀ a, Fair (f a)) (l : List α) : Fair (l.mapM f) := by
  induction l with
  | nil => exact .ret _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => .ret _
theorem fair_needs (i : Party G) (D : Sealed.OnBytes.Form G V) (rid old f) (x : Need G) : Fair (needs i D rid old f x) := by
  rcases x with _ | ⟨_, _, _ | _⟩ | _ | _
  exacts [fair_want rfl, (fair_want rfl).bind fun _ => fair_want rfl, (fair_want rfl).bind fun _ => fair_want rfl, .ret _, fair_want rfl]
variable (a : Proc G) (i : Party G) (D : Sealed.OnBytes.Form G V) (l : Shares G)
theorem fair_inner (c old new k x) : Fair (a.inner i D l c old new k x) := by
  refine (Fair.via (still_step ..) (fair_needs i D _ _ _)).bind fun y => ?_
  dsimp only
  split
  · split
    exacts [Fair.bind (Fair.each fun _ => by exact fair_want (x := .tag ..) rfl) fun _ => .ret _, (Fair.ret _).bind fun _ => .ret _]
  · exact (Fair.ret _).bind fun _ => .ret _
theorem fair_coins (salt) : Fair (a.coins i salt) := by
  unfold Proc.coins; split
  exacts [(fair_want rfl).bind fun _ => Fair.map _ (Fair.each fun _ => by exact Fair.map _ (fair_want (x := .pub _) rfl)), .ret _]
theorem fair_deposit : Fair (a.deposit i D) := by
  unfold Proc.deposit; split
  exacts [(fair_want rfl).bind fun _ => (fair_want rfl).bind fun _ => (fair_want rfl).bind fun _ => .ret _, .ret _]
theorem fair_padded (k b v f next) : Fair (a.padded i k b v f next) := (fair_want rfl).bind fun _ => .ret _
theorem fair_take (armed x) : Fair (a.take i D l armed x) := by
  unfold Proc.take
  split
  · exact .ret _
  cases x with
  | first nonces list =>
    dsimp only; split
    swap; · exact .ret _
    refine (fair_want rfl).bind fun _ => ?_
    split
    · exact .ret _
    exact (fair_want rfl).bind fun _ => (fair_want rfl).bind fun _ => (fair_inner ..).bind fun _ => (fair_want rfl).bind fun _ =>
      Fair.bind (fair_mapM (fun _ => by exact fair_want (x := .pub _) rfl) _) fun _ =>
      Fair.bind (fair_mapM (fun _ => (fair_want (x := .runKey ..) rfl).bind fun _ => by exact fair_want (x := .pub _) rfl) _) fun _ => .ret _
  | reply r handed tags sum list own =>
    dsimp only; split
    swap; · exact .ret _
    refine (fair_want rfl).bind fun _ => ?_
    split
    · exact .ret _
    have rest (b : Bool) : Fair (if ¬ b ∨ r.request.1 ≠ [] then a.drop .nothing else do
        let th ← want (.hash (.view a.th r { list with of := «only» (taggers a.t a.depth) list }))
        let y ← a.inner i D l (← a.coins i r.sid) a.th th 0 (.inr (.reply r handed tags))
        let a := { a with th := th, past := r :: a.past, memory := y.2 }
        match y.1.1 with
        | .sent b => do
          let last := i ∉ a.t.holders ∧ commits a.memory
          let z ← want (.close .view th (taggers a.t a.depth) last (a.bytes i D b (← want (.seeds a.source a.first)) y.1.2))
          pure (some (.sealed z, { a with live := ¬ last }))
        | .complaint j => a.drop (.complaint j)
        | _ => a.deposit i D) := by
      split
      · exact .ret _
      refine (fair_want rfl).bind fun _ => (fair_coins ..).bind fun _ => (fair_inner ..).bind fun y => ?_
      dsimp only
      split
      · exact (fair_want rfl).bind fun _ => (fair_want rfl).bind fun _ => .ret _
      · exact .ret _
      · exact fair_deposit ..
    dsimp only
    split
    · exact (Fair.ret _).bind rest
    · cases sum
      exacts [(Fair.ret false).bind rest, (fair_want rfl).bind rest]
  | handed marks =>
    dsimp only; split
    exacts [Fair.bind (fair_mapM (fun _ => by exact fair_want (x := .expects ..) rfl) _) fun _ => .ret _, .ret _]
  | stop =>
    dsimp only; split
    swap; · exact .ret _
    unfold Proc.stop; split
    exacts [.ret _, (fair_want rfl).bind fun _ => Fair.bind (fair_mapM (fun _ => by exact fair_want (x := .runKey ..) rfl) _) fun _ => (fair_want rfl).bind fun _ => .ret _]
  | sign k r =>
    dsimp only; split
    swap; · exact .ret _
    unfold Proc.sign; split
    exacts [(fair_want rfl).bind fun _ => (fair_inner ..).bind fun _ => .ret _, .ret _]
  | online k x tags =>
    dsimp only; split
    swap; · exact .ret _
    unfold Proc.online; split
    swap; · exact .ret _
    split
    exacts [(fair_want rfl).bind fun _ => (fair_inner ..).bind fun _ => .ret _, .ret _]
  | fast k r =>
    dsimp only; split
    swap; · exact .ret _
    unfold Proc.fast; split
    swap; · exact .ret _
    split
    · exact .ret _
    refine (fair_want rfl).bind fun _ => (Fair.via (still_asked _) fun _ => fair_want rfl).bind fun y => ?_
    split
    exacts [fair_padded .., .ret _]
  | sum k y =>
    dsimp only; unfold Proc.sum; split
    swap; · exact .ret _
    split
    swap; · exact .ret _
    refine (Fair.via (still_asked _) fun _ => fair_want rfl).bind fun y => ?_
    dsimp only
    split
    swap; · exact .ret _
    split
    · refine (fair_want rfl).bind fun _ => ?_
      split
      exacts [.ret _, (fair_want rfl).bind fun _ => fair_padded ..]
    · refine (Fair.ret _).bind fun _ => ?_
      split
      exacts [.ret _, (fair_want rfl).bind fun _ => fair_padded ..]
  | drop => dsimp only; split <;> exact .ret _
  | spoil k => exact .ret _
  | pass => exact .ret _
theorem fair_reads (y) : Fair (a.reads i D l y) := by
  cases y with
  | reply y =>
    simp only [Proc.reads]
    split_ifs
    all_goals first | exact .ret _ | exact (fair_want rfl).bind fun _ => .ret _ | exact (Fair.ret _).bind fun _ => .ret _
  | _ => exact .ret _
end Refine.MoulinHelpedSealed.ChosenMoves
