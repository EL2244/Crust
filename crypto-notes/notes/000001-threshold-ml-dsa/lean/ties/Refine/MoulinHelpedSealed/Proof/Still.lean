import MoulinHelped.Sealed.OnBytes.Process
import MoulinHelped.Sealed.Proof.Inner.NoDraws
/-! # The steps of a machine draw nothing -/
noncomputable section
namespace Refine.MoulinHelpedSealed.Calm
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes
open MoulinHelped.Sessions (Still Need Shares still_step still_asked)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type}

theorem still_want (x : Want G) : Still (want x) := ⟨fun _ => trivial⟩
theorem still_mapM {Z : Type} {W : Z → Type} {f : α → Prog Z W β} (h : ∀ a, Still (f a)) (l : List α) : Still (l.mapM f) := by
  induction l with
  | nil => exact .ret _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => .ret _
theorem still_needs (i : Party G) (D : Sealed.OnBytes.Form G V) (rid old f) (x : Need G) : Still (needs i D rid old f x) := by
  rcases x with _ | ⟨_, _, _ | _⟩ | _ | _
  exacts [still_want _, (still_want _).bind fun _ => still_want _, (still_want _).bind fun _ => still_want _, .ret _, still_want _]
variable (a : Proc G) (i : Party G) (D : Sealed.OnBytes.Form G V) (l : Shares G)
theorem still_inner (c old new k x) : Still (a.inner i D l c old new k x) := by
  refine ((still_step ..).via (still_needs i D _ _ _)).bind fun y => ?_
  dsimp only
  split
  · split
    exacts [Still.bind (Still.each fun _ => by exact still_want (.tag ..)) fun _ => .ret _, (Still.ret _).bind fun _ => .ret _]
  · exact (Still.ret _).bind fun _ => .ret _
theorem still_coins (salt) : Still (a.coins i salt) := by
  unfold Proc.coins; split
  exacts [(still_want _).bind fun _ => Still.map _ (Still.each fun _ => by exact Still.map _ (still_want (.pub _))), .ret _]
theorem still_deposit : Still (a.deposit i D) := by
  unfold Proc.deposit; split
  exacts [(still_want _).bind fun _ => (still_want _).bind fun _ => (still_want _).bind fun _ => .ret _, .ret _]
theorem still_padded (k b v f next) : Still (a.padded i k b v f next) := (still_want _).bind fun _ => .ret _
theorem still_take (armed x) : Still (a.take i D l armed x) := by
  unfold Proc.take
  split
  · exact .ret _
  cases x with
  | first nonces list =>
    dsimp only; split
    swap; · exact .ret _
    refine (still_want _).bind fun _ => ?_
    split
    · exact .ret _
    exact (still_want _).bind fun _ => (still_want _).bind fun _ => (still_inner ..).bind fun _ => (still_want _).bind fun _ =>
      Still.bind (still_mapM (fun _ => by exact still_want (.pub _)) _) fun _ =>
      Still.bind (still_mapM (fun _ => (still_want (.runKey ..)).bind fun _ => by exact still_want (.pub _)) _) fun _ => .ret _
  | reply r handed tags sum list own =>
    dsimp only; split
    swap; · exact .ret _
    refine (still_want _).bind fun _ => ?_
    split
    · exact .ret _
    have rest (b : Bool) : Still (if ¬ b ∨ r.request.1 ≠ [] then a.drop .nothing else do
        let th ← want (.hash (.view a.th r { list with of := only (taggers a.t a.depth) list }))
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
      refine (still_want _).bind fun _ => (still_coins ..).bind fun _ => (still_inner ..).bind fun y => ?_
      dsimp only
      split
      · exact (still_want _).bind fun _ => (still_want _).bind fun _ => .ret _
      · exact .ret _
      · exact still_deposit ..
    dsimp only
    split
    · exact (Still.ret _).bind rest
    · cases sum
      exacts [(Still.ret false).bind rest, (still_want _).bind rest]
  | handed marks =>
    dsimp only; split
    exacts [Still.bind (still_mapM (fun _ => by exact still_want (.expects ..)) _) fun _ => .ret _, .ret _]
  | stop =>
    dsimp only; split
    swap; · exact .ret _
    unfold Proc.stop; split
    exacts [.ret _, (still_want _).bind fun _ => Still.bind (still_mapM (fun _ => by exact still_want (.runKey ..)) _) fun _ => (still_want _).bind fun _ => .ret _]
  | sign k r =>
    dsimp only; split
    swap; · exact .ret _
    unfold Proc.sign; split
    exacts [(still_want _).bind fun _ => (still_inner ..).bind fun _ => .ret _, .ret _]
  | online k x tags =>
    dsimp only; split
    swap; · exact .ret _
    unfold Proc.online; split
    swap; · exact .ret _
    split
    exacts [(still_want _).bind fun _ => (still_inner ..).bind fun _ => .ret _, .ret _]
  | fast k r =>
    dsimp only; split
    swap; · exact .ret _
    unfold Proc.fast; split
    swap; · exact .ret _
    split
    · exact .ret _
    refine (still_want _).bind fun _ => ((still_asked _).via fun _ => still_want _).bind fun y => ?_
    split
    exacts [still_padded .., .ret _]
  | sum k y =>
    dsimp only; unfold Proc.sum; split
    swap; · exact .ret _
    split
    swap; · exact .ret _
    refine ((still_asked _).via fun _ => still_want _).bind fun y => ?_
    dsimp only
    split
    swap; · exact .ret _
    split
    · refine (still_want _).bind fun _ => ?_
      split
      exacts [.ret _, (still_want _).bind fun _ => still_padded ..]
    · refine (Still.ret _).bind fun _ => ?_
      split
      exacts [.ret _, (still_want _).bind fun _ => still_padded ..]
  | drop => dsimp only; split <;> exact .ret _
  | spoil k => exact .ret _
  | pass => exact .ret _
theorem still_reads (y) : Still (a.reads i D l y) := by
  cases y with
  | reply y =>
    simp only [Proc.reads]
    split_ifs
    all_goals first | exact .ret _ | exact (still_want _).bind fun _ => .ret _ | exact (Still.ret _).bind fun _ => .ret _
  | _ => exact .ret _
theorem still_give (d : Desk G V) (p x) : Still (d.give i D l p x) := by
  unfold Desk.give
  split
  swap; · exact .ret _
  refine (still_take ..).bind fun y => ?_
  split <;> exact .ret _
theorem still_desk (d : Desk G V) (x) : Still (d.step i D l x) := by
  unfold Desk.step
  split
  · exact .ret _
  · exact .ret _
  · split
    exacts [(still_want _).map _, .ret _]
  · exact .ret _
  · exact still_give ..
  · refine Still.bind ?_ fun _ => (still_give ..).bind fun _ => .ret _
    cases d.procs _
    exacts [.ret _, still_reads ..]
end Refine.MoulinHelpedSealed.Calm
