import MoulinHelped.Sealed.Proof.Eval
import MoulinHelped.Sealed.Proof.NodesRounds
/-! # The steps of a machine draw nothing -/
noncomputable section
namespace MoulinHelped.Sealed
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type}

theorem still_want (x : Want G) : Still (want x) := ⟨fun _ => trivial⟩
theorem still_mapM {f : α → Steps G β} (h : ∀ a, Still (f a)) (l : List α) : Still (l.mapM f) := ⟨noDraw_mapM (fun a => (h a).1) l⟩
theorem still_needs (i : Party G) (rid old new) (x : Need G) : Still (needs i rid old new x) := by
  rcases x with _ | ⟨_, _, _ | _⟩ | _ | _
  exacts [still_want _, (still_want _).bind fun _ => still_want _, (still_want _).bind fun _ => still_want _, still_want _, still_want _]
variable (a : Proc G) (i : Party G) (D : Form G V) (l : Shares G)
theorem still_inner (c old new k x) : Still (a.inner i D l c old new k x) := (still_step ..).via (still_needs i _ _ _)
theorem still_coins (salt) : Still (a.coins i salt) := by
  unfold Proc.coins; split
  exacts [(still_want _).bind fun _ => Still.map _ (Still.each fun _ => by exact Still.map _ (still_want (.pub _))), .ret _]
theorem still_deposit : Still (a.deposit i D) := by
  unfold Proc.deposit; split
  exacts [(still_want _).bind fun _ => (still_want _).bind fun _ => (still_want _).bind fun _ => .ret _, .ret _]
theorem still_ora (p : PostCommit G β) : Still ((asked p).via (want (G := G) <| .ora ·)) := (still_asked p).via fun z => still_want (.ora z)
theorem still_padded (k b v f next) : Still (a.padded i k b v f next) := (still_want _).bind fun _ => .ret _
theorem still_fast (k r) : Still (a.fast i D l k r) := by
  unfold Proc.fast; split
  swap; · exact .ret _
  split
  · exact .ret _
  refine (still_want _).bind fun _ => (still_ora _).bind fun _ => ?_
  split
  exacts [still_padded .., .ret _]
theorem still_sum (k y) : Still (a.sum i k y) := by
  unfold Proc.sum; split
  swap; · exact .ret _
  split
  swap; · exact .ret _
  refine (still_ora _).bind fun _ => ?_
  split
  swap; · exact .ret _
  dsimp only
  repeat' first | exact .ret _ | exact still_padded .. | exact still_want _ | refine Still.bind ?_ fun _ => ?_ | split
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
  | reply r handed tags sum list =>
    dsimp only; split
    swap; · exact .ret _
    refine (still_want _).bind fun _ => ?_
    split
    · exact .ret _
    have rest (b : Bool) : Still (if ¬ b ∨ r.request.1 ≠ [] then a.drop .nothing else do
        let th ← want (.hash (.view a.th r (only (taggers a.t a.depth) list)))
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
  | fast k r => dsimp only; split; exacts [still_fast .., .ret _]
  | sum k y => exact still_sum ..
theorem still_desk (d : Desk G V) (x) : Still (d.step i D l x) := by
  unfold Desk.step
  split
  · exact .ret _
  · exact .ret _
  · split
    exacts [(still_want _).map _, .ret _]
  · exact .ret _
  · split
    swap; · exact .ret _
    refine (still_take ..).bind fun y => ?_
    split <;> exact .ret _
end MoulinHelped.Sealed
