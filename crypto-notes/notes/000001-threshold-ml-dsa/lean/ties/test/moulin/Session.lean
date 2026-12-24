import Meter
/-! One session between a coordinator and its parties, as support/run.rs of moulin-majority and moulin-helped plays it. -/
open Aeneas Aeneas.Std moulin_majority Replay

/-- A party waits for bytes, sends a message, fails or has ended with a result. -/
inductive Seat (α : Type) | takes (step : Slice U8 → Seat α) | sends (m : ByteArray) (next : Seat α) | fails (e : String) | ended (a : α)
instance {α : Type} : Inhabited (Seat α) := ⟨.fails ""⟩
def Seat.waits {α : Type} (f : Slice U8 → E (Seat α × ByteArray)) : Seat α :=
  .takes fun y => match f y with | .ok (s, m) => .sends m s | .error e => .fails e
def need {α ε : Type} : core.result.Result α ε → E α | .Ok a => .ok a | .Err _ => .error "the code aborts"
partial def rounds {σ τ α : Type} (round : σ → Slice U8 → Result (core.result.Result (Step τ) Abort × σ)) (after : σ → τ → Seat α)
    (s : σ) : Seat α := .waits fun y => do
  let (r, s) ← round s y
  match ← need r with
  | .Send m => .ok (rounds round after s, ofVec m)
  | .Done x m => .ok (after s x, ofVec m)
def opens {σ α : Type} (start : Slice U8 → Result (core.result.Result (σ × alloc.vec.Vec U8) Abort)) (k : σ → Seat α) : Seat α :=
  .waits fun y => do let (s, m) ← need (← start y); .ok (k s, ofVec m)
/-- A session from its task to the coordinator's result, or none if the coordinator fails. The answers to the last reply count if answers is set.
Each place that each lists gets these bytes in place of the task. -/
partial def session {δ ρ ε α : Type} (places : δ → Result (List Nat))
    (round : δ → Slice (Option (alloc.vec.Vec U8)) → Result (core.result.Result (coordinator.Turn ρ) ε × δ))
    (desk : δ) (task : alloc.vec.Vec U8) (seats : List (Nat × Seat α)) (answers : Bool := false)
    (each : List ByteArray := []) :
    M (Option (ρ × List α × List (Option (alloc.vec.Vec U8)))) := do
  let hand (counts : Bool) (seats : List (Nat × Seat α)) (sent : List (Nat × ByteArray)) := do
    let jobs := sent.filterMap fun (j, y) => match seats.lookup j with 
      | some (.takes f) => some (j, y, fun y => match f y with | .sends m s => .ok (s, m) | .fails e => .error e | _ => .error "") | _ => none
    let got := (jobs.map (·.1)).zip (← carry counts jobs)
    pure (seats.map fun (j, s) => (j, ((got.lookup j).map (·.1)).getD s), got.map fun (j, x) => (j, x.2))
  let rec go (desk : δ) (seats : List (Nat × Seat α)) (got : List (Nat × ByteArray)) := do
    let now ← done (places desk)
    let (r, desk) ← done (round desk (sliceOf (now.map fun j => (got.lookup j).map vec)))
    let sent (reply : wire.Reply) := now.zipIdx.mapM fun (j, p) => do return (j, ofVec (← done (reply.to (usize p))))
    match r with
    | .Err _ => return none
    | .Ok (.Reply reply) => let (seats, got) ← hand true seats (← sent reply); go desk seats got
    | .Ok (.Done x reply) =>
      let (seats, got) ← if reply.private.val.isEmpty then pure (seats, []) else hand answers seats (← sent reply)
      return some (x, seats.filterMap (fun | (_, .ended a) => some a | _ => none), now.map fun j => (got.lookup j).map vec)
  let (seats, got) ← hand true seats ((← done (places desk)).zipIdx.map fun (j, p) => (j, each.getD p (ofVec task)))
  go desk seats got
def confirms {σ : Type} (confirm : σ → Slice U8 → Result (core.result.Result Unit Abort)) (s : σ) (x : committee.Share) : Seat (Option committee.Share) :=
  .waits fun y => do need (← confirm s y); .ok (.ended (some x), .empty)
def points (v : alloc.vec.Vec U8) : List Nat := v.val.map (·.val - 1)

