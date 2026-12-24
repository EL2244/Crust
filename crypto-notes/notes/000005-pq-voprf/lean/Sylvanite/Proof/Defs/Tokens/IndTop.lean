import Sylvanite.Proof.Defs.Tokens.IndGame
/-! The game of IndGame.lean as an adversary of `Engine.hosted`, which follows the leakage itself. -/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Ind
open Final hiding Bytes
open Final.Model machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Sylvanite.Ind

/-- For one client: the leakage, the number of its store, and the numbers of its objects. -/
structure Side where
  whole : Whole := {}
  no : ℕ := 0
  obj : Bool → ℕ → Option ℕ := fun _ _ => none

/-- The counters of the game, and those of objects and headers. -/
structure Tally extends Shared where
  (objs headers : ℕ := 0)

variable {Q : Type} {R : Q → Type} {M : Model Q R} {Leak : Type} (l : Limits) (slack : ℕ) (ok : accept.Config → Prop)
  (code : U8) (k : Kind)

abbrev Up (M : Model Q R) (Leak : Type) := M.Adv Timed (Timed.Ans Leak)

/-- An event with the effect of the hidden one: the next action tells whether it failed. -/
def orNext (next : Action) (e : Ev) : Ev :=
  match next with
  | .Fail x => .failed (errV x)
  | .Get .. => .failed .malformed
  | _ => e

def loads : Action → Bool | .Load .. => true | _ => false

open Classical in
/-- As `perform`, from the next action of the real client. The last part is the number of sessions. -/
noncomputable def guess (j : ℕ) (a : Whole) (b : Busy) (ev : Event) (fault : Option Bool) (n : ℕ)
    (next : Action) : Action → Ev × Whole × Busy × ℕ
  | .Random c => (if fault.isSome then plain failed else .nonces (.replicate (c.val / 32) ()), a, b, n)
  | .Validate .. | .Seal _ => (orNext next (.bytes []), a, b, n)
  | .Load .. => (orNext next (.flag true), a, b, n)
  | .Check .. => (.flag (loads next), a, b, n)
  | .Blind .. => if fault.isSome then (plain failed, a, b, n) else
      (orNext next (.bytes []), a, { b with opened := b.opened ++ [n] }, n + 1)
  | .Finalize _ => (orNext next (.outputs (.replicate k.outputs ())), a, { b with opened := b.opened.tail }, n)
  | act =>
    if act = .Read 2#u8 then (if fault.isSome then .failed .store else .wallet (a.stock j) (some (a.stock j)), a, b, n) else
    match b.swap with
    | some (old, new) => (if fault.isSome then .failed .store else .flag (old = a.stock j),
        if old = a.stock j ∧ fault ≠ some false then { a with stock := Function.update a.stock j new } else a, b, n)
    | none =>
      let x := outer (fun j => if j = 0#u8 then a.dir else if j = 1#u8 then a.key else a.count) ev fault act
      (plain x.1, { a with dir := x.2 0#u8, key := x.2 1#u8, count := x.2 3#u8 }, b, n)

/-- As `seated`; `next` is the action of the real client. -/
def seat (a : Whole) (lane : Bool) (i : ℕ) (b : Busy) (now : U64) (y : Client.Next L Unit Unit Stock) (next : Action) :
    Whole :=
  let s : Seat := ⟨y.1, if ended next then none else
    some { b with pos := hollow y.2.1, todo := next, swap := writes y.2.2, asked := now.val }⟩
  { a with seats := put a.seats lane i s }

def Side.gone (s : Side) (lane : Bool) (i : ℕ) : Side :=
  { s with
    whole := { s.whole with seats := put s.whole.seats lane i {} }
    obj := put s.obj lane i none }

/-- A header is shown at once. -/
noncomputable def show' (h : Tally) (now : U64) : Action → Up M Leak (List Action × Tally)
  | .Header _ => (fun x => ([.Header ((x.bind toVec).getD (.new _))], { h with headers := h.headers + 1 })) <$>
      call (RG := Timed.Ans Leak) (.reveal h.headers, now)
  | a => pure ([a], h)

/-- The event for records 0 and 1; the host and the clients keep the others. -/
noncomputable def handed (a : Whole) (ev : Event) (fault : Option Bool) (act : Action) : Event :=
  (outer (fun j => if j = 0#u8 then a.dir else a.key) ev fault act).1

open Classical in
noncomputable def relay1 : In → Side → Tally → Up M Leak (List Action × Side × Tally)
  | .setup c ahead, s, h => pure <|
    if s.whole.cfg = none ∧ Allowed l ok h.users c ∧ (admitted code k c).isSome then
      (ack, { s with whole := { s.whole with cfg := some (c, ahead), no := h.users }, no := h.users }, { h with users := h.users + 1 })
    else ([], s, h)
  | .close lane i, s, h => pure (ack, s.gone lane i, h)
  | .begin lane i op field origin now, s, h =>
    match s.whole.cfg with
    | some c => if Reads slack h.time c.2 now ∧ Starts l now then do
        let (n, h) ← (s.obj lane i).elim ((fun _ => (h.objs, { h with objs := h.objs + 1 })) <$>
          call (RG := Timed.Ans Leak) (.new c.1 (3 * s.no + i % 3), now)) fun n => pure (n, h)
        match ← call (RG := Timed.Ans Leak) (.start n op field origin now, now) with
        | none => pure ([], s.gone lane i, h)
        | some next => (fun o => (o.1, { s with
            obj := put s.obj lane i n
            whole := seat s.whole lane i ⟨.idle, .List, none, now, 0, false, []⟩ now
              (Client.start (cfgV (completed c.1)) (s.whole.seats lane i).mem op.val (bytesV field.val)
                (bytesV origin.val) now.val) next }, o.2)) <$> show' h now next
      else pure ([], s, h)
    | none => pure ([], s, h)
  | .step lane i ev fault now, s, h =>
    let t := s.whole.seats lane i
    match s.whole.cfg, t.busy, s.obj lane i with
    | some c, some b, some n =>
      if ¬ Reads slack h.time c.2 now ∨ Late slack b.asked b.drawn b.todo now then pure ([], s, h) else do
      let r ← call (RG := Timed.Ans Leak) (.step n (handed s.whole ev fault b.todo) fault, now)
      let (e, a, b', m) := guess k (i % 3) s.whole b ev fault h.starts (r.2.getD .List) b.todo
      let h := { h with starts := m }
      match r.2 with
      | none => pure ([], Side.gone { s with whole := a } lane i, h)
      | some next =>
        let y := Client.step (cfgV (completed c.1)) t.mem b.pos e
        let z := seat a lane i { b' with drawn := b.drawn || asks b.todo } now y next
        (fun o => (o.1, { s with whole := z }, o.2)) <$> show' h now next
    | _, _, _ => pure ([], s, h)

abbrev Sides := (ℕ → Side) × Tally

noncomputable def top : ∀ q : Obs leakage, Sides → Up M Leak (q.Ans × Sides)
  | .leak n _, s => pure ((s.1 n).whole, s)
  | .ask t, s => pure ((), s.1, { s.2 with time := max s.2.time t })
  | .tell _ u, _ => u.elim
  | .step n _ i, (s, h) => (fun o => (some o.1, Function.update s n o.2.1, o.2.2)) <$>
      relay1 l slack ok code k i (s n) h

noncomputable def topped {α} (A : M.Adv (Obs leakage) (Obs.Ans _) α) : Up M Leak α :=
  Prod.fst <$> wrap (top l slack ok code k) A (fun _ => {}, {})

end Sylvanite.Tok.Ind
