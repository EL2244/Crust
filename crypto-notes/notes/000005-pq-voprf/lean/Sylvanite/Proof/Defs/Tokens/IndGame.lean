import Sylvanite.Spec.Tokens.Ind
/-!
The finer game through which the proof of `desk` passes: the token client of engine.rs, with or without a MAC key, as a machine of
Spec/Ind/Machine.lean. A client is a store with its settings and any number of objects, named by a lane and a number. The
adversary starts operations with any arguments, answers every action that is not on the store or the OPRF with any event,
makes store and generator fail, closes objects and moves the time. It sees every action, but for the contents of the wallet
and the inputs of Blind. The leakage is the whole state without secrets.
-/
open Aeneas Aeneas.Std ENNReal sylvanite_tokens
namespace Sylvanite.Tok.Ind
open Final hiding Bytes
open Final.Model machine Impl Impl.Tok Impl.Tok.Cl Engine Gate Sylvanite.Ind

inductive In
  /-- The settings, and how far the client's clock is ahead of the time. -/
  | setup (cfg : accept.Config) (ahead : ℕ)
  /-- Makes the object if there is none. -/
  | begin (lane : Bool) (i : ℕ) (op : U8) (field origin : Str) (now : U64)
  | step (lane : Bool) (i : ℕ) (ev : Event) (fault : Option Bool) (now : U64)
  | close (lane : Bool) (i : ℕ)

/-- The actions; none for a refused input or a panic. `Ask` moves the time forward. -/
abbrev face : Face := ⟨In, List Action, Empty, ℕ, Unit⟩

def ack : List Action := [.Count 0#usize]
def shown : Action → Action | .Header h => .Header h | a => redact a

variable (l : Limits) (slack : ℕ) (ok : accept.Config → Prop)

/-- The rules of the game on time: readings of the clock lie within `slack` of it, operations start within the
limits, and the count is raised within `slack` of the request (A12). -/
def Reads (time ahead : ℕ) (now : U64) : Prop := time + ahead ≤ now.val ∧ now.val ≤ time + ahead + slack
def Starts (now : U64) : Prop := l.start ≤ now.val ∧ now.val < l.start + l.windows * (86400 - l.skew)
def Late (asked : ℕ) (drawn : Bool) (a : Action) (now : U64) : Prop := counts a ∧ drawn = false ∧ asked + slack < now.val
def Allowed (users : ℕ) (c : accept.Config) : Prop :=
  users < l.stores ∧ c.failures.val ≤ l.failures ∧ ok c

/-- The result of an action that the caller performs, with the records. -/
noncomputable def outer (r : U8 → Bytes) (ev : Event) (fault : Option Bool) : Action → Event × (U8 → Bytes)
  | .Read j => ((access (r j) fault none).1, r)
  | .Swap j old new => Prod.map id (Function.update r j) (access (r j) fault (bytesV old.val, bytesV new.val))
  | _ => (ev, r)

/-! ### The clients -/

/-- An object, its action under way, the clock when it asked for that, whether it has asked for nonces, and the
numbers of its open sessions, which only the leakage reads. -/
structure Tab (K St : Type) where
  now : engine.Client K St
  todo : Option Action := none
  asked : ℕ := 0
  drawn : Bool := false
  opened : List ℕ := []

/-- There are three wallets; object `i` has wallet `i % 3` as its record 2. -/
structure User (K St : Type) where
  cfg : Option (accept.Config × ℕ) := none
  no : ℕ := 0
  records : U8 → Bytes := fun _ => []
  shelves : ℕ → Bytes := fun _ => []
  tabs : Bool → ℕ → Option (Tab K St) := fun _ _ => none

structure Shared where
  (time users starts : ℕ := 0)

def put {α} (f : Bool → ℕ → α) (lane : Bool) (i : ℕ) (x : α) : Bool → ℕ → α :=
  Function.update f lane (Function.update (f lane) i x)

variable {T K St Sk E Q : Type} {R : Q → Type} {M : Model Q R} (I : sylvanite_core.scheme.Scheme T K St Sk E)
  (code : U8) (k : Kind)

/-- After a panic the object is gone. -/
def User.enter (u : User K St) (lane : Bool) (i : ℕ) (t : Tab K St) (now : U64) (r : Result (Action × engine.Client K St)) :
    List Action × User K St :=
  match val r with
  | none => ([], { u with tabs := put u.tabs lane i none })
  | some (a, c) => ([shown a], { u with tabs := put u.tabs lane i (some { t with
      now := c, todo := if ended a then none else some a, asked := now.val, opened := if ended a then [] else t.opened }) })

/-- The object's open sessions after the action, and the number of sessions that all clients have started. -/
def sessions (t : Tab K St) (n : ℕ) : Action → List ℕ × ℕ
  | .Blind .. => (t.opened ++ [n], n + 1)
  | .Finalize _ => (t.opened.tail, n)
  | _ => (t.opened, n)

variable [sylvanite_core.Hasher] [Secrets]

open Classical in
noncomputable def client : In → User K St → Shared → M.Adv Empty Empty.elim (List Action × User K St × Shared)
  | .setup c ahead, u, h => pure <|
    if u.cfg = none ∧ Allowed l ok h.users c ∧ (made I code k c (.repeat _ 0#u8)).isSome then
      (ack, { u with cfg := some (c, ahead), no := h.users }, { h with users := h.users + 1 }) else ([], u, h)
  | .close lane i, u, h => pure (ack, { u with tabs := put u.tabs lane i none }, h)
  | .begin lane i op field origin now, u, h => pure <|
    match u.cfg.bind fun c => if Reads slack h.time c.2 now ∧ Starts l now then
        (u.tabs lane i).map (·.now) <|> made I code k c.1 (secret c.1 u.no) else none with
    | some c => let r := u.enter lane i { now := c } now (engine.begin c op field origin now); (r.1, r.2, h)
    | none => ([], u, h)
  | .step lane i ev fault now, u, h =>
    match u.cfg, u.tabs lane i with
    | some c, some t => match t.todo with
      | some a => if ¬ Reads slack h.time c.2 now ∨ Late slack t.asked t.drawn a now then pure ([], u, h) else
        let s := if fault.isSome ∧ draws a then (t.opened, h.starts) else sessions t h.starts a
        let go (u : User K St) r := let r := u.enter lane i { t with drawn := t.drawn || asks a, opened := s.1 } now r
          (r.1, r.2, { h with starts := s.2 })
        match val (engine.coins I t.now a) with
        | some (some n) => if fault.isSome ∧ draws a then pure (go u (engine.inner I t.now a none now)) else
          (fun x => go u (engine.inner I t.now a (some x) now)) <$> Comp.coin (draw n)
        | some none => let x := outer (Function.update u.records 2#u8 (u.shelves (i % 3))) ev fault a
          pure (go { u with records := x.2, shelves := Function.update u.shelves (i % 3) (x.2 2#u8) } (engine.resume t.now x.1 now))
        | none => pure (go u (.fail .panic))
      | none => pure ([], u, h)
    | _, _ => pure ([], u, h)

noncomputable def clients (M : Model Q R) : Machine M Empty Empty.elim face where
  St := User K St
  Sh := Shared
  blank := {}
  init := {}
  step := client l slack ok I code k
  tell := Empty.elim
  ask t h := pure ((), { h with time := max h.time t })

/-! ### The leakage -/

abbrev Pos := Client.At L Unit Unit

/-- An operation under way: its position without nonces, authenticators, requests and short key, its action, the wallet
that it has read and the one that it is about to write, its times and its sessions. -/
structure Busy where
  pos : Pos
  todo : Action
  swap : Option (Stock × Stock)
  (began : U64) (asked : ℕ) (drawn : Bool)
  opened : List ℕ

structure Seat where
  mem : Client.Memory := {}
  busy : Option Busy := none

/-- The settings with the lead of the clock, the client's number, the wallets, three records and the objects. `dir` is record
0 (the period in which each cell was last tried), `key` record 1 (the stored public key), and `count` record 3 (the times of
failed and open sessions). -/
structure Whole where
  cfg : Option (accept.Config × ℕ) := none
  no : ℕ := 0
  stock : ℕ → Stock := fun _ => ⟨0, []⟩
  (dir key count : Bytes := [])
  seats : Bool → ℕ → Seat := fun _ _ => {}

def leakage : Leakage face where
  Mode := Unit
  L _ := Whole
  admits _ _ _ := True
  total _ := ⟨(), fun _ => trivial⟩
  named _ := False
  anon _ := False
  apart _ _ := False

/-- Calls of engine.rs. -/
def weight : Obs leakage → ℕ | .step _ _ (.begin ..) | .step _ _ (.step ..) => 1 | _ => 0

def hollow : Pos → Pos
  | .blind p e ns reqs => .blind p e ns (reqs.map fun _ => [])
  | .keySeal p e old _ => .keySeal p e old []
  | x => x

def swapOf : Action → Option (Stock × Stock)
  | .Swap r old new => if r = 2#u8 then some (blanks (bytesV old.val), blanks (bytesV new.val)) else none
  | _ => none

noncomputable def Tab.seat (t : Tab K St) : Seat :=
  ⟨memV t.now.memory, t.todo.map fun a => ⟨hollow ((atV t.now.at).map (fun _ => ()) fun _ => ()), redact a,
    swapOf a, t.now.began, t.asked, t.drawn, t.opened⟩⟩

noncomputable def User.whole (u : User K St) : Whole :=
  ⟨u.cfg, u.no, fun j => blanks (u.shelves j), u.records 0#u8, u.records 1#u8, u.records 3#u8,
    fun lane i => (u.tabs lane i).elim {} (·.seat)⟩

noncomputable def leak (_ : Unit) (_ : Shared) (u : User K St) : Whole := u.whole

def abstract : Abstract leakage where
  A := Whole
  blank := {}
  tell := Empty.elim
  get _ a := a
  Upd _ := Whole
  Rest _ := Unit
  put _ w _ := w
  rest _ _ := ()
  ext := by intros; assumption
  get_put := by intros; rfl
  rest_put := by intros; rfl
  apart_get _ _ _ _ h := h.elim
  apart_put _ _ _ _ _ h := h.elim

/-! ### The simulator: the model of the machine without secrets, over simulated requests -/

/-- The counters, the request of each session, the token keys validated (which only the proofs read), the last short key of each
object, and the keys that lists have selected, each with the time at which its tokens end. -/
structure Notes extends Shared where
  reqs : ℕ → Bytes := fun _ => []
  valid : List Bytes := []
  shorts : ℕ × Bool × ℕ → Bytes := fun _ => []
  chosen : List (ℕ × Bytes) := []

variable {Leak D : Type} (one : D) (short : Bytes → Comp Q R (Option Bytes))
  (mac : Bytes → Bytes → Comp Q R Bytes)

/-- The key that a list has selected, with the end of the tokens. -/
def selected {N A} : Client.At L N A → List (ℕ × Bytes)
  | .dueSwap p => p.key.toList.map fun e => (p.till, e.key)
  | _ => []

def entry : Pos → Option Bytes
  | .blind _ e .. => some e.key
  | _ => none

noncomputable def filled (c : Client.Config L) (σ : Notes) (b : Busy) (x : ℕ × Bool × ℕ) : Pos :=
  match b.pos with
  | .blind p e ns _ => .blind p e ns (b.opened.map fun j => Client.request c p e (σ.reqs j))
  | .keySeal p e old _ => .keySeal p e old (if c.sealed then σ.shorts x else [])
  | x => x

open Classical in
/-- The event for the action under way, with wallet `j`. The key of `mac` is named by as many bytes as the client's number. -/
noncomputable def perform (j : ℕ) (a : Whole) (b : Busy) (ev : Event) (fault : Option Bool) (σ : Notes) :
    Action → Sim M Leak D (Ev × Whole × Busy × Notes)
  | .Random n => pure (if fault.isSome then plain failed else .nonces (.replicate (n.val / 32) ()), a, b, σ)
  | .Seal t => (fun y => (plain (ofBytes (some y)), a, b, σ)) <$> alone (hon (mac (.replicate a.no 0) (bytesV t.val)))
  | .Check t u => (fun y => (.flag (y = bytesV u.val), a, b, σ)) <$> alone (hon (mac (.replicate a.no 0) (bytesV t.val)))
  | .Validate ref pk => do
    let r ← call (RG := Core.Ans Leak) (.load (.full (bytesV pk.val) (bytesV ref.val)))
    if r.2.isNone then pure (plain failed, a, b, σ) else
    (fun s => (plain (ofBytes s), a, b, { σ with valid := σ.valid ++ [bytesV ref.val] })) <$>
      alone (hon (short (bytesV pk.val)))
  | .Load ref sh => (fun r => (if r.2.isNone then plain failed else .flag true, a, b, σ)) <$>
      call (RG := Core.Ans Leak) (.load (.short (bytesV sh.val) (bytesV ref.val)))
  | .Blind _ tag => if fault.isSome then pure (plain failed, a, b, σ) else
    (fun r => (plain (ofBytes r.2), a, { b with opened := b.opened ++ [σ.starts] },
      { σ with starts := σ.starts + 1, reqs := Function.update σ.reqs σ.starts (r.2.getD []) })) <$>
    call (RG := Core.Ans Leak) (.start (entry b.pos) (bytesV tag.val) (.replicate k.outputs 98))
  | .Finalize resp => match b.opened with
    | [] => pure (plain failed, a, b, σ)
    | n :: rest => (fun r => (r.2.elim (plain failed) fun _ => .outputs (.replicate k.outputs ()), a,
        { b with opened := rest }, σ)) <$> call (RG := Core.Ans Leak) (.finish n (bytesV resp.val))
  | .List => let new := a.cfg.toList.flatMap fun c => selected (Client.step (cfgV (completed c.1)) {} b.pos (plain ev)).2.1
    pure (plain ev, a, b, { σ with chosen := σ.chosen ++ new })
  | act => pure <|
    if act = .Read 2#u8 then (if fault.isSome then .failed .store else .wallet (a.stock j) (some (a.stock j)), a, b, σ) else
    match b.swap with
    | some (old, new) => (if fault.isSome then .failed .store else .flag (old = a.stock j),
        if old = a.stock j ∧ fault ≠ some false then { a with stock := Function.update a.stock j new } else a, b, σ)
    | none => let x := outer (fun j => if j = 0#u8 then a.dir else if j = 1#u8 then a.key else a.count) ev fault act
      (plain x.1, { a with dir := x.2 0#u8, key := x.2 1#u8, count := x.2 3#u8 }, b, σ)

/-- A token is made under the first key that was selected for tokens with its end. -/
noncomputable def text (σ : Notes) (x : Blank) : Sim M Leak D Cl.V := mint one ((σ.chosen.lookup x.ends).getD []) x

/-- What shows of an action of the model, as a Rust value. -/
noncomputable def rust (x : Client.Action Unit Unit Stock) : Action :=
  (Function.partialInv actionV (Pub.seeB (x.map (fun _ => []) (fun _ => []) fun _ => []))).getD .List

def writes : Client.Action Unit Unit Stock → Option (Stock × Stock) | .swapW old new => some (old, new) | _ => none

noncomputable def seated (a : Whole) (lane : Bool) (i : ℕ) (b : Busy) (now : U64) (σ : Notes) (y : Client.Next L Unit Unit Stock) :
    Sim M Leak D (List Action × Whole × Notes) :=
  let y := if Stale b.began now ∧ timed b.drawn (rust y.2.2) then Client.stop y.1 .network else y
  let s : Seat := ⟨y.1, if ended (rust y.2.2) then none else
    some { b with pos := hollow y.2.1, todo := rust y.2.2, swap := writes y.2.2, asked := now.val }⟩
  (fun o => ([o], { a with seats := put a.seats lane i s }, σ)) <$>
    match y.2.2 with | .header x => .Header <$> text one σ x | x => pure (rust x)

def Notes.keep (σ : Notes) (x : ℕ × Bool × ℕ) (sealed : Bool) : Action → Ev → Notes
  | .Validate .., .bytes s => { σ with shorts := if sealed then Function.update σ.shorts x s else σ.shorts }
  | _, _ => σ

open Classical in
noncomputable def simulate : In → Whole → Notes → Sim M Leak D (List Action × Whole × Notes)
  | .setup c ahead, a, σ => pure <|
    if a.cfg = none ∧ Allowed l ok σ.users c ∧ (admitted code k c).isSome then
      (ack, { a with cfg := some (c, ahead), no := σ.users }, { σ with users := σ.users + 1 }) else ([], a, σ)
  | .close lane i, a, σ => pure (ack, { a with seats := put a.seats lane i {} }, σ)
  | .begin lane i op field origin now, a, σ =>
    match a.cfg with
    | some c => if Reads slack σ.time c.2 now ∧ Starts l now then
        seated one a lane i ⟨.idle, .List, none, now, 0, false, []⟩ now σ (Client.start (cfgV (completed c.1))
          (a.seats lane i).mem op.val (bytesV field.val) (bytesV origin.val) now.val)
      else pure ([], a, σ)
    | none => pure ([], a, σ)
  | .step lane i ev fault now, a, σ =>
    let s := a.seats lane i
    match a.cfg, s.busy with
    | some c, some b => if ¬ Reads slack σ.time c.2 now ∨ Late slack b.asked b.drawn b.todo now then pure ([], a, σ) else do
      let (e, a', b', σ') ← perform k short mac (i % 3) a b ev fault σ b.todo
      seated one a' lane i { b' with drawn := b.drawn || asks b.todo } now (σ'.keep (a.no, lane, i) c.1.sealed b.todo e)
        (Client.step (cfgV (completed c.1)) s.mem (filled (cfgV (completed c.1)) σ b (a.no, lane, i)) e)
    | _, _ => pure ([], a, σ)


noncomputable def simulator (M : Model Q R) (Leak : Type) : Simulator M (Core D) (Core.Ans Leak) abstract where
  σ := Notes
  init := {}
  step _ i a σ := (fun o => (⟨o.1, nofun⟩, o.2)) <$> simulate l slack ok code k one short mac i a σ
  ask t σ := pure ((), { σ with time := max σ.time t })

end Sylvanite.Tok.Ind
