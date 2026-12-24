import Sylvanite.Spec.Math.Tokens.System
import Sylvanite.Proof.Math.Tokens.Machine
/-!
Runs of the machine: one client object under any events, and many objects over a shared store.
-/
namespace Sylvanite.Tok.Client
variable {L : Lib} {N A W : Type}

/-- An operation may start at any time; the one under way is then abandoned. -/
inductive Move (N A W : Type)
  | begin (op : ℕ) (field origin : Bytes) (now : ℕ)
  | got (ev : Event N A W)

/-- A client object with what has happened to it. Lists are newest first. -/
structure Obj (L : Lib) (N A W : Type) where
  mem : Memory := {}
  pos : At L N A := .idle
  /-- The last action; it awaits its event unless it ends the operation. -/
  act : Action N A W := .count 0
  /-- The arguments of the operation. -/
  (op : ℕ := 3) (now : ℕ := 0) (field origin : Bytes := [])
  /-- The actions of this operation with their events. -/
  cur : List (Action N A W × Event N A W) := []
  /-- All actions but the last, with their events if they got one. -/
  hist : List (Action N A W × Option (Event N A W)) := []

def Obj.move (c : Config L) (o : Obj L N A W) : Move N A W → Obj L N A W
  | .begin op field origin now =>
    let x : Next L N A W := start c o.mem op field origin now
    ⟨x.1, x.2.1, x.2.2, op, now, field, origin, [], (o.act, none) :: o.hist⟩
  | .got ev =>
    let x := step c o.mem o.pos ev
    { o with mem := x.1, pos := x.2.1, act := x.2.2, cur := (o.act, ev) :: o.cur, hist := (o.act, some ev) :: o.hist }

/-- The objects that some list of moves leads to. -/
inductive Obj.Reach (c : Config L) : Obj L N A W → Prop
  | init : Reach c {}
  | move {o} (mv) : Reach c o → Reach c (o.move c mv)

/-- The list that this operation was given. -/
def Obj.Uses (c : Config L) (o : Obj L N A W) (d : L.Cons) : Prop :=
  ∃ text, (.list, .bytes text) ∈ o.cur ∧ L.list text c.window o.now = .ok d

/-- The conditions of SPEC 11.4 on a challenge from `origin` that the cell `y` answers. -/
structure Acceptable (c : Config L) (origin : Bytes) (o : Offer) (y : Cell) : Prop where
  origins : ∀ l ∈ c.origins, origin ∈ l
  kind : o.challenge.kind = c.kind.value
  issuer : o.challenge.issuer = c.issuer
  cell : y ∈ c.cells ∧ o.challenge.info = y.info
  info : L.allows y.info origin = true
  context : o.challenge.context = []
  ext : c.kind.tagged = true → o.ext = [] ∨ o.ext = y.ext
  named : L.bare origin ≠ []

/-- `y` answers the first acceptable challenge, and no cell before position `i` does. `Obj.For` adds that `y` is
cell `i`. -/
def First (c : Config L) (origin : Bytes) (l : List Offer) (i : ℕ) (y : Cell) : Prop :=
  ∃ pre x post, l = pre ++ x :: post ∧ Acceptable c origin x y ∧ (∀ z ∈ c.cells.take i, ¬ Acceptable c origin x z) ∧
    ∀ x' ∈ pre, ∀ z, ¬ Acceptable c origin x' z

def Obj.For (c : Config L) (o : Obj L N A W) (i : ℕ) (y : Cell) : Prop :=
  c.cells[i]? = some y ∧
    (o.op = 1 ∧ o.field.map (·.toNat) = [i] ∨ o.op = 0 ∧ First c o.origin (L.readOffers o.field) i y)

def Obj.Chose (c : Config L) (o : Obj L N A W) (dg ext : Bytes) : Prop :=
  ∃ i y, o.For c i y ∧ ext = y.ext ∧ dg = digest c y

/-- The record 0 has noted this period for cell `i`, which it had not. -/
def Obj.Noted (c : Config L) (o : Obj L N A W) (i : ℕ) : Prop :=
  ∃ y old t, o.For c i y ∧ L.readTimes old = some t ∧ t[i]? ≠ some (tick c o.now) ∧
    (.swap 0 old (L.writeTimes (marked t c.cells.length i (tick c o.now))), .flag true) ∈ o.cur

/-- The token key of the last Validate or Load, if it succeeded. -/
def slot : List (Action N A W × Option (Event N A W)) → Option Bytes
  | [] => none
  | (.validate k _, some (.bytes _)) :: _ | (.validate k _, some (.flag true)) :: _ => some k
  | (.load k _, some (.bytes _)) :: _ | (.load k _, some (.flag true)) :: _ => some k
  | (.validate .., _) :: _ | (.load .., _) :: _ => none
  | _ :: r => slot r

def Action.isBlind : Action N A W → Bool | .blind .. => true | _ => false
def Action.isFinalize : Action N A W → Bool | .finalize .. => true | _ => false
def Action.isRandom : Action N A W → Bool | .random _ => true | _ => false
def Action.isPost : Action N A W → Bool | .post .. => true | _ => false
def Action.onWallet : Action N A W → Bool | .readW | .swapW .. => true | _ => false
/-- A Blind or Finalize that did not give what was asked. -/
def Failure (c : Config L) : Action N A W × Event N A W → Prop
  | (.blind .., ev) => ∀ b, ev.toBytes c.kind.maxRequest ≠ .ok b
  | (.finalize _, ev) => ∀ l, ev = .outputs l → l.length ≠ c.kind.outputs
  | _ => False

/-! ### A shared store -/

/-- The records of one issuer. Periods, key and wallet have a number. -/
structure Store (W : Type) where
  file : ℕ → ℕ → Bytes
  failures : Bytes
  wallet : ℕ → W

def Store.get (s : Store W) (k r : ℕ) : Bytes := if r = 3 then s.failures else s.file k r
def Store.put (s : Store W) (k r : ℕ) (b : Bytes) : Store W :=
  if r = 3 then { s with failures := b } else
  { s with file := fun k' r' => if k' = k ∧ r' = r then b else s.file k' r' }
def Store.putW (s : Store W) (k : ℕ) (w : W) : Store W := { s with wallet := Function.update s.wallet k w }

/-- What an honest store answers, and how it changes. A call may fail; a failed swap may have taken place.
`dec` decodes a wallet. Actions on neither the wallet nor record 3 may get any event. -/
inductive Answers (dec : W → Option (Wallet N A)) (k : ℕ) :
    Store W → Action N A W → Event N A W → Store W → Prop
  | fail (s a e) : Answers dec k s a (.failed e) s
  | read (s r) : Answers dec k s (.read r) (.bytes (s.get k r)) s
  | readW (s) : Answers dec k s .readW (.wallet (s.wallet k) (dec (s.wallet k))) s
  | swap (s r new ev) : ev = .flag true ∨ (∃ e, ev = .failed e) →
      Answers dec k s (.swap r (s.get k r) new) ev (s.put k r new)
  | miss (s r old new) : old ≠ s.get k r → Answers dec k s (.swap r old new) (.flag false) s
  | swapW (s new w ev) : ev = .flag true ∨ (∃ e, ev = .failed e) → (∀ x ∈ dec w, x = new) →
      Answers dec k s (.swapW (s.wallet k) new) ev (s.putW k w)
  | missW (s old new) : old ≠ s.wallet k → Answers dec k s (.swapW old new) (.flag false) s
  | other (s a ev) : a ≠ .read 3 → (∀ o n, a ≠ .swap 3 o n) → a ≠ .readW → (∀ o n, a ≠ .swapW o n) →
      Answers dec k s a ev s

/-- Objects numbered by `ℕ` over one store, and the log of their moves with the actions that followed, newest
first. -/
structure World (L : Lib) (N A W : Type) where
  store : Store W
  obj : ℕ → Obj L N A W := fun _ => {}
  log : List (ℕ × Move N A W × Obj L N A W) := []

def World.play (c : ℕ → Config L) (w : World L N A W) (i : ℕ) (mv : Move N A W) (s : Store W) : World L N A W :=
  ⟨s, Function.update w.obj i ((w.obj i).move (c i) mv), (i, mv, (w.obj i).move (c i) mv) :: w.log⟩

/-- Any interleaving, from a store with no tokens. Each move may use any wallet. -/
inductive World.Reach (c : ℕ → Config L) (dec : W → Option (Wallet N A)) : World L N A W → Prop
  | init (s) : (∀ k, ∀ x ∈ dec (s.wallet k), x.held = []) → Reach c dec ⟨s, fun _ => {}, []⟩
  | begin {w} (i op field origin now) : Reach c dec w →
      Reach c dec (w.play c i (.begin op field origin now) w.store)
  | got {w k} (i ev s) : Reach c dec w → Answers dec k w.store (w.obj i).act ev s →
      Reach c dec (w.play c i (.got ev) s)

/-- The tokens shown. -/
def World.shown (w : World L N A W) : List (Cred N A) :=
  w.log.filterMap fun r => match r.2.2.act with | .header x => some x | _ => none

/-- The tokens made: those of each session whose last Finalize succeeded. -/
def World.made (w : World L N A W) : List (Cred N A) :=
  w.log.flatMap fun r => match r.2.1, r.2.2.pos with
    | .got (.outputs _), .addRead _ got => got
    | _, _ => []

/-- The times of the operations, each time that their write which raises the failure count returns; newest first. -/
def World.begun (w : World L N A W) : List ℕ :=
  w.log.filterMap fun r => match r.2.1, r.2.2.cur with
    | .got _, (.swap 3 .., _) :: l => if l.any (·.1.isRandom) then none else some r.2.2.now
    | _, _ => none

open Classical in
/-- The start times of the sessions in which Blind or Finalize failed. -/
noncomputable def World.failed (c : ℕ → Config L) (w : World L N A W) : List ℕ :=
  w.log.filterMap fun r => match r.2.1, r.2.2.cur with
    | .got _, x :: _ => if Failure (c r.1) x ∧ (x.1.isBlind ∨ x.1.isFinalize) then some r.2.2.now else none
    | _, _ => none

/-- The key at the start of the period, which lasts to the end of the next. -/
def Picked (c : Config L) (now : ℕ) (d : L.Cons) (e : Entry) : Prop :=
  L.current d c.kind.value (begun c now) = some e ∧ till c now ≤ e.na

/-! ### Statements -/

variable (L N A W)

/-- At most one Post per operation; no Post or Blind follows a Post or a Finalize; no more Finalize calls than Blind
calls; a failed Blind or Finalize ends the operation with an error and no further action. -/
def OneTry : Prop := ∀ (c : Config L), 1 ≤ c.batch → (∀ b k n l, L.split b k n = .ok l → l.length = n) →
  ∀ (o : Obj L N A W), o.Reach c →
    (o.act.isPost → ∀ x ∈ o.cur, ¬ x.1.isPost ∧ ¬ x.1.isFinalize) ∧
    (o.act.isBlind → ∀ x ∈ o.cur, ¬ x.1.isPost ∧ ¬ x.1.isFinalize) ∧
    (o.act.isFinalize → (o.cur.filter fun x => x.1.isFinalize).length < (o.cur.filter fun x => x.1.isBlind).length) ∧
    ((∃ x ∈ o.cur, Failure c x) → ∃ e, o.act = .fail e)

/-- Requests go to the configured URL or under the issuer's origin; keys come from the configured base. -/
def UrlOk : Prop := ∀ (c : Config L) (o : Obj L N A W), o.Reach c →
  (∀ u f b l, o.act = .post u f b l → if c.requestUrl ≠ [] then u = c.requestUrl else c.base ++ [47] <+: u) ∧
  ∀ u l, o.act = .get u l → ∃ d e, o.Uses c d ∧ Picked c o.now d e ∧ u = keyUrl c e

/-- Seal is asked only for a key that was validated in this operation. Load follows a check of the key's text. -/
def SealOk : Prop := ∀ (c : Config L) (o : Obj L N A W), o.Reach c →
  (∀ t, o.act = .seal t → ∃ e pk s, t = keyText L e ∧ (.validate e.key pk, .bytes s) ∈ o.cur ∧
    ∃ d, Picked c o.now d e) ∧
  ∀ k s, o.act = .load k s → c.sealed = true ∧ ∃ e tag d, k = e.key ∧ Picked c o.now d e ∧
    (.check (keyText L e) tag, .flag true) ∈ o.cur

/-- Only a refill touches anything but the wallet, and it leaves the wallet alone until the Post. -/
def Silent : Prop := ∀ (c : Config L) (o : Obj L N A W), o.Reach c →
  (o.op ≠ 1 → o.act.onWallet ∨ o.act.ends) ∧ (o.op = 1 → o.act.onWallet → ∃ x ∈ o.cur, x.1.isPost)

/-- An object reads the wallet for one challenge only. -/
def OncePerVisit : Prop := ∀ (c : Config L) (o : Obj L N A W),
  (∀ mv, o.mem.shown → (o.move c mv).mem.shown) ∧ ∀ field origin now,
    let o' := o.move c (.begin 0 field origin now)
    if o.mem.shown then ∃ e, o'.act = .fail e else o'.act = .readW → o'.mem.shown

/-- Keys are fetched and requests made only after the period was noted. -/
def OncePerPeriod : Prop := ∀ (c : Config L) (o : Obj L N A W), o.Reach c →
  o.act.isBlind ∨ o.act.isPost ∨ (∃ u l, o.act = .get u l) → o.op = 1 ∧ ∃ i, o.Noted c i

end Sylvanite.Tok.Client
