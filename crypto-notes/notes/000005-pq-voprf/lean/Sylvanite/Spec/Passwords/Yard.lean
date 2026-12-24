import Sylvanite.Spec.Passwords.Account
import Sylvanite.Spec.Passwords.Crowd
/-!
The raid of HardenRaid against the whole web server: the machine of Account runs every call. The adversary uses the front
door, with passwords of its own or the hidden one, reads and writes records by name, chooses the settings, the local
secret and the results of the host, and sees every action, data keys included, but `Retired`, which `Door` counts and shows as `Denied`. Guesses are counted as in HardenRaid,
without offline search. The hidden password is used under one tenant. YardOffline.lean adds offline search,
YardSealed.lean data keys and YardLive.lean verdicts.
-/
open ENNReal
namespace Sylvanite.Pw.Yard
open Final Final.Model Harden Web Account
variable [Raid.Channel]

/-- Where the answer to a message comes from: the service, the adversary, or nowhere. -/
inductive Src | service (n : Net) | given (resp : Bytes) | fails (e : Why)

/-- A password is `none` for the hidden one. -/
inductive Op
  | key
  | load (pk kref : Bytes)
  | corrupt (i : ℕ)
  /-- Only laws on strings below 2^20 bytes count. -/
  | draw (D : PMF Bytes)
  | send (tenant msg : Bytes) (n : Net)
  | enrol (c : Cfg) (d : Desk) (account : Bytes) (pw : Option Bytes)
  | check (c : Cfg) (d : Desk) (account : Bytes) (pw : Option Bytes)
  | change (c : Cfg) (d : Desk) (account : Bytes) (pw new : Option Bytes)
  /-- The store reports a changed record if `clash`; otherwise it writes, whatever it holds. -/
  | answer (d : Desk) (j : ℕ) (src : Src) (clash : Bool)
  /-- Sets the password that passed check number `i` left. -/
  | renew (c : Cfg) (d : Desk) (i : ℕ)
  | steal (account : Bytes)
  | plant (account : Bytes) (record : Option Bytes)
  /-- Puts back, unread, record number `i` of those that were stored with the hidden password. -/
  | restore (i : ℕ)

/-- A message, or the data key after a check that passed or at the end. -/
inductive Seen | send (msg : Bytes) | passed (key : Bytes) | done (key : Bytes)
  deriving DecidableEq

/-- The next step, the numbers written to the ledger, and whether a record was written. `none` if nothing ran. -/
abbrev Out := Option (Except Why Seen × List ℕ × Bool)

/-- An answer also shows the service's reply. -/
abbrev Op.Ans : Op → Type
  | .key => Option (Bytes × Bytes)
  | .load .. => Bool
  | .corrupt _ | .steal _ => Option Bytes
  | .draw _ | .plant .. | .restore _ => Unit
  | .send .. => Except Err Bytes
  | .answer .. => Option (Except Why Bytes) × Out
  | _ => Out

/-- What a call has to do with the hidden password: it sets it; it tries it, or a guess, on a record that holds it; it
tries it on another record, or on a retired one; or on the decoy; or nothing. -/
inductive Mark | sets | right | guess | named | decoy | other
  deriving DecidableEq

/-- A waiting call's message and mark, and whether the password that it may leave to set is the hidden one, as it is taken to be
when a guess has opened its record and moves it. -/
structure Slip where
  msg : Bytes
  mark : Mark
  next : Bool

/-- `book` has the service, the keys, the password and the counts. `held a` is set while the record of `a` is one that
the web server made with the hidden password, and says whether a reply that `bends` went into it; `past` lists these
records. `first` is the book when a call with the password first succeeded on a record that was neither such a one nor
stolen for that account. -/
structure State (K St SK : Type) where
  book : Raid.Site K St SK := {}
  records : Bytes → Option Bytes := fun _ => none
  jobs : List (Option (Account.Job St × Slip)) := []
  renewals : List (Option (Renewal × Bool)) := []
  held : Bytes → Option Bool := fun _ => none
  past : List (Bytes × Option Bytes × Bool) := []
  first : Option (Raid.Site K St SK) := none

/-- The ledger gives a unit, so that the answer is read. -/
def gives (d : Desk) : Bool := match d.ledger with
  | some old :: some _ :: _ => (charge (d.rate, d.rate) (old, old) 1 d.now).isOk
  | _ => false

def waiting {St} : Account.Job St → Waiting St | .check p .. | .set p .. => p
def record {St} : Account.Job St → Option Bytes | .check _ r .. | .set _ _ r => r
def seen {St} : Account.Next St → Seen | .send m _ => .send m | .passed n => .passed n.secret | .done k => .done k

namespace State
variable {K St SK : Type} (shape : Bytes → Option Shape) (rates : Rate × Rate) (tenant : Bytes) (s : State K St SK)

/-- A step of the machine. A message gets the mark `mark job`, and enters the book unless that is `other`. -/
def run (d : Desk) (p : Web.Act K St SK (Account.Next St)) (mark : Account.Job St → Mark) (next : Bool) :
    Hon K St SK (Out × State K St SK) :=
  (fun o => (some (o.1.map seen, o.2.written, o.2.stored), let s := { s with records := o.2.records }
    match o.1 with
    | .ok (.send m job) =>
      let x := ((waiting job).record.kref, (waiting job).tag)
      let reqs := ((readMsg.all m).toOption.map (·.2.2)).getD []
      { s with
        jobs := s.jobs ++ [some (job, ⟨m, mark job, next⟩)]
        book.mine := (if mark job = .other then [] else reqs.map (x.1, x.2, ·)) ++ s.book.mine
        book.exposed := (if mark job = .named then [x] else []) ++ s.book.exposed }
    | .ok (.passed n) => { s with renewals := s.renewals ++ [some (n, next)] }
    | _ => s)) <$> p.run { d with records := s.records, written := [], stored := false }

/-- The same, with the settings `c`. -/
def start (c : Cfg) (d : Desk) (p : Web K → Web.Act K St SK (Account.Next St)) (mark : Account.Job St → Mark) (next : Bool) :
    Hon K St SK (Out × State K St SK) := do
  let .ok w ← ({ c with tenant }.web s.book.keys).run | pure (none, s)
  s.run d (p w) mark next

def word (pw : Option Bytes) : Option Bytes := pw.or (s.book.pw.map Prod.snd)

def tries (a : Bytes) (pw : Option Bytes) (job : Account.Job St) : Mark :=
  if (s.held a).isSome ∧ (record job).isSome then (if pw = none then .right else .guess)
  else if pw ≠ none then .other else if s.records a = none then .decoy else .named

/-- The answer `r` to message `j`. -/
def reply (d : Desk) (j : ℕ) (job : Account.Job St) (x : Slip) (r : Except Why Bytes) (rogue clash : Bool) :
    Hon K St SK (Out × State K St SK) := do
  let a := (waiting job).account
  let found := if clash then (record job).elim (some []) fun _ => none else record job
  let t := { s with records := Function.update s.records a found, jobs := s.jobs.set j none }
  let (o, t) ← t.run d (Account.resume r job) (fun _ => .other) x.next
  let ran := r.toOption.any (·.length < 2 ^ 23) && gives d
  let stored := o.any (·.2.2)
  let book := { t.book with
    tried := t.book.tried + if ran ∧ x.mark = .guess ∧ o.map (·.1) ≠ some (.error (some .badServer)) then 1 else 0
    lost := t.book.lost || (ran && rogue && x.mark = .named) }
  let forged := x.mark = .named && o.any (·.1.isOk) && (record job).all fun y => (tenant, a, y) ∉ book.stolen
  pure (o, { t with
    book
    records := if stored then t.records else s.records
    held := if stored then Function.update s.held a (if x.mark = .sets then some rogue else none) else s.held
    past := s.past ++ if stored ∧ x.mark = .sets then [(a, t.records a, rogue)] else []
    first := s.first.or (if forged then some book else none) })

noncomputable def raid (q : Raid.Op) : Hon K St SK (q.Ans × State K St SK) :=
  Prod.map id ({ s with book := · }) <$> Raid.Site.step shape rates false q s.book

open Classical in
noncomputable def step : ∀ q : Op, State K St SK → Hon K St SK (q.Ans × State K St SK)
  | .key, s => s.raid shape rates .key
  | .load pk kref, s => s.raid shape rates (.load pk kref)
  | .corrupt i, s => s.raid shape rates (.corrupt i)
  | .draw D, s => if ∀ x ∈ D.support, x.length < 2 ^ 20 then s.raid shape rates (.draw D) else pure ((), s)
  | .send t m n, s => s.raid shape rates (.send t m n)
  | .enrol c d a pw, s => (s.word pw).elim (pure (none, s)) fun x =>
    s.start tenant c d (Account.begin shape · (.enrol a x)) (fun _ => if pw = none then .sets else .other) false
  | .check c d a pw, s => (s.word pw).elim (pure (none, s)) fun x =>
    s.start tenant c d (Account.begin shape · (.check a x)) (s.tries a pw) (pw = none ∨ (s.held a).isSome)
  | .change c d a pw new, s => ((s.word pw).bind fun x => (x, ·) <$> s.word new).elim (pure (none, s)) fun x =>
    s.start tenant c d (Account.begin shape · (.change a x.1 x.2)) (s.tries a pw) (new = none)
  | .renew c d i, s => s.renewals[i]?.join.elim (pure (none, s)) fun n =>
    start tenant { s with renewals := s.renewals.set i none } c d (Account.renew shape · n.1)
      (fun _ => if n.2 then .sets else .other) false
  | .answer d j src clash, s => s.jobs[j]?.join.elim (pure ((none, none), s)) fun (job, x) =>
    let kref := (waiting job).record.kref
    match src with
    | .service n => do
      let (r, s) ← s.raid shape rates (.send tenant x.msg n)
      Prod.map (some (r.mapError some), ·) id <$> s.reply tenant d j job x (r.mapError some) false clash
    | .given resp => if s.book.holds kref ∨ (shape kref).any Raid.Channel.lets then
        Prod.map (none, ·) id <$> s.reply tenant d j job x (.ok resp) (s.book.bends shape kref) clash
      else pure ((none, none), s)
    | .fails e => Prod.map (none, ·) id <$> s.reply tenant d j job x (.error e) false clash
  | .steal a, s => pure (s.records a, match s.held a, s.records a with
    | some rogue, some y =>
      let place := (Record.read.all y).toOption.bind fun r => (r.kref, ·) <$> (tag "harden" tenant r.handle).toOption
      { s with
        book.stolen := (tenant, a, y) :: s.book.stolen
        book.exposed := place.toList ++ s.book.exposed
        book.lost := s.book.lost || rogue }
    | _, _ => s)
  | .plant a y, s => pure ((), { s with
      records := Function.update s.records a y, held := Function.update s.held a none })
  | .restore i, s => pure ((), s.past[i]?.elim s fun x => { s with
      records := Function.update s.records x.1 x.2.1, held := Function.update s.held x.1 (some x.2.2) })
end State

variable (shape : Bytes → Option Shape) (rates : Rate × Rate) (tenant : Bytes)

noncomputable def yard {α} (win : ∀ {K St SK}, α → State K St SK → Prop) : Game Op Op.Ans α where
  σ := State
  init := pure {}
  step := State.step shape rates tenant
  tick _ s := s
  judge a s := by classical exact decide (win a s)

variable (g : ℕ) (p : ℝ≥0∞)
/-- The adversary names the password, and has forged no record. -/
noncomputable def guessing := yard shape rates tenant fun (x : Bytes) s =>
  s.book.pw.map Prod.snd = some x ∧ s.book.Fair false g (g + 1) p ∧ s.first = none
/-- It forges a record within `g` guesses. -/
noncomputable def forging := yard shape rates tenant fun (_ : Unit) s => ∃ b ∈ s.first, b.Fair false g g p

def Op.runs : Op → ℕ | .enrol .. | .check .. | .change .. | .renew .. | .answer .. => 1 | _ => 0
def Op.weights : Weights Op :=
  { Raid.Op.weights with
    key := fun | .key => 1 | _ => 0, theft := fun | .corrupt _ => 1 | _ => 0
    own := Op.runs, call := fun _ => 1 }
/-- Hash queries of the adversary that plays the calls without the hidden password. -/
def Op.fee : Op → ℕ
  | .key | .load .. => 2 ^ 31
  | .enrol _ _ _ pw | .check _ _ _ pw | .change _ _ _ pw _ => pw.elim 0 fun _ => 2 ^ 39 + 2
  | .renew .. => 2 ^ 39 + 2
  | .answer .. => 2 ^ 7
  | _ => 0

variable {Leak : Type} {M : Model Bytes H} (Γ : Played M Leak) (o : Oprf M Leak) (work : Budget → ℕ)
  (μ : (g T : ℕ) → ℝ≥0∞) (δ : (calls T : ℕ) → ℝ≥0∞) (β : Budget → ℝ≥0∞)

/-- The bounds of `Raid.Secure` at the adversary `thief tenant A`, with `β` for a record that opens to another data key. -/
structure Raided (thief : ∀ {α}, Bytes → Adv M Leak Op Op.Ans α → Adv M Leak Raid.Op Raid.Op.Ans α) : Prop where
  covers : ∀ α tenant (A : Adv M Leak Op Op.Ans α) b m T, Op.weights.Bounds A b → Calls A (Sum.elim Op.fee fun _ => 0) m →
    o.fits (Op.weights.count (b.playing m)) (Op.weights.extra (b.playing m)) T →
    o.Covers Raid.Op.weights (b.playing m) T (thief tenant A)
  guessing : ∀ rates tenant g p A b m T, Calls A (Sum.elim Op.fee fun _ => 0) m → Op.weights.Bounds A b →
    let b := b.playing m
    o.fits (Op.weights.count b) (Op.weights.extra b) T →
    Γ (guessing shape rates tenant g p) A true ≤ p + μ (g + 1) (work b) +
      o.at' Raid.Op.weights b T (Raid.guessing shape rates false g p) (thief tenant A) + δ b.calls (work b) + β b
  forging : ∀ rates tenant g p A b m T, Calls A (Sum.elim Op.fee fun _ => 0) m → Op.weights.Bounds A b →
    let b := b.playing m
    o.fits (Op.weights.count b) (Op.weights.extra b) T →
    Γ (forging shape rates tenant g p) A true ≤ p + μ g (work b) +
      o.at' Raid.Op.weights b T (Raid.forging shape rates false g p) (thief tenant A) + δ b.calls (work b) + β b

end Sylvanite.Pw.Yard
