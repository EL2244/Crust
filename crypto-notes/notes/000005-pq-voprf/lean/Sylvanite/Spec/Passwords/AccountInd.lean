import Sylvanite.Spec.Passwords.Account
import Sylvanite.Spec.Passwords.Ind
/-!
The accounts of one web server as clients of Spec/Ind. The adversary is the service, the network and the web server's callers. It
writes the ledger's entries and picks the faults of store, generator and Argon2id. It sees every message, what is
written to the ledger, whether a record is stored, and verdicts where it makes the call. It does not see records, reads
of the store, data keys, the decoy secret or how long a step takes. An account's life is cut into eras at each check that leaves a password to
set. A hidden account is reached by its alias only, so its name is not tried. While its renewal is not stored, a check
would show the old handle, and the class refuses it. A move keeps the handle in the new era, so only a class that shows the
old record admits it. After a quiet check the caller drops a move and does not retry. The caller shows a denial for a
retired key as any other.
-/
namespace Sylvanite.Pw.Account
open Final Harden Web Ind

/-- A password that the user told the account unseen, by number, or one in the clear. -/
abbrev Ref := ℕ ⊕ Bytes

/-- Who sees the verdict of a check: only the user, or the adversary; and whether a move follows a stale record. -/
inductive Door | quiet | seen | moves
  deriving DecidableEq

inductive Event
  /-- The account gets its name, which no other has. -/
  | named (name : Bytes)
  | enrol (pw : Ref)
  | check (pw : Ref) (door : Door)
  | change (pw new : Ref)
  /-- Sets the password that the last check left. -/
  | renew
  /-- The answer to message `j` of era `g`. -/
  | answer (g j : ℕ) (r : Except Why Bytes)
  | lose

inductive Seen | send (msg : Bytes) | passed | done

/-- The next step, the numbers written to the ledger, and whether a record was written. `none` if nothing ran. -/
abbrev Out := Option (Except Why Seen × List ℕ × Bool)

/-- The adversary numbers the steps, in rising order. -/
abbrev face : Face := ⟨Cfg × Desk × ℕ × Event, Out, Bytes, Bytes × Bytes, Bool⟩

/-- What the game notes about an account, each with the number of the step. An era, and the checks without a record,
take the number of their first step, and a record that of the step that stored it. -/
inductive Entry
  | named | era | unknown | offer (pw : Ref)
  /-- A check against record `v` left `pw` to set, under the same handle if `moves`. -/
  | pass (v : ℕ) (pw : Ref) (moves : Bool)
  | renewed | store (era : ℕ) | lose

structure Notes where
  named : Bool := false
  (era unknown : Option ℕ := none)
  /-- The password to set, and the record that it replaces; the same record for each era that began so. -/
  next : Option Ref := none
  moves : Bool := false
  base : ℕ := 0
  bases : List (ℕ × ℕ) := []
  /-- The record, and the era that stored it. -/
  record : Option (ℕ × ℕ) := none

def Notes.add (n : Notes) : ℕ × Entry → Notes
  | (_, .named) => { n with named := true }
  | (s, .era) => { n with era := some s }
  | (s, .unknown) => { n with unknown := some s }
  | (_, .offer _) => n
  | (_, .pass v r m) => { n with era := none, next := some r, moves := m, base := v }
  | (s, .renewed) => if n.next = none then n else { n with next := none, moves := false, bases := (n.era.getD s, n.base) :: n.bases }
  | (s, .store g) => { n with record := some (s, g) }
  | (_, .lose) => { n with record := none }

/-- The passwords told, and the entries, newest first. -/
structure Book where
  told : List Bytes := []
  log : List (ℕ × Entry) := []

def Book.read (b : Book) : Ref → Option Bytes := Sum.elim (b.told[·]?) some
def Book.notes (b : Book) : Notes := b.log.foldr (fun e n => n.add e) {}

/-- An account: its book, name, stored record and renewal, and for each era the calls that have sent a message (`none` once
answered), each with the password that it sets or may leave to set, its door and the number of the record that it checks. -/
structure Acct (St : Type) where
  book : Book := {}
  name : Bytes := []
  record : Option Bytes := none
  renewal : Option Renewal := none
  jobs : ℕ → List (Option (Job St × Ref × Door × ℕ)) := fun _ => []

/-- The web server's own state, the names taken, and the least number for the next step. -/
structure Shared (K : Type) where
  decoy : Option Bytes := none
  keys : List (Key K) := []
  names : List Bytes := []
  count : ℕ := 2

variable {K St SK : Type} (shape : Bytes → Option Shape)

/-- In a quiet check, the errors that may follow the verdict go to the user alone, wherever they arise. -/
def Next.seen (d : Door) : Except Why (Next St) → Except Why Seen
  | .ok (.send m _) => .ok (.send m)
  | .ok (.passed _) => .ok (if d = .quiet then .done else .passed)
  | .ok (.done _) => .ok .done
  | .error e => if d = .quiet ∧ e ∈ [some .denied, some .conflict, none] then .ok .done else .error e

def step (i : face.In) (a : Acct St) (s : Shared K) : Hon K St SK (Out × Acct St × Shared K) := do
  let (c, d, k, e) := i
  let decoy ← s.decoy.elim (Comp.ask (R := Call.Ans) (.rand 32)) pure
  if k < s.count then return (none, a, { s with decoy := some decoy })
  let (b, n) := (a.book, a.book.notes)
  let s := { s with decoy := some decoy, count := k + 1 }
  let note (a : Acct St) (l : List Entry) := { a with book.log := l.map (k, ·) ++ a.book.log }
  let run (a : Acct St) (g : ℕ) (r : Ref) (door : Door) (v : ℕ) (p : Web K → Act K St SK (Next St)) :
      Hon K St SK (Out × Acct St × Shared K) := do
    let .ok w ← ({ c with decoy }.web s.keys).run | pure (none, a, s)
    (fun o => (some (Next.seen door o.1, o.2.written, o.2.stored), match o.1 with
      | .ok (.send _ j) => { a with jobs := Function.update a.jobs g (a.jobs g ++ [some (j, r, door, v)]) }
      | .ok (.passed x) => if door = .moves then note { a with renewal := some x } [.pass v r x.handle.isSome] else a
      | _ => if o.2.stored then note { a with record := o.2.records a.name } [.store g] else a, s)) <$>
      (p w).run { d with records := fun x => if x = a.name then a.record else none, written := [], stored := false }
  let sets (a : Acct St) (l : List Entry) (r : Ref) :=
    run (note a (l ++ .offer r :: if n.era = none then [.era] else [])) (n.era.getD k) r .seen 0
  let tests (r : Ref) (door : Door) (q : Web.Ask) :=
    let a := if door = .moves then note a [.offer r] else a
    match n.record with
    | none => run (note a (if n.unknown = none then [.unknown] else [])) (n.unknown.getD k) r door 0 (begin shape · q)
    | some (v, g) => run a g r door v (begin shape · q)
  let idle : Hon K St SK (Out × Acct St × Shared K) := pure (none, a, s)
  if !n.named then
    match e with
    | .named x =>
      if x ∈ s.names ∨ 2 ^ 20 ≤ x.length then idle else
      pure (none, note { a with name := x } [.named], { s with names := x :: s.names })
    | _ => idle
  else match e with
    | .named _ => idle
    | .enrol r => (b.read r).elim idle fun pw => sets a [] r (begin shape · (.enrol a.name pw))
    | .check r door => (b.read r).elim idle fun pw => tests r door (.check a.name pw)
    | .change r r' => (b.read r).elim idle fun pw => (b.read r').elim idle fun new => tests r' .moves (.change a.name pw new)
    | .renew =>
      a.renewal.elim idle fun x => n.next.elim idle fun r => sets { a with renewal := none } [.renewed] r (renew shape · x)
    | .answer g j x =>
      (a.jobs g)[j]?.join.elim idle fun (job, r, door, v) =>
        run { a with jobs := Function.update a.jobs g ((a.jobs g).set j none) } g r door v fun _ => resume x job
    | .lose => pure (none, note { a with record := none } [.lose], s)

/-! ### The leakage -/

/-- The class shows the steps from number `since` on. The sets have the passwords that may be checked unseen, tried in
sight, and set. -/
structure Mode where
  since : ℕ
  (quiet tried set : Set Ref)

/-- Older numbers read 0; an older record that is to be replaced reads 0 if it is still there and 1 if not. -/
def Notes.blur (N : ℕ) (n : Notes) : Notes :=
  let old (x : ℕ) := if x < N then 0 else x
  let base (v : ℕ) := if v < N then (if n.record.map (·.1) = some v then 0 else 1) else v
  { n with
    era := n.era.map old, unknown := n.unknown.map old, base := if n.next = none then 0 else base n.base
    bases := (n.bases.filter (N ≤ ·.1)).map (Prod.map id base), record := n.record.map (Prod.map old old) }

/-- **The leakage.** -/
@[ext] structure Shown where
  recent : List (ℕ × Entry)
  notes : Notes
  /-- Whether a password was told, and whether it is short enough. -/
  size : Ref → Option Bool
  /-- Which tried passwords equal one that may be set, was offered in these steps, or is left to set. -/
  same : Ref → Ref → Prop

def Mode.offered (m : Mode) (recent : List (ℕ × Entry)) (next : Option Ref) (y : Ref) : Prop :=
  y ∈ m.set ∨ next = some y ∨ ∃ s, (s, .offer y) ∈ recent

open Classical in
noncomputable def Book.shows (b : Book) (m : Mode) : Shown where
  recent := b.log.takeWhile (m.since ≤ ·.1)
  notes := b.notes.blur m.since
  size r := if r ∈ m.quiet ∪ m.tried ∪ m.set then (b.read r).map (·.length < 2 ^ 20) else none
  same x y := x ∈ m.tried ∧ m.offered (b.log.takeWhile (m.since ≤ ·.1)) b.notes.next y ∧ b.read x = b.read y

/-- A class admits the steps that take their passwords from its sets and touch no older era or record. -/
def Mode.admits (m : Mode) (l : Shown) : Event → Prop :=
  let ok (x : Option ℕ) : Prop := m.since = 0 ∨ x ≠ some 0
  let new := ok (l.notes.record.elim l.notes.unknown fun x => some (min x.1 x.2))
  fun
  | .enrol r => r ∈ m.set ∧ ok l.notes.era
  | .check r d => r ∈ (if d = .quiet then m.quiet else m.tried) ∧ (d = .moves → r ∈ m.set) ∧ new
  | .change r r' => r ∈ m.tried ∧ r' ∈ m.set ∧ new
  | .renew => ok l.notes.era ∧ (l.notes.moves → m.since = 0 ∨ 2 ≤ l.notes.base)
  | .answer g .. => m.since ≤ g
  | .named _ => m.since = 0
  | .lose => True

abbrev leakage : Leakage face where
  Mode := Mode
  L _ := Shown
  admits m i l := m.since ≤ i.2.2.1 ∧ m.admits l i.2.2.2
  total i := ⟨⟨0, .univ, .univ, .univ⟩, fun _ => by rcases i with ⟨_, _, _, _ | _ | _ | _ | _ | _ | _⟩ <;> simp [Mode.admits]⟩
  named _ := False
  anon _ := True
  apart _ _ := False

noncomputable def clients : Clients leakage where
  St _ T _ := Acct T
  Sh K _ _ := Shared K
  blank := {}
  init := {}
  step := step shape
  tell u a := { a with book.told := a.book.told ++ [u] }
  ask x s := (fun k => (k.isSome, { s with keys := s.keys ++ k.toList.map (x.2, ·) })) <$>
    Comp.ask (R := Call.Ans) (.oprf (.validate x.1 x.2))
  leak m _ a := a.book.shows m

/-- Entries that a step of the class may add. -/
def Mode.fits (m : Mode) (ok : Ref → Prop) : ℕ × Entry → Prop
  | (s, .offer y) => m.since ≤ s ∧ ok y
  | (s, .pass v y _) => m.since ≤ s ∧ m.since ≤ v ∧ ok y
  | (s, _) => m.since ≤ s

theorem blur_add {m : Mode} {ok n n' e} (f : m.fits ok e) (h : Notes.blur m.since n = Notes.blur m.since n') :
    (n.add e).blur m.since = (n'.add e).blur m.since := by
  obtain ⟨s, e⟩ := e
  obtain ⟨a, b, c, d, o, x, y, z⟩ := n
  obtain ⟨a', b', c', d', o', x', y', z'⟩ := n'
  simp only [Notes.blur, Notes.mk.injEq] at h
  obtain ⟨rfl, hb, hc, rfl, rfl, hx, hy, hz⟩ := h
  have key (N) (p q : ℕ → ℕ → ℕ) (hp : ∀ v v', p v 0 = q v' 0 → p v 1 = q v' 1) {y y' : List (ℕ × ℕ)}
      (h : (y.filter (N ≤ ·.1)).map (Prod.map id (p · 0)) = (y'.filter (N ≤ ·.1)).map (Prod.map id (q · 0))) :
      (y.filter (N ≤ ·.1)).map (Prod.map id (p · 1)) = (y'.filter (N ≤ ·.1)).map (Prod.map id (q · 1)) := by
    generalize y.filter _ = y, y'.filter _ = y' at *
    induction y generalizing y' with
    | nil => cases y' <;> simp_all
    | cons u y ih => 
      rcases y' with _ | ⟨u', y'⟩
      · cases h
      · obtain ⟨h₁, h₂⟩ := List.cons.inj h
        have e : u.1 = u'.1 := (congrArg Prod.fst h₁ :)
        have e' : p u.2 1 = q u'.2 1 := hp _ _ (congrArg Prod.snd h₁)
        simp only [List.map_cons, ih _ h₂, Prod.map, id, e, e']
  have gone (w : Option ℕ) (hw : ∀ v < m.since, w ≠ some v) := key m.since
    (fun v i => if v < m.since then (if (if i = 0 then z.map (·.1) else w) = some v then 0 else 1) else v)
    (fun v i => if v < m.since then (if (if i = 0 then z'.map (·.1) else w) = some v then 0 else 1) else v)
    (by intro v v'; have := hw v; have := hw v'; grind) hy
  have one (w : Option ℕ) (hw : ∀ v < m.since, w ≠ some v) :
      (if d = none then 0 else if x < m.since then if w = some x then 0 else 1 else x) =
        if d = none then 0 else if x' < m.since then if w = some x' then 0 else 1 else x' := by
    have := hw x; have := hw x'; clear key gone hy hz; grind
  cases e <;> simp only [Mode.fits] at f <;> simp only [Notes.add]
  case renewed =>
    split_ifs with g
    · simp only [Notes.blur, hb, hc, hx, hy, hz]
    · simp only [g, if_false] at hx
      have : (m.since ≤ b.getD s ↔ m.since ≤ b'.getD s) ∧ (m.since ≤ b.getD s → b.getD s = b'.getD s) := by
        clear key gone one hy hz hx
        rcases b with _ | b <;> rcases b' with _ | b' <;> simp at hb ⊢ <;> grind
      simp only [Notes.blur, hb, hc, hz, List.filter_cons, decide_eq_true_eq, ← this.1, if_true]
      split_ifs with k
      · simp only [List.map_cons, hy, Prod.map, hx, id, this.2 k]
      · rw [hy]
  case store => exact (Notes.mk.injEq ..).mpr ⟨rfl, hb, hc, rfl, rfl, one (some s) (by grind), gone (some s) (by grind), rfl⟩
  case lose => exact (Notes.mk.injEq ..).mpr ⟨rfl, hb, hc, rfl, rfl, one none (by grind), gone none (by grind), rfl⟩
  case pass => simp only [Notes.blur, hc, hy, hz, f.2.1.not_gt, if_false]
  all_goals simp only [Notes.blur, hb, hc, hx, hy, hz]

open Classical in
noncomputable def abstract : Abstract leakage where
  A := Book
  blank := {}
  tell u b := { b with told := b.told ++ [u] }
  get m b := b.shows m
  Upd _ := List (ℕ × Entry)
  Rest _ := List Bytes × List (ℕ × Entry)
  put m u b := if ∀ e ∈ u, m.fits (m.offered (b.shows m).recent (b.shows m).notes.next) e then { b with log := u ++ b.log } else b
  rest m b := (b.told, b.log.dropWhile (m.since ≤ ·.1))
  ext m _ a a' h h' := by
    have x : a.log.takeWhile _ = a'.log.takeWhile _ := congrArg Shown.recent h
    obtain ⟨y, z⟩ := Prod.mk.inj h'
    cases a; cases a'
    exact congrArg₂ _ y ((List.takeWhile_append_dropWhile ..).symm.trans ((congrArg₂ _ x z).trans (List.takeWhile_append_dropWhile ..)))
  get_put m _ u a a' h := by
    rw [h]
    split_ifs with c
    swap; · exact h
    obtain ⟨x, y, s, p⟩ := Shown.ext_iff.1 h
    have late : ∀ e ∈ u, decide (m.since ≤ e.1) = true := fun e g => by
      have := c e g; rcases e with ⟨_, _ | _ | _ | _ | _ | _ | _ | _⟩ <;> simp_all [Mode.fits]
    have r (b : Book) : (Book.shows { b with log := u ++ b.log } m).recent = u ++ (b.shows m).recent :=
      List.takeWhile_append_of_pos late
    have n : ∀ u : List (ℕ × Entry), (∀ e ∈ u, m.fits (m.offered (a'.shows m).recent (a'.shows m).notes.next) e) →
        (Book.notes { a with log := u ++ a.log }).blur m.since = (Book.notes { a' with log := u ++ a'.log }).blur m.since ∧
        ∀ y, (Book.notes { a' with log := u ++ a'.log }).next = some y → m.offered (a'.shows m).recent (a'.shows m).notes.next y := by
      intro u c
      induction u with
      | nil => exact ⟨y, fun _ e => .inr (.inl e)⟩
      | cons e u ih =>
        obtain ⟨i, j⟩ := ih fun e g => c e (.tail _ g)
        have f := c e (.head _)
        refine ⟨blur_add f i, fun y => ?_⟩
        show ((Book.notes { a' with log := u ++ a'.log }).add e).next = _ → _
        rcases e with ⟨_, _ | _ | _ | _ | _ | _ | _ | _⟩ <;> simp only [Notes.add]
        case pass => rintro ⟨⟩; exact f.2.2
        case renewed => split_ifs; exacts [j y, nofun]
        all_goals exact j y
    obtain ⟨n, j⟩ := n u c
    have nx : (Book.notes { a with log := u ++ a.log }).next = (Book.notes { a' with log := u ++ a'.log }).next :=
      (congrArg Notes.next n :)
    refine Shown.ext ((r a).trans (x ▸ (r a').symm)) n s (funext₂ fun t v => propext ?_)
    have p := (congrFun₂ p t v).to_iff
    have e₁ := r a; have e₂ := r a'
    have y' : a.notes.next = a'.notes.next := (congrArg Notes.next y :)
    have back : m.offered (u ++ (a'.shows m).recent) (Book.notes { a' with log := u ++ a'.log }).next v →
        m.offered (a'.shows m).recent (a'.shows m).notes.next v := by
      rintro (g | g | ⟨k, g⟩)
      exacts [.inl g, j v g, (List.mem_append.1 g).elim (fun g => (c _ g).2) fun g => .inr (.inr ⟨k, g⟩)]
    simp only [Book.shows] at e₁ e₂ x p back ⊢
    rw [e₁, e₂, x, nx]
    rw [x, y'] at p
    exact and_congr_right fun g => and_congr_right fun o =>
      ⟨fun z => (p.1 ⟨g, back o, z⟩).2.2, fun z => (p.2 ⟨g, back o, z⟩).2.2⟩
  rest_put m _ u a := by
    split_ifs with c
    · refine congrArg _ (List.dropWhile_append_of_pos fun e g => ?_)
      have := c e g; rcases e with ⟨_, _ | _ | _ | _ | _ | _ | _ | _⟩ <;> simp_all [Mode.fits]
    · rfl
  apart_get _ _ _ _ := nofun
  apart_put _ _ _ _ _ := nofun

end Sylvanite.Pw.Account
