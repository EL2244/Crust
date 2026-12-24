import Sylvanite.Proof.Math.Passwords.AccountTieRel
/-! One account against the layer's table. -/
namespace Sylvanite.Pw.Account
open Final Harden Web

variable {K St : Type} {s s' : Rear K St} {V V' : ℕ → Option ℕ} {t t' : Table} {j : Option ℕ}

/-- What waiting calls need of a later state. -/
structure Later (j : Option ℕ) (s s' : Rear K St) : Prop where
  stored : s.back.stored <+: s'.back.stored
  jobs : s.back.jobs <+: s'.back.jobs
  live : ∀ n, some n ≠ j → ∀ y ∈ s.back.shop.jobs[n]?, s'.back.shop.jobs[n]? = some y
  hushed : ∀ n < s.back.jobs.length, n ∈ s'.hushed → n ∈ s.hushed
  opened : s.back.shop.opened <+: s'.back.shop.opened ∧ s.back.opened <+: s'.back.opened ∧
    ∀ n i, s.got.lookup n = some i → s'.got.lookup n = some i

theorem Grows.later (g : Grows j s s') : Later j s s' := ⟨g.stored, g.jobs, g.live, g.hushed, g.opened⟩
theorem Later.refl (j) (s : Rear K St) : Later j s s := ⟨List.prefix_rfl, List.prefix_rfl, fun _ _ _ e => e, fun _ _ e => e,
  List.prefix_rfl, List.prefix_rfl, fun _ _ e => e⟩

theorem Movable.grow {name k n} (x : Movable s name k n) (g : Later j s s') : Movable s' name k n :=
  have ⟨i, hd, a, b₁, b₂, b₄, b₅, b₆⟩ := x
  ⟨i, hd, a, b₁, b₂, g.opened.2.2 _ _ b₄, prefix_get g.opened.1 b₅, prefix_get g.opened.2.1 b₆⟩

theorem Later.record (g : Later j s s') {i} (h : s.has i) : s'.has i ∧ s'.record i = s.record i := by
  refine ⟨fun n e => (h n e).trans_le g.stored.length_le, ?_⟩
  rcases i with _ | n
  · rfl
  · simp [Rear.record, prefix_get g.stored (List.getElem?_eq_getElem (h n rfl)), List.getElem?_eq_getElem (h n rfl)]

theorem Waits.lt {name read job w} (x : Waits name read s job w) : w.j < s.back.jobs.length := by
  cases x <;> exact (List.getElem?_eq_some_iff.1 ‹s.back.jobs[_]? = _›).1

theorem Waits.grow {name read read' job w} (x : Waits name read s job w) (g : Later j s s') (n : some w.j ≠ j)
    (r : ∀ a y, read a = some y → read' a = some y) : Waits name read' s' job w := by
  have l := x.lt
  cases x with
  | check a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₀ =>
    obtain ⟨x, e⟩ := g.record a₅
    rw [← e] at a₆ ⊢
    exact .check (g.live _ n _ a₁) (prefix_get g.jobs a₂) a₃ a₄ x a₆ (fun y => a₇ (g.hushed _ l y)) a₈ (fun k y => r _ _ (a₉ k y))
      fun y b c d n f => have ⟨u, v, x, a, e, w, q, q'⟩ := a₀ y b c d n f; ⟨u, v, x, a, e, w, prefix_get g.stored q, q'⟩
  | set a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ =>
    exact .set (g.live _ n _ a₁) (prefix_get g.jobs a₂) a₃ a₄ (fun y => a₅ (g.hushed _ l y)) a₆ a₇ a₈ (r _ _ a₉)

/-- Version `v` is the record `y`. -/
def Ver (V : ℕ → Option ℕ) (s : Rear K St) (v : ℕ) (y : Bytes) : Prop := ∃ i, V v = some i ∧ s.record (some i) = some y

theorem Ver.grow {v y} (x : Ver V s v y) (g : Later j s s') (h : ∀ v i, V v = some i → V' v = some i) : Ver V' s' v y := by
  obtain ⟨i, a, b⟩ := x
  refine ⟨i, h _ _ a, (g.record ?_).2.trans b⟩
  rintro _ ⟨⟩
  by_contra c
  simp [Rear.record, List.getElem?_eq_none (not_lt.1 c)] at b

def Book.owns (b : Book) (g : ℕ) : Prop := (g, .era) ∈ b.log ∨ (g, .unknown) ∈ b.log
def Book.offers (b : Book) (g : ℕ) (r : Ref) : Prop := ∃ k, g ≤ k ∧ (k, .offer r) ∈ b.log

/-- What the notes say about a call of era `g`. -/
def Extra (V : ℕ → Option ℕ) (s : Rear K St) (b : Book) (g : ℕ) : Job St × Ref × Door × ℕ → Wait → Prop
  | (.set _ _ old, _), .set _ f _ => (g, .era) ∈ b.log ∧ b.offers g f.pw ∧
      ∀ y ∈ old, ∃ β, b.notes.bases.lookup g = some β ∧ Ver V s β y
  | _, .check _ i _ _ r door v => (∀ y ∈ i, V v = some y ∧ g ≤ v ∧ ∃ e, (v, e) ∈ b.log) ∧ (door = .moves → b.offers g r)
  | _, _ => True

def Due (V : ℕ → Option ℕ) (s : Rear K St) (a : Acct St) (g : ℕ) (x : Job St × Ref × Door × ℕ) (w : Wait) : Prop :=
  Waits a.name a.book.read s x w ∧ Extra V s a.book g x w

structure One (V : ℕ → Option ℕ) (t : Table) (s : Rear K St) (a : Acct St) (kept : Option Bytes) : Prop where
  sorted : a.book.log.Pairwise fun e e' => e'.1 ≤ e.1
  stamps : ∀ e ∈ a.book.log, 2 ≤ e.1 ∧ e.1 < t.count
  name : a.book.notes.named → a.name ∈ t.names ∧ a.name.length < 2 ^ 20
  blank : a.book.notes.named = false → a.book.log = []
  empty : a.book.notes.record = none → a.record = none
  record : ∀ v g, a.book.notes.record = some (v, g) → g ≤ v ∧ (g, .era) ∈ a.book.log ∧ ∃ i y e pw f, V v = some i ∧
    t.cur g = some i ∧ a.record = some y ∧ s.back.stored[i]? = some (y, (a.name, e), (pw, [1])) ∧ t.stored[i]? = some f ∧
    a.book.read f.pw = some pw ∧ a.book.offers g f.pw
  next : a.renewal.isSome = a.book.notes.next.isSome
  renewal : ∀ x ∈ a.renewal, x.account = a.name ∧ kept = some x.secret ∧ x.secret.length = 32 ∧
    (∀ r ∈ a.book.notes.next, a.book.read r = some x.pw) ∧ Ver V s a.book.notes.base x.old ∧ (∃ e, (a.book.notes.base, e) ∈ a.book.log) ∧
    a.book.notes.moves = x.handle.isSome ∧ (x.handle.isSome → Movable s a.name (t.due a.book.notes.base) x)
  bases : (∀ p ∈ a.book.notes.bases, (p.1, .era) ∈ a.book.log) ∧
    (a.book.notes.next ≠ none → ∀ g ∈ a.book.notes.era, a.book.notes.bases.lookup g = none)
  jobs : ∀ g, a.book.owns g → List.Forall₂ (Option.Rel (Due V s a g)) (a.jobs g) (t.jobs g)
  idle : ∀ g, ¬ a.book.owns g → a.jobs g = []

def Acct.mark (a : Acct St) (e : ℕ × Entry) : Acct St := { a with book.log := e :: a.book.log }

theorem notes_note (a : Acct St) (e) : (a.mark e).book.notes = a.book.notes.add e := rfl

theorem notes_era (b : Book) : (∀ g ∈ b.notes.era, (g, .era) ∈ b.log) ∧ ∀ g ∈ b.notes.unknown, (g, .unknown) ∈ b.log := by
  obtain ⟨told, log⟩ := b
  induction log with
  | nil => exact ⟨nofun, nofun⟩
  | cons e l ih =>
    show (∀ g ∈ ((Book.notes ⟨told, l⟩).add e).era, _) ∧ ∀ g ∈ ((Book.notes ⟨told, l⟩).add e).unknown, _
    have a g (h : g ∈ (Book.notes ⟨told, l⟩).era) : (g, Entry.era) ∈ e :: l := .tail _ (ih.1 g h)
    have c g (h : g ∈ (Book.notes ⟨told, l⟩).unknown) : (g, Entry.unknown) ∈ e :: l := .tail _ (ih.2 g h)
    rcases e with ⟨k, _ | _ | _ | _ | _ | _ | _ | _⟩ <;> simp only [Notes.add]
    case era => exact ⟨by rintro _ ⟨⟩; exact .head _, c⟩
    case unknown => exact ⟨a, by rintro _ ⟨⟩; exact .head _⟩
    case pass => exact ⟨nofun, c⟩
    case renewed => split <;> exact ⟨a, c⟩
    all_goals exact ⟨a, c⟩

theorem notes_record (b : Book) : ∀ v g, b.notes.record = some (v, g) → ∃ e, (v, e) ∈ b.log := by
  obtain ⟨told, log⟩ := b
  induction log with
  | nil => nofun
  | cons e l ih =>
    show ∀ v g, ((Book.notes ⟨told, l⟩).add e).record = _ → _
    have a v g (h : (Book.notes ⟨told, l⟩).record = some (v, g)) : ∃ x, (v, x) ∈ e :: l := (ih v g h).imp fun _ => .tail _
    rcases e with ⟨k, _ | _ | _ | _ | _ | _ | _ | _⟩ <;> simp only [Notes.add]
    case store => rintro _ _ ⟨⟩; exact ⟨_, .head _⟩
    case lose => nofun
    case renewed => split <;> exact a
    all_goals exact a

theorem Due.grow {a a' : Acct St} {g x w} (c : Due V s a g x w) (l : Later j s s') (n : some w.j ≠ j)
    (h : ∀ v i, V v = some i → V' v = some i) (nm : a'.name = a.name) (r : ∀ p y, a.book.read p = some y → a'.book.read p = some y)
    (lg : a.book.log ⊆ a'.book.log) (bs : ∀ β, a.book.notes.bases.lookup g = some β → a'.book.notes.bases.lookup g = some β) :
    Due V' s' a' g x w := by
  refine ⟨nm ▸ c.1.grow l n r, ?_⟩
  have o {r} : a.book.offers g r → a'.book.offers g r := fun ⟨k, p, q⟩ => ⟨k, p, lg q⟩
  have e := c.2
  obtain ⟨_ | _, _⟩ := x <;> cases w <;> simp only [Extra] at e ⊢
  · exact ⟨fun y p => ⟨h _ _ (e.1 y p).1, (e.1 y p).2.1, (e.1 y p).2.2.imp fun _ => (lg ·)⟩, fun p => o (e.2 p)⟩
  · exact ⟨fun y p => ⟨h _ _ (e.1 y p).1, (e.1 y p).2.1, (e.1 y p).2.2.imp fun _ => (lg ·)⟩, fun p => o (e.2 p)⟩
  · exact ⟨lg e.1, o e.2.1, fun y p => (e.2.2 y p).imp fun β q => ⟨bs _ q.1, q.2.grow l h⟩⟩

theorem calls_grow {a a' : Acct St} {g x w} (c : List.Forall₂ (Option.Rel (Due V s a g)) x w) (l : Later j s s')
    (n : ∀ y, some y ∈ w → some y.j ≠ j)
    (h : ∀ v i, V v = some i → V' v = some i) (nm : a'.name = a.name) (r : ∀ p y, a.book.read p = some y → a'.book.read p = some y)
    (lg : a.book.log ⊆ a'.book.log) (bs : ∀ β, a.book.notes.bases.lookup g = some β → a'.book.notes.bases.lookup g = some β) :
    List.Forall₂ (Option.Rel (Due V' s' a' g)) x w := by
  induction c with
  | nil => exact .nil
  | cons x _ ih =>
    refine .cons ?_ (ih fun w e => n w (.tail _ e))
    cases x with
    | none => exact .none
    | some x => exact .some (x.grow l (n _ (.head _)) h nm r lg bs)

namespace One
variable {a : Acct St} {kept : Option Bytes}

/-- The game and the table go on, and leave the account's eras as they are. -/
theorem grow (o : One V t s a kept) (l : Later j s s') (h : ∀ v i, V v = some i → V' v = some i)
    (n : ∀ g, a.book.owns g → ∀ y, some y ∈ t.jobs g → some y.j ≠ j)
    (e : ∀ g, a.book.owns g → t'.cur g = t.cur g ∧ t'.jobs g = t.jobs g) (st : t.stored <+: t'.stored)
    (nm : t.names ⊆ t'.names) (c : t.count ≤ t'.count) (du : ∀ v e, (v, e) ∈ a.book.log → t'.due v = t.due v) : One V' t' s' a kept :=
  { o with
    stamps := fun x y => ⟨(o.stamps x y).1, (o.stamps x y).2.trans_le c⟩
    name := fun x => ⟨nm (o.name x).1, (o.name x).2⟩
    record := fun v g x => by
      obtain ⟨a₁, a₂, i, y, e', pw, f, b₁, b₂, b₃, b₄, b₅, b₆⟩ := o.record v g x
      exact ⟨a₁, a₂, i, y, e', pw, f, h _ _ b₁, (e g (.inl a₂)).1 ▸ b₂, b₃, prefix_get l.stored b₄, prefix_get st b₅, b₆⟩
    renewal := fun x y => have ⟨a₁, a₂, a₃, a₄, a₅, ⟨_, a₆⟩, a₇, a₈⟩ := o.renewal x y
      ⟨a₁, a₂, a₃, a₄, a₅.grow l h, ⟨_, a₆⟩, a₇, fun z => du _ _ a₆ ▸ (a₈ z).grow l⟩
    jobs := fun g x => (e g x).2 ▸ calls_grow (o.jobs g x) l (n g x) h rfl (fun _ _ => id) (fun _ => id) fun _ => id }

theorem tell (o : One V t s a kept) (u) : One V t s { a with book.told := a.book.told ++ [u] } kept := by
  have r p y (x : a.book.read p = some y) : Book.read { a.book with told := a.book.told ++ [u] } p = some y := by
    cases p
    exacts [prefix_get (List.prefix_append ..) x, x]
  exact { o with
    record := fun v g x => by
      obtain ⟨a₁, a₂, i, y, e', pw, f, b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := o.record v g x
      exact ⟨a₁, a₂, i, y, e', pw, f, b₁, b₂, b₃, b₄, b₅, r _ _ b₆, b₇⟩
    renewal := fun x y => have ⟨a₁, a₂, a₃, a₄, a₅⟩ := o.renewal x y; ⟨a₁, a₂, a₃, fun p q => r _ _ (a₄ p q), a₅⟩
    jobs := fun g x => calls_grow (o.jobs g x) (.refl none s) (fun _ _ => nofun) (fun _ _ => id) rfl r (fun _ => id) fun _ => id }

/-- A new entry at the last stamp, with the parts that it may change given anew. -/
theorem add (o : One V t s a kept) {k e} {a' : Acct St} {kept' cur due} (hk : 2 ≤ k ∧ t.count = k + 1) (lg : a'.book = (a.mark (k, e)).book)
    (jb : a'.jobs = a.jobs) (nm : a.book.notes.named) (nm' : a'.name = a.name)
    (nw : e = .era ∨ e = .unknown → ¬ a.book.owns k → t.jobs k = [])
    (empty : a'.book.notes.record = none → a'.record = none)
    (record : a'.book.notes.record = a.book.notes.record ∧ a'.record = a.record ∧ cur = t.cur ∨ ∀ v g, a'.book.notes.record = some (v, g) →
      g ≤ v ∧ (g, .era) ∈ a.book.log ∧ ∃ i y e pw f, V v = some i ∧ cur g = some i ∧ a'.record = some y ∧
      s.back.stored[i]? = some (y, (a.name, e), (pw, [1])) ∧ t.stored[i]? = some f ∧ a.book.read f.pw = some pw ∧ a.book.offers g f.pw)
    (next : a'.renewal.isSome = a'.book.notes.next.isSome)
    (renewal : ∀ x ∈ a'.renewal, x.account = a.name ∧ kept' = some x.secret ∧ x.secret.length = 32 ∧
      (∀ r ∈ a'.book.notes.next, a.book.read r = some x.pw) ∧ Ver V s a'.book.notes.base x.old ∧
      (∃ e, (a'.book.notes.base, e) ∈ a.book.log) ∧ a'.book.notes.moves = x.handle.isSome ∧
      (x.handle.isSome → Movable s a.name (due a'.book.notes.base) x))
    (bases : (∀ p ∈ a'.book.notes.bases, (p.1, .era) ∈ a'.book.log) ∧
      (a'.book.notes.next ≠ none → ∀ g ∈ a'.book.notes.era, a'.book.notes.bases.lookup g = none))
    (bs : ∀ g β, a.book.notes.bases.lookup g = some β → a'.book.notes.bases.lookup g = some β) :
    One V { t with cur, due } s a' kept' := by
  have L : a'.book.log = (k, e) :: a.book.log := by rw [lg]; rfl
  have R : a'.book.read = a.book.read := by rw [lg]; rfl
  have sub : a.book.log ⊆ a'.book.log := L ▸ List.subset_cons_self ..
  have N : a'.book.notes.named := by
    rw [lg, notes_note]; cases e <;> simp only [Notes.add, nm]; split <;> first | exact nm | rfl
  have of {g r} : a.book.offers g r → a'.book.offers g r := fun ⟨k, p, q⟩ => ⟨k, p, sub q⟩
  refine ⟨L ▸ .cons (fun x y => by have := (o.stamps x y).2; dsimp only; omega) o.sorted, fun x y => ?_,
    fun _ => nm' ▸ o.name nm, fun x => by simp [N] at x, empty, fun v g x => ?_, next, fun x y => by
      obtain ⟨a₁, a₂, a₃, a₄, a₅, ⟨_, a₆⟩, a₇⟩ := renewal x y
      rw [nm', R]; exact ⟨a₁, a₂, a₃, a₄, a₅, ⟨_, sub a₆⟩, a₇⟩, bases,
    fun g x => ?_, fun g x => jb ▸ o.idle g fun y => x (y.imp (sub ·) (sub ·))⟩
  · rw [L] at y
    rcases List.mem_cons.1 y with rfl | y
    exacts [⟨hk.1, by dsimp only; omega⟩, o.stamps x y]
  · rw [nm', R]
    rcases record with ⟨p, q, rfl⟩ | p
    · obtain ⟨a₁, a₂, i, y, e', pw, f, b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := o.record v g (p ▸ x)
      exact ⟨a₁, sub a₂, i, y, e', pw, f, b₁, b₂, q ▸ b₃, b₄, b₅, b₆, of b₇⟩
    · obtain ⟨a₁, a₂, i, y, e', pw, f, b₁, b₂, b₃, b₄, b₅, b₆, b₇⟩ := p v g x
      exact ⟨a₁, sub a₂, i, y, e', pw, f, b₁, b₂, b₃, b₄, b₅, b₆, of b₇⟩
  · rw [jb]
    by_cases c : a.book.owns g
    · exact calls_grow (o.jobs g c) (.refl none s) (fun _ _ => nofun) (fun _ _ => id) nm' (fun _ _ => R ▸ id) sub (bs g)
    · have : g = k ∧ (e = .era ∨ e = .unknown) := by
        simp only [Book.owns, L, List.mem_cons, Prod.mk.injEq, not_or] at x c; grind
      rw [o.idle g c, this.1, nw this.2 (this.1 ▸ c)]; exact .nil

variable (o : One V t s a kept) {k : ℕ} (hk : 2 ≤ k ∧ t.count = k + 1) (nm : a.book.notes.named)
include o hk nm

theorem offer (r) : One V t s (a.mark (k, .offer r)) kept :=
  o.add hk rfl rfl nm rfl (by simp) o.empty (.inl ⟨rfl, rfl, rfl⟩) o.next o.renewal
    ⟨fun p x => .tail _ (o.bases.1 p x), o.bases.2⟩ fun _ _ => id

theorem unknown (f : t.jobs k = []) : One V t s (a.mark (k, .unknown)) kept :=
  o.add hk rfl rfl nm rfl (fun _ _ => f) o.empty (.inl ⟨rfl, rfl, rfl⟩) o.next o.renewal
    ⟨fun p x => .tail _ (o.bases.1 p x), o.bases.2⟩ fun _ _ => id

theorem era (f : t.jobs k = []) (new : (k, .era) ∉ a.book.log) : One V t s (a.mark (k, .era)) kept :=
  o.add hk rfl rfl nm rfl (fun _ _ => f) o.empty (.inl ⟨rfl, rfl, rfl⟩) o.next o.renewal
    ⟨fun p x => .tail _ (o.bases.1 p x), fun _ => by
      rintro _ ⟨⟩
      exact List.lookup_eq_none_iff.2 fun p x => by
        have := o.bases.1 p x
        simp only [bne_iff_ne]; rintro rfl; exact new this⟩ fun _ _ => id

theorem lose : One V t s (Acct.mark { a with record := none } (k, .lose)) kept :=
  o.add (cur := t.cur) hk rfl rfl nm rfl (by simp) (fun _ => rfl) (.inr nofun) o.next o.renewal
    ⟨fun p x => .tail _ (o.bases.1 p x), o.bases.2⟩ fun _ _ => id

theorem renewed {g} (e : a.book.notes.era = some g) (x : a.book.notes.next ≠ none) :
    One V t s (Acct.mark { a with renewal := none } (k, .renewed)) kept ∧
      (Acct.mark { a with renewal := none } (k, .renewed)).book.notes.bases.lookup g = some a.book.notes.base := by
  have n : (Acct.mark { a with renewal := none } (k, .renewed)).book.notes =
      { a.book.notes with next := none, moves := false, bases := (g, a.book.notes.base) :: a.book.notes.bases } := by
    refine (rfl : _ = a.book.notes.add (k, .renewed)).trans ?_
    simp only [Notes.add, x, if_false, e, Option.getD_some]
  refine ⟨o.add hk rfl rfl nm rfl (by simp) (n ▸ o.empty) (.inl ⟨by rw [n], rfl, rfl⟩) (by rw [n]; rfl) nofun
    ⟨fun p y => ?_, by rw [n]; exact fun y => absurd rfl y⟩ fun g' β y => ?_, by rw [n]; simp⟩
  · rw [n] at y
    rcases List.mem_cons.1 y with rfl | y
    exacts [.tail _ ((notes_era _).1 _ e), .tail _ (o.bases.1 p y)]
  · rw [n]
    have : g' ≠ g := by rintro rfl; rw [o.bases.2 x _ e] at y; cases y
    simpa [List.lookup_cons, beq_eq_false_iff_ne.2 this] using y

theorem pass {x : Renewal} {v r due} (p : x.account = a.name ∧ x.secret.length = 32 ∧ a.book.read r = some x.pw ∧ Ver V s v x.old ∧
      (∃ e, (v, e) ∈ a.book.log) ∧ (x.handle.isSome → Movable s a.name (due v) x)) :
    One V { t with due } s (Acct.mark { a with renewal := some x } (k, .pass v r x.handle.isSome)) (some x.secret) :=
  o.add hk rfl rfl nm rfl (by simp) o.empty (.inl ⟨rfl, rfl, rfl⟩) rfl
    (by rintro _ ⟨⟩; exact ⟨p.1, rfl, p.2.1, by rintro _ ⟨⟩; exact p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, rfl, p.2.2.2.2.2⟩)
    ⟨fun p x => .tail _ (o.bases.1 p x), fun _ => nofun⟩ fun _ _ => id

theorem store {g cur x} (p : g ≤ k ∧ (g, .era) ∈ a.book.log ∧ ∃ i y e pw f, V k = some i ∧ cur g = some i ∧ x = some y ∧
    s.back.stored[i]? = some (y, (a.name, e), (pw, [1])) ∧ t.stored[i]? = some f ∧ a.book.read f.pw = some pw ∧ a.book.offers g f.pw) :
    One V { t with cur } s (Acct.mark { a with record := x } (k, .store g)) kept :=
  o.add hk rfl rfl nm rfl (by simp) nofun (.inr (by rintro _ _ ⟨⟩; exact p)) o.next o.renewal
    ⟨fun p x => .tail _ (o.bases.1 p x), o.bases.2⟩ fun _ _ => id

end One
end Sylvanite.Pw.Account
