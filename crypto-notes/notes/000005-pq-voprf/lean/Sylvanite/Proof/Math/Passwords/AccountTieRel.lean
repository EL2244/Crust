import Sylvanite.Proof.Math.Passwords.AccountTieKit
/-! The relation within a step between the machine on the true strings and the layer. -/
namespace Sylvanite.Pw.Account
open Final Harden Web

variable {K St : Type}

/-- The bytes of record number `x`. -/
def Rear.record (s : Rear K St) (x : Option ℕ) : Option Bytes := x.bind fun x => s.back.stored[x]?.map (·.1)
def Rear.has (s : Rear K St) (x : Option ℕ) : Prop := ∀ n ∈ x, n < s.back.stored.length

/-- The table counts the game's calls and describes its keys and records. -/
structure Global (t : Table) (s : Rear K St) : Prop where
  keys : t.keys = s.back.shop.keys.map (·.1)
  calls : t.calls = s.back.shop.jobs.length ∧ t.calls = s.back.jobs.length
  stored : List.Forall₂ (fun (f : Filed) (r : Bytes × Sides) => f.secret.length = 32 ∧ r.2.2.2 = [1] ∧
    (∃ R, Record.read.all r.1 = .ok R ∧ R.kref = f.kref ∧ R.stretch = f.stretch) ∧
    ∃ tag, (⟨r.1, tag, r.2.1.1, r.2.2.1, f.secret⟩ : Harden.Entry) ∈ s.back.shop.log) t.stored s.back.stored
  drawn : s.drawn ∧ s.back.decoy.length = 32
  hushed : ∀ n ∈ s.hushed, n < s.back.jobs.length
  opens : s.back.opened.length = s.back.shop.opened.length
  got : ∀ p ∈ s.got, s.back.shop.jobs[p.1]? = some none

/-- The game can move what call `j` opened, as the renewal `n` does. -/
def Movable (s : Rear K St) (name : Bytes) (j : ℕ) (n : Renewal) : Prop := ∃ i hd a, n.handle = some hd ∧ hd.length = 32 ∧
  s.got.lookup j = some i ∧ s.back.shop.opened[i]? = some (⟨n.secret, n.account, hd, n.stale⟩, n.pw) ∧
  s.back.opened[i]? = some ((name, a), (n.pw, [1]))

/-- The sides `v` of a check in sight against record `y`. -/
def Sight (s : Rear K St) (name : Bytes) (y : ℕ) (pw : Bytes) (v : Sides) : Prop := ∃ x a e pw₂,
  s.back.stored[y]? = some (x, (name, a), e) ∧ v = ((name, a), (pw, pw₂)) ∧ (pw = e.1) = (pw₂ = e.2)

/-- A waiting call of the account `name`, whose passwords `read` gives. -/
inductive Waits (name : Bytes) (read : Ref → Option Bytes) (s : Rear K St) : Job St × Ref × Door × ℕ → Wait → Prop
  | check {p pw rc st j v i new passes mv r door u} : s.back.shop.jobs[j]? = some (some ⟨p, pw, .inr (rc, st)⟩) →
      s.back.jobs[j]? = some (v, false) → p.account = name → Web.Fits p → s.has i → (i ≠ none → rc = s.record i) →
      (j ∈ s.hushed → door = .quiet) → (door ≠ .quiet → passes = new.isSome) → (∀ n ∈ new, read r = some n) →
      (∀ y ∈ i, door ≠ .quiet → mv = true → ∀ n ∈ new, st = true ∧ n = pw ∧ Sight s name y pw v) →
      Waits name read s (.check p (s.record i) new mv, r, door, u) (.check j i passes mv r door u)
  | set {p pw j a f old} : s.back.shop.jobs[j]? = some (some ⟨p, pw, .inl f.secret⟩) →
      s.back.jobs[j]? = some (((name, a), (pw, [1])), true) → p.account = name → Web.Fits p → j ∉ s.hushed →
      f.secret.length = 32 → p.record.kref = f.kref → p.record.stretch = f.stretch → read f.pw = some pw →
      Waits name read s (.set p f.secret old, f.pw, .seen, 0) (.set j f old.isSome)

def Wait.j : Wait → ℕ
  | .check j .. | .set j .. => j

/-- What a step that closes at most call `j` leaves to the others. -/
structure Grows (j : Option ℕ) (s s' : Rear K St) : Prop where
  keys : s'.back.shop.keys = s.back.shop.keys
  decoy : s'.back.decoy = s.back.decoy
  stored : s.back.stored <+: s'.back.stored
  jobs : s.back.jobs <+: s'.back.jobs
  live : ∀ n, some n ≠ j → ∀ y ∈ s.back.shop.jobs[n]?, s'.back.shop.jobs[n]? = some y
  hushed : ∀ n < s.back.jobs.length, n ∈ s'.hushed → n ∈ s.hushed
  opened : s.back.shop.opened <+: s'.back.shop.opened ∧ s.back.opened <+: s'.back.opened ∧
    ∀ n i, s.got.lookup n = some i → s'.got.lookup n = some i

/-- The settings: `w` is what the game builds from `c`. -/
structure Built (c : Cfg) (refs : List Bytes) (w : Web K) (s : Rear K St) : Prop where
  decoy : s.back.decoy = w.decoy
  web : ∀ {St SK}, ({ c with decoy := w.decoy }.web s.back.shop.keys : Party K St SK _) = pure w
  refs : refs = (w.key :: w.older).map (·.1)
  ok : w.stretch = c.stretch ∧ c.stretch.ok

/-- The state within a step that began at `z₀`. The names checked without a record stay within `U`. -/
structure Inv (j : Option ℕ) (U : List Two) (z₀ z : Both K St) : Prop where
  desk : z.desk
  global : Global z.l.2 z.s
  grows : Grows j z₀.s z.s
  unknown : z.s.back.unknown ⊆ U
  table : z.l.2.jobs = z₀.l.2.jobs ∧ z.l.2.names = z₀.l.2.names ∧ z.l.2.count = z₀.l.2.count ∧ z.l.2.due = z₀.l.2.due
  stored : z₀.l.2.stored <+: z.l.2.stored

/-- No record was written. -/
def Both.Kept (z₀ z : Both K St) : Prop :=
  z.d.records = z₀.d.records ∧ z.l.2.cur = z₀.l.2.cur ∧ z.d.stored = z₀.d.stored

/-- The same message, with a new waiting call. -/
def Sent (name : Bytes) (read : Ref → Option Bytes) (r : Ref) (door : Door) (v : ℕ) (P : Job St → Wait → Prop) (z₀ : Both K St)
    (a : Next St) (a' : Move) (z : Both K St) : Prop :=
  ∃ m job w, a = .send m job ∧ a' = .send m w ∧ Waits name read z.s (job, r, door, v) w ∧ z₀.s.back.jobs.length ≤ w.j ∧ P job w

/-- The end of a call in era `g`. -/
structure Ends (name : Bytes) (read : Ref → Option Bytes) (g : ℕ) (job : Job St × Ref × Door × ℕ) (w : Wait) (z₀ : Both K St)
    (a : Except Why (Next St)) (a' : Except Why Move) (z : Both K St) : Prop where
  seen : Next.seen job.2.2.1 a = Move.seen job.2.2.1 a'
  silent : (∀ m j, a ≠ .ok (.send m j)) ∧ ∀ m j, a' ≠ .ok (.send m j)
  passed : ∀ n, a = .ok (.passed n) → job.2.2.1 ≠ .quiet → a' = .ok (.passed n.secret n.handle.isSome w.j) ∧ n.account = name ∧
    read job.2.1 = some n.pw ∧ n.secret.length = 32 ∧ (n.handle.isSome → Movable z.s name w.j n) ∧
    ∃ j i ps mv r d u, w = .check j (some i) ps mv r d u ∧ z₀.s.record (some i) = some n.old
  store : z₀.Kept z ∨ (∀ n, a ≠ .ok (.passed n)) ∧ (∀ k mv j, a' ≠ .ok (.passed k mv j)) ∧ ∃ j f rn x e pw, w = .set j f rn ∧ read f.pw = some pw ∧ z.d.stored ∧
    z.d.records = Function.update z₀.d.records name (some x) ∧
    z.l.2.cur = Function.update z₀.l.2.cur g (some z₀.s.back.stored.length) ∧
    z.s.back.stored = z₀.s.back.stored ++ [(x, (name, e), (pw, [1]))] ∧ z.l.2.stored = z₀.l.2.stored ++ [f]

end Sylvanite.Pw.Account
