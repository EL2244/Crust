import Sylvanite.Spec.Passwords.PorterCode
import Sylvanite.Spec.Passwords.AccountInd
/-! The game of Spec/Passwords/AccountInd with code/pw/src/porter.rs as the web server. -/
open Aeneas Aeneas.Std sylvanite_pw
namespace Sylvanite.Impl.Pw.AccountPlay
open Sylvanite.Pw Sylvanite.Pw.Account Harden HardenPlay Ind
open WebPlay (flaky ledger Shelf Lim answerC okDesk)

variable [sylvanite_core.Hasher] {η K St SK : Type} (I : host.Host η K St SK) (ans : ∀ q : Call K St SK, η → q.Ans × η)

/-- An account, with machine values for its record, renewal and calls. -/
structure Box (St : Type) where
  book : Book := {}
  who : Bytes := []
  record : Option Buf := none
  renewal : Option porter.Renewal := none
  jobs : ℕ → List (Option (porter.Errand St × Ref × Door × ℕ)) := fun _ => []

def Box.note (a : Box St) (k : ℕ) (l : List Account.Entry) : Box St := { a with book.log := l.map (k, ·) ++ a.book.log }

abbrev Work (η K St : Type) :=
  η × List Bool → harden.Web K → Lim → Shelf → Result (porter.Next St × (η × List Bool) × Lim × Shelf)

section
variable (c : Cfg) (d : Web.Desk) (k : ℕ) (s : Shared K)

def run (a : Box St) (g : ℕ) (r : Ref) (door : Door) (v : ℕ) (x : Work η K St) : Run η (Out × Box St × Shared K) := do
  let .ok w ← (web c s.keys).run | pure (none, a, s)
  fun h => (Code.value (x (h, d.faults) w ⟨(d.ledger.map (·.map u64), []), ⟨u64 d.rate.burst, u64 d.rate.every⟩, u64 d.now⟩
    ⟨d.get, d.swap, fun x => if x = a.who then a.record else none, false⟩)).map fun (y, h, l, t) =>
      ((some (Next.seen door (nextV y), l.ledger.2.map (·.val), t.stored), match y with
        | .Send _ j => { a with jobs := Function.update a.jobs g (a.jobs g ++ [some (j, r, door, v)]) }
        | .Passed x => if door = .moves then Box.note { a with renewal := some x } k [.pass v r x.handle.isSome] else a
        | _ => if t.stored then Box.note { a with record := t.records a.who } k [.store g] else a, s), h.1)

def begin (v : porter.Visit) : Work η K St := (porter.begin (flaky I) ledger shelf · · · · v)

def sets (n : Notes) (a : Box St) (l : List Account.Entry) (r : Ref) (x : Work η K St) :=
  run c d k s (a.note k (l ++ .offer r :: if n.era = none then [.era] else [])) (n.era.getD k) r .seen 0 x

def tests (n : Notes) (a : Box St) (r : Ref) (door : Door) (q : porter.Visit) : Run η (Out × Box St × Shared K) :=
  let a := if door = .moves then a.note k [.offer r] else a
  match n.record with
  | none => run c d k s (a.note k (if n.unknown = none then [.unknown] else [])) (n.unknown.getD k) r door 0 (begin I q)
  | some (v, g) => run c d k s a g r door v (begin I q)

def rest (e : Event) (a : Box St) : Run η (Out × Box St × Shared K) :=
  let (b, n) := (a.book, a.book.notes)
  let idle : Run η (Out × Box St × Shared K) := pure (none, a, s)
  if !n.named then
    match e with
    | .named x =>
      if x ∈ s.names ∨ 2 ^ 20 ≤ x.length then idle else
      pure (none, Box.note { a with who := x } k [.named], { s with names := x :: s.names })
    | _ => idle
  else match e with
    | .named _ => idle
    | .enrol r => (b.read r).elim idle fun pw => sets c d k s n a [] r (begin I (.Enrol (buf a.who) (buf pw)))
    | .check r door => (b.read r).elim idle fun pw => tests I c d k s n a r door (.Check (buf a.who) (buf pw))
    | .change r r' => (b.read r).elim idle fun pw => (b.read r').elim idle fun new =>
      tests I c d k s n a r' .moves (.Change (buf a.who) (buf pw) (buf new))
    | .renew => a.renewal.elim idle fun x => n.next.elim idle fun r =>
      sets c d k s n { a with renewal := none } [.renewed] r fun h w l t =>
        porter.renew (flaky I) ledger h w l x >>= fun o => .ok (o.1, o.2.1, o.2.2, t)
    | .answer g j x => (a.jobs g)[j]?.join.elim idle fun job =>
      run c d k s { a with jobs := Function.update a.jobs g ((a.jobs g).set j none) } g job.2.1 job.2.2.1 job.2.2.2
        fun h _ l t => porter.resume (flaky I) ledger shelf h l t job.1 (answerC x)
    | .lose => pure (none, Box.note { a with record := none } k [.lose], s)
end

def step (i : face.In) (a : Box St) (s : Shared K) : Run η (Out × Box St × Shared K) := do
  let (c, d, k, e) := i
  let decoy ← secret I s.decoy
  if k < s.count then pure (none, a, { s with decoy := some decoy }) else
  rest I { c with decoy } d k { s with decoy := some decoy, count := k + 1 } e a

/-- Passwords and answers below 2^32 bytes, waits below 2^64. -/
def okRef (r : Ref) : Prop := ∀ b ∈ r.getRight?, b.length < 2 ^ 32
def okEvent : Event → Prop
  | .enrol p | .check p _ => okRef p
  | .change p n => okRef p ∧ okRef n
  | .answer _ _ r => (∀ b, r = .ok b → b.length < 2 ^ 32) ∧ ∀ s, r = .error (some (.limited s)) → s < 2 ^ 64
  | _ => True

open Classical in
noncomputable def game : CodeGame η (Obs leakage) (Obs.Ans leakage) Bool where
  σ := (ℕ → Box St) × Shared K
  init := pure (fun _ => {}, {})
  step
    | .step n m i, (s, h) => .pure <|
      if leakage.admits m i ((s n).book.shows m) then
        (fun o => (some o.1, Function.update s n o.2.1, o.2.2)) <$> step I i (s n) h
      else pure (none, s, h)
    | .tell n u, (s, h) => .pure (pure ((), Function.update s n { s n with book.told := (s n).book.told ++ [u] }, h))
    | .ask x, (s, h) => .pure <| (fun k => (k.isSome, s, { h with keys := h.keys ++ k.toList.map (x.2, ·) })) <$>
        Run.ask ans (.validate x.1 x.2)
    | .leak n m, (s, h) => .pure (pure ((s n).book.shows m, s, h))
  tick _ s := s
  judge b _ := b
  small
    | .step _ _ i => okCfg i.1 ∧ okDesk i.2.1 ∧ okEvent i.2.2.2
    | .tell _ u => u.length < 2 ^ 32
    | .ask x => x.2.length < 2 ^ 20
    | _ => True
  refuse
    | .step .. => none
    | .tell .. => ()
    | .ask _ => false
    | .leak _ m => Book.shows {} m

end Sylvanite.Impl.Pw.AccountPlay
