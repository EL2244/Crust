import SeedEngine.Setup.Statement.Real

/-! # The set-up of keys: the ideal step

Honest parties start runs on terms, and read what they have stored. The adversary lets a run join a name, and lets it store.
It gets no answer at all.

* A name has one set of terms, and a party joins it once.
* A run stores only after all honest holders have joined its name. The adversary picks the name and the runs that store, so one
  holder may store while another never does.
* The key of a set with honest members only is *hidden*. It is uniform, and only the results of its members show it.
* Under a name, `F` for a pair of honest holders is one random function on the labels of other steps.
* The adversary names all other keys, and all answers under pair keys with a corrupt end, once, as the first run stores on
  the name. All that store get these values. -/
noncomputable section
namespace SeedEngine.Setup
open Finset Function Classical Common

namespace Setting
variable (G : Setting)

/-- The answers that party `j` reads under its key with `l`. -/
abbrev Streams := G.H → G.H → (y : G.X) → G.Out y

/-- Calls of honest parties. -/
inductive User
  | start (m : G.Id) (i : G.H) (τ : G.Terms)
  | look (c : G.Look)

/-- Calls of the adversary. -/
inductive Adv
  | join (m : G.Id) (name : G.Dg)
  | store (m : G.Id) (keys : G.S → G.K) (streams : G.Streams)

/-- Both sides. -/
abbrev Both := G.User ⊕ G.Adv

/-- The state: party and terms of each run, the name that it has joined, whether it has stored, and the values that the
adversary has named. -/
structure Func where
  opened : G.Id → Option (G.H × G.Terms)
  name : G.Id → Option G.Dg
  stored : G.Id → Prop
  named : G.Dg → Option ((G.S → G.K) × G.Streams)

/-- The uniform values of the ideal step: keys of sets by name, and answers by name, pair and label. Only the keys of
the family are read. -/
abbrev Draw := G.Dg ⊕ G.Dg × Sym2 G.H × G.X
/-- Their types. -/
abbrev Draw.Ans : G.Draw → Type := Two (fun _ => G.S → G.K) fun z => G.Out z.2.2
/-- Their distributions. -/
def Draw.law : (z : G.Draw) → PMF (Draw.Ans G z)
  | .inl _ => unif (G.S → G.K)
  | .inr z => unif (G.Out z.2.2)

variable {G}

/-- The answers. -/
@[reducible] def Both.Ans : G.Both → Type
  | .inl (.look c) => c.Ans
  | _ => Unit

/-- All members of the set are honest. -/
def Hidden (τ : G.Terms) (U : G.S) : Prop := ∀ j ∈ G.members τ U, j ∉ G.corrupt

/-- The head of a run that has stored, with the values named under its name. -/
def Func.kept (s : G.Func) (m : G.Id) : Option (G.Head × (G.S → G.K) × G.Streams) := do
  let o ← s.opened m
  let n ← s.name m
  let v ← s.named n
  if s.stored m then some (⟨o.1, o.2, n⟩, v) else none

/-- The ideal step, as a program for each call. -/
def step : (c : G.Both) → G.Func → Prog G.Draw (Draw.Ans G) (c.Ans × G.Func)
  | .inl (.start m i τ), s => pure ((),
    if s.opened m = none ∧ i ∉ G.corrupt ∧ i ∈ G.holders τ then { s with opened := update s.opened m (some (i, τ)) } else s)
  | .inr (.join m n), s => pure ((),
    if s.name m = none ∧ ∃ i τ, s.opened m = some (i, τ) ∧
        ∀ m' i' τ', s.name m' = some n → s.opened m' = some (i', τ') → τ' = τ ∧ i' ≠ i then
      { s with name := update s.name m (some n) } else s)
  | .inr (.store m keys streams), s => pure ((),
    match s.opened m, s.name m with
    | some (_, τ), some n =>
      if ∀ j ∈ G.holders τ, j ∉ G.corrupt → ∃ m', s.opened m' = some (j, τ) ∧ s.name m' = some n then
        { s with stored := update s.stored m True, named := update s.named n (some ((s.named n).getD (keys, streams))) }
      else s
    | _, _ => s)
  | .inl (.look (.result m)), s =>
    match s.kept m with
    | some (h, keys, _) => .ask (.inl h.name) fun hid => pure (some ⟨h, fun U =>
        if h.party ∈ G.members h.terms U then some (if Hidden h.terms U then hid U else keys U) else none⟩, s)
    | none => pure (none, s)
  | .inl (.look (.read m l y)), s =>
    match s.kept m with
    | some (h, _, streams) =>
      if l ∈ (G.holders h.terms).erase h.party then
        if l ∈ G.corrupt then pure (some (streams h.party l y), s)
        else .ask (.inr (h.name, s(h.party, l), y)) fun a => pure (some a, s)
      else pure (none, s)
    | none => pure (none, s)

variable (G) in
/-- The ideal step over its uniform values. -/
def func : Env G.Both Both.Ans := (Env.random (Draw.law G)).served step ⟨fun _ => none, fun _ => none, fun _ => False, fun _ => none⟩

/-! ## Simulators -/

variable (G) in
/-- A simulator answers the messages `B` of the environment and calls the adversary's side of the ideal step. It sees no
result and no read. -/
structure Simulator (B : Type) (RB : B → Type) where
  σ : Type
  first : PMF σ
  act : (c : B) → σ → Prog G.Adv (fun _ => Unit) (RB c × σ)

variable {B : Type} {RB : B → Type}

/-- The answers of the ideal world. A message that starts a run (`opens`) also goes to the ideal step. -/
def front (opens : B → Option (G.Id × G.H × G.Terms)) (S : G.Simulator B RB) :
    (c : B ⊕ G.Look) → S.σ → Prog G.Both Both.Ans (Two RB Look.Ans c × S.σ)
  | .inl c, s => do
    match opens c with
    | some (m, i, τ) => .ask (.inl (.start m i τ)) .ret
    | none => pure ()
    (S.act c s).via fun a => .ask (.inr a) .ret
  | .inr c, s => .ask (.inl (.look c)) fun a => pure (a, s)

/-- The ideal world: a simulator over the ideal step. -/
def idealWith (opens : B → Option (G.Id × G.H × G.Terms)) (S : G.Simulator B RB) : Env (B ⊕ G.Look) (Two RB Look.Ans) where
  σ := S.σ × G.func.σ
  start := S.first.bind fun s => G.func.start.map (s, ·)
  answer := under G.func.answer (front opens S)

/-! ## What the ideal step promises, whatever calls are made on both sides -/

variable (G) in
/-- Any use of both sides. -/
abbrev Uses := Prog G.Both Both.Ans

/-- One look. -/
def look (c : G.Look) : G.Uses c.Ans := .ask (.inl (.look c)) .ret

/-- Passes each call on, and keeps the results that it shows. -/
def logged : (c : G.Both) → List G.Result → G.Uses (c.Ans × List G.Result)
  | .inl (.look (.result m)), w => .ask (.inl (.look (.result m))) fun a => pure (a, a.toList ++ w)
  | c, w => .ask c fun a => pure (a, w)

end Setting
open Setting

/-- **Agreement.** Two results under one name, read at any times, have the same terms, belong to two parties unless they
are one run, and hold the same bytes of each key that they share. -/
def Agree : Prop := ∀ (G : Setting) (p : G.Uses Unit) (p' : Option G.Result → G.Uses Unit) (m m' : G.Id),
  ∀ r ∈ (G.func.law do p; let a ← look (.result m); p' a; let b ← look (.result m'); pure (a, b)).support,
  ∀ a ∈ r.1, ∀ b ∈ r.2, a.name = b.name →
    a.terms = b.terms ∧ (a.party = b.party → m = m') ∧ ∀ U, ∀ k ∈ a.keys U, ∀ k' ∈ b.keys U, k = k'

/-- **One function for a pair.** Two runs that have stored under one name read the same answer under their pair key. -/
def OneStream : Prop := ∀ (G : Setting) (p p' : G.Uses Unit) (m m' : G.Id) (j l : G.H) (y : G.X),
  ∀ r ∈ (G.func.law do
    p; let a ← look (.result m); let u ← look (.read m l y); p'; let b ← look (.result m'); let v ← look (.read m' j y)
    pure ((a, u), b, v)).support,
  ∀ a ∈ r.1.1, ∀ b ∈ r.2.1, a.name = b.name → a.party = j → b.party = l → r.1.2 = r.2.2

/-- **All take part.** If an honest holder starts no run on some terms, nobody stores on them. -/
def AllStart : Prop := ∀ (G : Setting) (p : G.Uses Unit) (m : G.Id) (j : G.H) (τ : G.Terms), j ∈ G.holders τ → j ∉ G.corrupt →
  p.Calls (fun c => decide (∃ m, c = .inl (.start m j τ))) 0 →
  ∀ r ∈ (G.func.law do p; look (.result m)).support, ∀ a ∈ r, a.terms ≠ τ

/-- **Hidden keys are unread.** A program names a run, a set and a value. The chance that the run then holds this value as a hidden
key, while no result that the program has read under this name holds the key of this set, is at most one over the number of
values of a key. -/
def Unguessed : Prop := ∀ (G : Setting) (p : G.Uses (G.Id × G.S × G.K)),
  G.func.Pr (do
    let ((m, U, k), w) ← p.serve logged []
    let r ← look (.result m)
    pure (∃ a ∈ r, Hidden a.terms U ∧ a.keys U = some k ∧ ∀ b ∈ w, b.name = a.name → b.keys U = none)) ≤ 1 / Fintype.card G.K

end SeedEngine.Setup
