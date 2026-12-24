import RobustTools.Statement.Tallies
/-! # Tools for robust signers on seeds: locks, and who is ready

In round 1 of a batch each preparer notes the hash of a secret string `s_j`. In the act of its pass of the last tally it *locks*: it sends
`s_j`. It is *ready* when it has locked and holds a preimage for each note in its view. A preparer *opens* a batch only if it has not
locked, and then it leaves the tally. `Locks` is the step on preimages, and `Ready` is part (a) of Lemma B of proofs/exact-robust.md for any batch whose last step
is a tally on a view that holds the notes. The label of the blinds stands for the name of the batch. The strings `s_j` are uniform, where section 3 of that file
takes them from a PRF under a key of the party. Join is a tally under a label of its own that never opens. -/
noncomputable section
namespace RobustTools
open Finset Function Classical Common
open scoped ENNReal

/-- Names of batches, secret strings and digests. -/
structure Locking (H : Type) where
  (Name Seed Dg : Type)
  [names : Fintype Name] [seed : Fintype Seed] [seed' : Nonempty Seed] [dg : Fintype Dg] [dg' : Nonempty Dg]
  corrupt : Finset H

attribute [instance] Locking.names Locking.seed Locking.seed' Locking.dg Locking.dg'

namespace Locking
variable {H : Type} [Fintype H] (S : Locking H)
/-- A call of the hash holds the name, the owner and a string. -/
abbrev Hash := S.Name × H × S.Seed
abbrev Code := Prog S.Hash fun _ => S.Dg
inductive Act
  | hash (z : S.Hash)
  | note (x : S.Name) (j : H)
  | lock (x : S.Name) (j : H)
  | test (x : S.Name) (P : Finset H) (notes : H → S.Dg) (pre : H → S.Seed)
variable {S} in
@[reducible] def Act.Ans : S.Act → Type | .hash _ => S.Dg | .note .. => Option S.Dg | .lock .. => Option S.Seed | .test .. => Prop
/-- The strings with their notes, and who has locked. -/
structure State where (noted : S.Name → H → Option (S.Seed × S.Dg)) (locked : S.Name → H → Prop)
def State.start : S.State := ⟨fun _ _ => none, fun _ _ => False⟩
variable {S}
/-- Each listed string has its note as hash. -/
def opens (x : S.Name) (notes : H → S.Dg) (pre : H → S.Seed) : List H → S.Code Prop
  | [] => pure True
  | l :: ls => do
    let h : S.Dg ← call (x, l, pre l)
    pure (h = notes l ∧ (← opens x notes pre ls))
/-- The steps. If `strict` holds, a test fails while an honest note that stands among `notes` has an owner that has not locked. -/
def steps (strict : Prop) : (a : S.Act) → S.State → S.Code (a.Ans × S.State)
  | .hash z, s => (·, s) <$> call z
  | .note x j, s => if j ∉ S.corrupt ∧ s.noted x j = none then do
      let y ← sample (unif S.Seed)
      let h : S.Dg ← call (x, j, y)
      pure (some h, { s with noted := update s.noted x (update (s.noted x) j (some (y, h))) })
    else pure (none, s)
  | .lock x j, s => pure ((s.noted x j).map (·.1), { s with locked := fun x' l => s.locked x' l ∨ (x' = x ∧ l = j ∧ s.noted x j ≠ none) })
  | .test x P notes pre, s =>
    (fun ok => (ok ∧ (strict → ∀ l ∈ P, ∀ y, s.noted x l = some (y, notes l) → s.locked x l), s)) <$> opens x notes pre P.toList
variable (S)
def oracle : Env S.Hash fun _ => S.Dg := Env.random fun _ => unif S.Dg
/-- For each call that may hold a string of another party, one over the number of strings and one over the number of digests. -/
def bound (hashes tests : ℕ) : ℝ≥0∞ :=
  (hashes + Fintype.card H * tests : ℕ) * (1 / (Fintype.card S.Seed : ℝ≥0∞) + 1 / Fintype.card S.Dg)
end Locking

/-- **A preimage is a guess until its owner locks.** -/
def Locks : Prop := ∀ (H : Type) [Fintype H] (S : Locking H) (α : Type) (A : Prog S.Act Locking.Act.Ans α) (hashes tests : ℕ),
  A.Calls (fun | .hash _ => true | _ => false) hashes → A.Calls (fun | .test .. => true | _ => false) tests →
  ∀ F : α → ℝ≥0∞, (∀ a, F a ≤ 1) →
    mean (S.oracle.law (A.serve (Locking.steps False) (.start S))) (fun r => F r.1) ≤
      mean (S.oracle.law (A.serve (Locking.steps True) (.start S))) (fun r => F r.1) + S.bound hashes tests

/-! ## The end of a batch -/

namespace Tallying
variable {H : Type} [Fintype H] {f : ℕ} (G : Tallying H f) (Seed : Type) [Fintype Seed] [Nonempty Seed]
abbrev locks : Locking H := { Name := G.Blind, Seed := Seed, Dg := G.Dg, corrupt := G.corrupt }
/-- What the adversary and the rest of the batch ask of the preparers. A commit holds the notes in the view of its sender. -/
inductive Step
  | hash (z : G.commits.Hash) | hash' (z : (G.locks Seed).Hash)
  | note (b : G.Blind) (j : H)
  | commit (κ : G.Key) (j : H) (a : G.Frame) (d : G.Own) (notes : H → G.Dg)
  | root (κ : G.Key) (j : H) (ρ : G.Dg)
  | list (κ : G.Key) (j : H) (E : H → G.Entry × G.Salt)
  | ready (κ : G.Key) (j : H) (pre : H → Seed)
  | «open» (b : G.Blind) (j : H)
  | give (κ : G.Key) (j : H)
inductive Shown
  | refused | digest (g : G.Dg) | reveal (m : G.Entry × G.Salt) | failed | locked (s : Seed) | ready | blinds (β : G.Blinds) | entry (m : G.Entry)
/-- The own notes, the one commit of a party in a batch, who has passed, who is ready, who has opened, and whether a promise is broken. -/
structure Memory where
  (note : G.Blind → H → Option G.Dg) (sent : G.Blind → H → Option (G.Key × G.Frame × (H → G.Dg)))
  (passed ready : G.Key → H → Prop) (dead : G.Blind → H → Prop) (foul : Prop)
variable {G Seed}
/-- The commit of `j` under the key `κ`, if it has not opened this batch. -/
def Memory.live (m : G.Memory) (κ : G.Key) (j : H) : Option (G.Frame × (H → G.Dg)) :=
  if h : ∃ y : G.Frame × (H → G.Dg), m.sent y.1.blind j = some (κ, y) ∧ ¬ m.dead y.1.blind j then some h.choose else none
/-- The promises: a key fixes the frame and the notes, a batch fixes its `2f + 1` or more preparers, and a party commits once under a key. -/
def Memory.Fouls (m : G.Memory) (κ : G.Key) (j : H) (a : G.Frame) (notes : H → G.Dg) : Prop := #a.P < 2 * f + 1 ∨
  ∃ b l y, m.sent b l = some y ∧ ((y.1 = κ ∧ (l = j ∨ y.2 ≠ (a, notes))) ∨ (b = a.blind ∧ y.2.1.P ≠ a.P))
/-- Programs over the steps of tallies and of locks. -/
abbrev Both (G : Tallying H f) (Seed : Type) [Fintype Seed] [Nonempty Seed] :=
  Prog (G.commits.Act G.Own ⊕ (G.locks Seed).Act) (Two (Committing.Act.Ans G.Blinds) Locking.Act.Ans)
def tally (x : G.commits.Act G.Own) : Both G Seed (x.Ans G.Blinds) := call (R := Two _ Locking.Act.Ans) (.inl x)
def latch (x : (G.locks Seed).Act) : Both G Seed x.Ans := call (R := Two (Committing.Act.Ans G.Blinds) _) (.inr x)
/-- The rules of a preparer. -/
def ending : G.Step Seed → G.Memory → Both G Seed (G.Shown Seed × G.Memory)
  | .hash z, m => (.digest ·, m) <$> tally (.hash z)
  | .hash' z, m => (.digest ·, m) <$> latch (.hash z)
  | .note b j, m => (fun | some h => (.digest h, { m with note := update m.note b (update (m.note b) j (some h)) }) | none => (.refused, m)) <$>
      latch (.note b j)
  | .commit κ j a d notes, m =>
    if m.note a.blind j = some (notes j) ∧ m.sent a.blind j = none ∧ ¬ m.dead a.blind j ∧ j ∈ a.P ∧ a.rings.Nonempty then
      (fun h => (h.elim .refused .digest, { m with
        sent := update m.sent a.blind (update (m.sent a.blind) j (some (κ, a, notes))), foul := m.foul ∨ m.Fouls κ j a notes })) <$>
        tally (.commit κ j a d)
    else pure (.refused, m)
  | .root κ j ρ, m => if m.live κ j = none then pure (.refused, m) else (·.elim .refused .reveal, m) <$> tally (.root κ j ρ)
  | .list κ j E, m => match m.live κ j with
    | some y => do
      let ok : Option Prop ← tally (.list κ j E)
      if ok = some True then
        (fun s : Option Seed => (s.elim .refused .locked, { m with passed := fun κ' l => m.passed κ' l ∨ (κ' = κ ∧ l = j) })) <$>
          latch (.lock y.1.blind j)
      else pure (ok.elim .refused fun _ => .failed, m)
    | none => pure (.refused, m)
  | .ready κ j pre, m => match m.live κ j with
    | some y => if m.passed κ j then
        (fun ok : Prop => if ok then (.ready, { m with ready := fun κ' l => m.ready κ' l ∨ (κ' = κ ∧ l = j) }) else (.refused, m)) <$>
          latch (.test y.1.blind y.1.P y.2 pre)
      else pure (.refused, m)
    | none => pure (.refused, m)
  | .open b j, m => if j ∉ G.corrupt ∧ ∀ y, m.sent b j = some y → ¬ m.passed y.1 j then
      (.blinds ·, { m with dead := fun b' l => m.dead b' l ∨ (b' = b ∧ l = j) }) <$> tally (.free b) else pure (.refused, m)
  | .give κ j, m => if ∃ b y, m.sent b j = some (κ, y) ∧ m.dead b j then (·.elim .refused .entry, m) <$> tally (.give κ j)
    else pure (.refused, m)
/-- A party is ready, and an honest preparer has not passed under its key or has opened. -/
def Memory.Torn (m : G.Memory) : Prop :=
  ∃ κ v b y, m.ready κ v ∧ m.sent b v = some (κ, y) ∧ ∃ l ∈ y.1.P \ G.corrupt, ¬ m.passed κ l ∨ m.dead b l
/-- The steps of locks answer their part, over the hash for notes. -/
def latched {α : Type} (p : Both G Seed α) : G.Caller α := aside (fun _ : (G.locks Seed).Hash => unif G.Dg) <| Prod.fst <$> p.serve (fun
  | .inl x, s => (·, s) <$> call (R := Two _ fun _ => G.Dg) (.inl x)
  | .inr x, s => (Locking.steps False x s).via fun z => call (R := Two (Committing.Act.Ans G.Blinds) _) (.inr z)) (.start _)
/-- The caller keeps to the counts of a tally, and to `hashes` calls on notes and `tests` lists of preimages. -/
def Keeps {α : Type} (A : Prog (G.Step Seed) (fun _ => G.Shown Seed) α) (n : Committing.Counts) (hashes tests : ℕ) : Prop :=
  A.Calls (fun | .hash (.commit ..) => true | _ => false) n.leaves ∧ A.Calls (fun | .hash (.root ..) => true | _ => false) n.tops ∧
  A.Calls (fun | .commit .. => true | _ => false) n.commits ∧ A.Calls (fun | .root .. => true | _ => false) n.roots ∧
  A.Calls (fun | .list .. => true | _ => false) n.lists ∧ A.Calls (fun | .hash' _ => true | _ => false) hashes ∧
  A.Calls (fun | .ready .. => true | _ => false) tests
end Tallying

/-- **Who is ready** (Lemma B (a)). On the true entries, and with all promises kept, a run ends with a ready party beside an honest preparer
that has not passed on its view, or that has opened, with chance at most the bounds for tallies and locks. -/
def Ready : Prop := ∀ (H : Type) [Fintype H] (f : ℕ) (G : Tallying H f) (Seed : Type) [Fintype Seed] [Nonempty Seed], G.Ok →
  ∀ (A : Prog (G.Step Seed) (fun _ => G.Shown Seed) Unit) (n : Committing.Counts) (hashes tests : ℕ), Tallying.Keeps A n hashes tests →
    G.played (Tallying.latched ((fun r => r.2.Torn ∧ ¬ r.2.foul) <$> A.serve Tallying.ending
      ⟨fun _ _ => none, fun _ _ => none, fun _ _ => False, fun _ _ => False, fun _ _ => False, False⟩)) True ≤
      G.commits.bound n + (G.locks Seed).bound hashes tests

end RobustTools
