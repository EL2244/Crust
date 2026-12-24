import Common.Tools.Law

/-! # Keyed functions whose labels name their keys

General games for the step from keys to streams. A label `l` has answers of the type `Y l` and names a key `key l`. A program calls
an oracle of the family `O`, which an environment `E` answers, or asks for the answer to a label. Calls are classical. Each solver
below runs the program once and does not rewind it. -/
noncomputable section
namespace SeedEngine.Keyed
open Finset Function Classical Common

section Games
variable {O L N K α : Type} {RO : O → Type} {Y Y₀ : L → Type}

/-- Answers each label by the function `g`, and hands the other calls on. -/
def answering (g : (l : L) → Y l) : (c : O ⊕ L) → Prog O RO (Two RO Y c)
  | .inl y => call y
  | .inr l => pure (g l)

/-- The answer that a table holds for a label, or a new draw from `ν` that the table keeps. -/
def fetch {Q : Type} {R : Q → Type} (ν : (l : L) → PMF (Y l)) (l : L) (T : (l : L) → Option (Y l)) :
    Prog Q R (Y l × ((l : L) → Option (Y l))) :=
  match T l with
  | some v => pure (v, T)
  | none => (fun v => (v, update T l (some v))) <$> sample (ν l)

variable [Fintype K] [Nonempty K] [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)]

/-- **The PRF game.** Tell `F k` under a uniform key from a random function. It is `Common.prf` with a type of answers for each
label (`SamePrf`). The function `F` is fixed and does not call the oracles of `E`. -/
def prf (E : Env O RO) (F : K → (l : L) → Y l) (D : Prog (O ⊕ L) (Two RO Y) Prop) : ℝ :=
  E.Pr (do let k ← sample (unif K); D.via (answering (F k))) - E.Pr (aside (fun l => unif (Y l)) D)

/-! ## One solver for each key -/
section Names
variable [Fintype N] (F : K → (l : L) → Y l) (key : L → N) (T S : Finset N)

/-- A fixed order of the names of keys. -/
def rank (a : N) : ℕ := Fintype.equivFin N a

/-- Labels of the key `a` go to the challenge. Labels of keys in `T` and of earlier keys in `S` get uniform answers from a table, and all
others get `F` under the keys `k`. -/
def around (a : N) (k : N → K) : (c : O ⊕ L) → ((l : L) → Option (Y l)) →
    Prog (O ⊕ L) (Two RO Y) (Two RO Y c × ((l : L) → Option (Y l)))
  | .inl y, t => (·, t) <$> call (R := Two RO Y) (.inl y)
  | .inr l, t =>
    if key l = a then (·, t) <$> call (R := Two RO Y) (.inr l)
    else if key l ∈ T ∨ (key l ∈ S ∧ rank (key l) < rank a) then fetch (fun l => unif (Y l)) l t
    else pure (F (k (key l)) l, t)

/-- **The solver for the key `a`.** It draws the other keys itself and runs `D` once. -/
def toKey (a : N) (D : Prog (O ⊕ L) (Two RO Y) Prop) : Prog (O ⊕ L) (Two RO Y) Prop := do
  let k ← sample (unif (N → K))
  Prod.fst <$> D.serve (around F key T S a k) fun _ => none

/-- Labels of keys in `S` get uniform answers from a table, and all others get `F` under the keys `k`. -/
def mixing (k : N → K) : (c : O ⊕ L) → ((l : L) → Option (Y l)) → Prog O RO (Two RO Y c × ((l : L) → Option (Y l)))
  | .inl y, t => (·, t) <$> call y
  | .inr l, t => if key l ∈ S then fetch (fun l => unif (Y l)) l t else pure (F (k (key l)) l, t)

/-- The program under uniform keys, with random functions in place of the keys in `S`. -/
def mixed (D : Prog (O ⊕ L) (Two RO Y) α) : Prog O RO α := do
  let k ← sample (unif (N → K))
  Prod.fst <$> D.serve (mixing F key S k) fun _ => none
end Names

/-! ## Long streams -/
section Long
variable [∀ l, Fintype (Y₀ l)] [∀ l, Nonempty (Y₀ l)] (gen : (l : L) → Y₀ l → Y l) (long : L → Prop)

/-- The distribution of a stream that `gen` expands from a uniform key of its own. -/
def expanded (l : L) : PMF (Y l) := (unif (Y₀ l)).map (gen l)

/-- **The game of a generator.** At each label that `B` asks, the answer is the expansion of a fresh uniform key, or it is uniform.
The solvers below ask once. -/
def prg (E : Env O RO) (B : Prog (O ⊕ L) (Two RO Y) Prop) : ℝ :=
  E.Pr (aside (expanded gen) B) - E.Pr (aside (fun l => unif (Y l)) B)

/-- Asks for the answer of `F₀` to a label and expands it. -/
def expanding : (c : O ⊕ L) → Prog (O ⊕ L) (Two RO Y₀) (Two RO Y c)
  | .inl y => call (R := Two RO Y₀) (.inl y)
  | .inr l => gen l <$> call (R := Two RO Y₀) (.inr l)

/-- The new long label of number `m`, counted from 0, goes to the challenge. Earlier ones get uniform answers, and later ones get
expansions of fresh keys. The state holds the count of long labels so far and all answers. -/
def aroundLabel (m : ℕ) : (c : O ⊕ L) → ℕ × ((l : L) → Option (Y l)) →
    Prog (O ⊕ L) (Two RO Y) (Two RO Y c × ℕ × ((l : L) → Option (Y l)))
  | .inl y, s => (·, s) <$> call (R := Two RO Y) (.inl y)
  | .inr l, s =>
    match s.2 l with
    | some v => pure (v, s)
    | none => (fun v => (v, if long l then s.1 + 1 else s.1, update s.2 l (some v))) <$>
        if ¬ long l ∨ s.1 < m then sample (unif (Y l)) else if s.1 = m then call (R := Two RO Y) (.inr l)
        else sample (expanded gen l)

/-- **The solver for the long label of number `m`.** -/
def toLabel (m : ℕ) (D : Prog (O ⊕ L) (Two RO Y) Prop) : Prog (O ⊕ L) (Two RO Y) Prop :=
  Prod.fst <$> D.serve (aroundLabel gen long m) (0, fun _ => none)

/-- On each path the long labels in `s` and those that the program asks number at most `n`. -/
def Distinct (n : ℕ) : Prog (O ⊕ L) (Two RO Y) α → Finset L → Prop
  | .ret _, _ => True
  | .draw _ k, s => ∀ b, Distinct n (k b) s
  | .ask (.inl _) k, s => ∀ r, Distinct n (k r) s
  | .ask (.inr l) k, s =>
    let t := if long l then insert l s else s
    t.card ≤ n ∧ ∀ r, Distinct n (k r) t
end Long
end Games

/-! ## The claims -/

/-- **The usual game.** With one type of answers for all labels the game is `Common.prf`. -/
def SamePrf : Prop := ∀ (O L K Y : Type) (RO : O → Type) [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] (E : Env O RO)
  (F : K → L → Y) (D : Prog (O ⊕ L) (Two RO fun _ => Y) Prop), prf E F D = Common.prf E (fun k l => pure (F k l)) D

/-- **One term for each key.** Let the keys in `T` be random functions already. Random functions in place of the other keys in `S` change
the chance of a true result by exactly the sum of the advantages of the solvers for these keys. -/
def EachKey : Prop := ∀ (O L N K : Type) (RO : O → Type) (Y : L → Type) [Fintype K] [Nonempty K] [∀ l, Fintype (Y l)]
  [∀ l, Nonempty (Y l)] [Fintype N] (E : Env O RO) (F : K → (l : L) → Y l) (key : L → N) (T S : Finset N)
  (D : Prog (O ⊕ L) (Two RO Y) Prop), T ⊆ S →
  E.Pr (mixed F key T D) - E.Pr (mixed F key S D) = ∑ a ∈ S \ T, prf E F (toKey F key T S a D)

/-- **The calls of the solver for a key.** It asks its challenge only for labels of its key, and no more often than `D` asks for such
labels. It calls the other oracles no more often than `D`. -/
def KeyCalls : Prop := ∀ (O L N K : Type) (RO : O → Type) (Y : L → Type) [Fintype K] [Nonempty K] [∀ l, Fintype (Y l)]
  [∀ l, Nonempty (Y l)] [Fintype N] (F : K → (l : L) → Y l) (key : L → N) (T S : Finset N) (a : N)
  (D : Prog (O ⊕ L) (Two RO Y) Prop) (n : ℕ),
  (toKey F key T S a D).Calls (Sum.elim (fun _ => false) fun l => key l ≠ a) 0 ∧
  (D.Calls (Sum.elim (fun _ => false) fun l => key l = a) n → (toKey F key T S a D).Calls Sum.isRight n) ∧
  (D.Calls Sum.isLeft n → (toKey F key T S a D).Calls Sum.isLeft n)

/-- **Long streams.** Let `F₀` give a key of a generator at each long label, and let `gen` expand it. At other labels `gen` takes uniform
values to uniform values, as the identity does. For a program that asks at most `n` distinct long labels, the term for the expanded function is
exactly a term for `F₀` and `n` terms for the generator. -/
def LongStreams : Prop := ∀ (O L K : Type) (RO : O → Type) (Y Y₀ : L → Type) [Fintype K] [Nonempty K] [∀ l, Fintype (Y l)]
  [∀ l, Nonempty (Y l)] [∀ l, Fintype (Y₀ l)] [∀ l, Nonempty (Y₀ l)] (E : Env O RO) (F₀ : K → (l : L) → Y₀ l)
  (gen : (l : L) → Y₀ l → Y l) (long : L → Prop) (D : Prog (O ⊕ L) (Two RO Y) Prop) (n : ℕ),
  (∀ l, ¬ long l → expanded gen l = unif (Y l)) → Distinct long n D ∅ →
  prf E (fun k l => gen l (F₀ k l)) D = prf E F₀ (D.via (expanding gen)) + ∑ m ∈ range n, prg gen E (toLabel gen long m D)

/-- **The calls of these solvers.** The solver against `F₀` makes the calls of `D`. The solver for a long label asks its challenge at
most once and for a long label only, and it calls the other oracles no more often than `D`. A program with at most `n` calls for
long labels asks at most `n` distinct ones. -/
def LongCalls : Prop := ∀ (O L : Type) (RO : O → Type) (Y Y₀ : L → Type) [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)]
  [∀ l, Fintype (Y₀ l)] [∀ l, Nonempty (Y₀ l)] (gen : (l : L) → Y₀ l → Y l) (long : L → Prop)
  (D : Prog (O ⊕ L) (Two RO Y) Prop) (m n : ℕ),
  (∀ o : O ⊕ L → Bool, D.Calls o n → (D.via (expanding gen)).Calls o n) ∧
  (toLabel gen long m D).Calls Sum.isRight 1 ∧
  (toLabel gen long m D).Calls (Sum.elim (fun _ => false) fun l => ¬ long l) 0 ∧
  (D.Calls Sum.isLeft n → (toLabel gen long m D).Calls Sum.isLeft n) ∧
  (D.Calls (Sum.elim (fun _ => false) fun l => long l) n → Distinct long n D ∅)

end SeedEngine.Keyed
