import Common.Dist
import Common.Layer
/-! # A challenge in two steps is one oracle

FIPS 204 hashes twice with one function: `y = head(H(x))` and `c = ball(H(y))`. The published SelfTargetMSIS problem (ePrint 2017/916, section 4.5.1) uses one oracle
`H'` from `x` to challenges. The reduction here answers quantum queries to `H` so that `c = H'(x)`. It holds a keyed
permutation `π` of the short strings, gives `y` the challenge `label(π y)`, and answers `x` by `π⁻¹` of a string whose label is `H'(x)`.
The proof needs a uniform `π`, so the bound has a term for telling the keyed family from it by quantum queries both ways. -/
noncomputable section
namespace Quantum
open Classical Common Function
/-- The short strings `Y` among the inputs `X`, the names in `M` of the long inputs, the split of an answer in `O` into a short
string and a rest, the map to challenges in `C`, and a labelling of short strings by challenges. -/
structure TwoStep (X Y U O M C : Type) where
  (short : Y → X) (name : X → Option M) (split : O ≃ Y × U) (ball : O → C) (label : Y → C)
namespace TwoStep
variable {X Y U O M C I α : Type} [Fintype Y] [Nonempty Y] [Fintype O] [Nonempty O] (T : TwoStep X Y U O M C)
def head (o : O) : Y := (T.split o).1
/-- The private cells: a uniform answer, or one that is uniform among those with the challenge or the label `c`. A cell whose
`c` is no label is never read, and `given` makes it uniform. -/
def cell : X × Option C → PMF O
  | (_, none) => unif O
  | (x, some c) => given (unif O) fun o => if x ∈ Set.range T.short then T.ball o = c ∧ c ∈ Set.range T.label else T.label (T.head o) = c
/-- The answer at `x`, from at most one call of `H'` and one private cell. -/
def answer (π : Equiv.Perm Y) (x : X) : Prog (M ⊕ X × Option C) (Two (fun _ => C) fun _ => O) O :=
  match T.name x with
  | some m => .ask (.inl m) fun c => .ask (.inr (x, some c)) fun o => .ret (T.split.symm (π.symm (T.head o), (T.split o).2))
  | none => .ask (.inr (x, if x ∈ Set.range T.short then some (T.label (π (invFun T.short x))) else none)) .ret
variable (point : α → X)
/-- The adversary's output, with the challenge of the input that the output names. -/
def close (π : Equiv.Perm Y) (a : α) : Prog (M ⊕ X × Option C) (Two (fun _ => C) fun _ => O) (α × C) := do
  let o ← T.answer π (point a); let o' ← T.answer π (T.short (T.head o)); pure (a, T.ball o')
/-- The reduction, with the permutation `E k` under a uniform key `k`. -/
def merge {K : Type} [Fintype K] [Nonempty K] (E : K → Equiv.Perm Y) :
    Layer I (fun _ : X => O) α I (fun _ : M => C) (α × C) where
  σ := K
  Z := X × Option C
  V _ := O
  ν := T.cell
  first i := (i, ·) <$> sample (unif K)
  host x k := (·, k) <$> T.answer (E k) x
  last a k := T.close point (E k) a
variable (ω : PMF I) (good : I → α → C → Prop)
/-- The output names a long input, and is good for its challenge under two calls of `H`. -/
def verdict (a : α) (i : I) : Prog X (fun _ => O) Prop := do
  let o ← call (point a); let o' ← call (T.short (T.head o))
  pure ((T.name (point a)).isSome ∧ good i a (T.ball o'))
/-- The game with two calls. -/
def two (A : I → Prog X (fun _ => O) α) : ℝ := (Env.random fun _ => unif O).Pr do
  let i ← sample ω; T.verdict point good (← A i) i
/-- The game with one oracle, whose values have the distribution `κ`. -/
def one (κ : PMF C) (B : I → Prog M (fun _ => C) (α × C)) : ℝ := (Env.random fun _ => κ).Pr do
  let i ← sample ω; let (a, c) ← B i
  match T.name (point a) with
  | some m => pure (good i a c ∧ (← call m) = c)
  | none => pure False
/-- `answer`, with the permutation and its inverse as oracles. -/
def asks (x : X) : Prog ((Y ⊕ Y) ⊕ M ⊕ X × Option C) (Two (fun _ => Y) (Two (fun _ => C) fun _ => O)) O :=
  match T.name x with
  | some m => .ask (.inr (.inl m)) fun c => .ask (.inr (.inr (x, some c))) fun o => .ask (.inl (.inr (T.head o))) fun y =>
      .ret (T.split.symm (y, (T.split o).2))
  | none => if x ∈ Set.range T.short then .ask (.inl (.inl (invFun T.short x))) fun y =>
      .ask (.inr (.inr (x, some (T.label y)))) .ret else .ask (.inr (.inr (x, none))) .ret
/-- The distinguisher against the permutation. It plays the game with two calls on these answers, and keeps `H'` itself. -/
def teller (κ : PMF C) : Layer I (fun _ : X => O) α Unit (fun _ : Y ⊕ Y => Y) Prop where
  σ := I
  Z := M ⊕ X × Option C
  V := Two (fun _ => C) fun _ => O
  ν | .inl _ => κ | .inr z => T.cell z
  first _ := (fun i => (i, i)) <$> sample ω
  host x i := (·, i) <$> T.asks x
  last a i := (T.verdict point good a i).via T.asks
/-- The advantage of `D` in telling `E k` from a uniform permutation, by calls of the permutation and of its inverse. -/
def sprp {K : Type} [Fintype K] [Nonempty K] (E : K → Equiv.Perm Y) (D : Prog (Y ⊕ Y) (fun _ => Y) Prop) : ℝ :=
  let f (π : Equiv.Perm Y) := (Env.fixed (R := fun _ => Y) (Sum.elim π π.symm)).Pr D
  |(∑ k, f (E k)) / Fintype.card K - (∑ π, f π) / Fintype.card (Equiv.Perm Y)|
/-- Short strings and names are one to one, and no short string has a name. -/
structure Apart : Prop where
  short : Injective T.short
  name : ∀ x x' m, T.name x = some m → T.name x' = some m → x = x'
  none : ∀ y, T.name (T.short y) = none
/-- `κ` is near the challenge of a uniform answer, up to a foreign share `ε`, and near the label of a uniform short string, up
to a share `δ` either way. -/
structure Near (κ : PMF C) (ε δ : ℝ) : Prop where
  (ε0 : 0 ≤ ε) (ε1 : ε < 1) (δ0 : 0 ≤ δ)
  ball : ∀ c, (1 - ε) * (κ c).toReal ≤ ((unif O).map T.ball c).toReal
  label : ∀ c, let k := ((unif Y).map T.label c).toReal; |k - (κ c).toReal| ≤ δ * min k (κ c).toReal
end TwoStep
end Quantum
