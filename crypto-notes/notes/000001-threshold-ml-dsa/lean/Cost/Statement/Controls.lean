import Cost.Statement.Terms
import Cost.Statement.Ladder
/-! # Controls: why costs are needed, and what the machine refuses

A definition of cost is only as good as the cheats that it stops. Each claim here names one way to do much work for few
steps, and says that it fails. The first claim shows what goes wrong with no cost at all. -/
noncomputable section
namespace Cost.Controls
open Classical Common Val Circuit Shape
open Data (code)

/-- **A bound with an unbounded reduction is empty.** A program that makes no call breaks ML-DSA-65's MLWE in every world: it
tests whether the vector is the image of any short secret. -/
def Unbounded : Prop := ∀ W : World, ∃ D : W.Distinguisher (Vec 6 Fq),
  (∀ a t, (D a t).Calls (fun _ => true) 0) ∧ 1 - 1 / 2 ^ 26000 ≤ W.mlwe65 D

/-! ## The step machine -/
/-- **No free advice.** Few programs are short, so some table of `N` bits has no program of under `N / 5` symbols, whatever
its running time. -/
def Advice : Prop := (∀ s, Finite {M : Reduction // M.size ≤ s} ∧ Nat.card {M : Reduction // M.size ≤ s} ≤ 2 ^ (20 * s)) ∧
  ∀ (E : Library) g (N s : ℕ), 5 * s < N → ∃ f : Fin N → Bool, ∀ c : Code, c.size ≤ s → ¬ Mostly E g c f
/-- **No free calls.** On each path the calls are at most the steps. -/
def Calls : Prop := ∀ E : Library, E.Fair → ∀ c v, Tally (fun r j => j ≤ r.2) (run E c v) 0
/-- **No free search of an oracle.** To decide whether an oracle is true at one of `N` points takes `N` steps, and `n` steps
find a marked point with mean probability at most `(n + 1)/N`. Plain search meets the first premise in about `N log N` steps. -/
def OracleSearch : Prop := (∀ E : Library, E.Fair → ∀ c v (N : ℕ) t, let blank := fixed (answers (fun _ : Fin N => false) t) (run E c v)
    ((∀ g : Fin N → Bool, ∀ r ∈ (fixed (answers g t) (run E c v)).support, r.1 = num 1 ↔ ∃ i, g i) →
      ∀ r ∈ blank.support, N ≤ r.2) ∧
    ∀ n : ℕ, (∀ r ∈ blank.support, r.2 ≤ n) →
      ∑ i : Fin N, (fixed (answers (fun j => j = i) t) (run E c v)).toOuterMeasure {r | r.1 = num i} ≤ n + 1) ∧
  ∃ c, ∀ (E : Library) (N : ℕ) t (g : Fin N → Bool),
    ∀ r ∈ (fixed (answers g t) (run E c (pair (num N) (pair (num 0) (num 0))))).support,
      (r.1 = num 1 ↔ ∃ i, g i) ∧ r.2 ≤ N * (3 * N.size + 17) + 3
/-- **No free search of memory.** With the library of the ladder theorems, code that decides whether one of `N` bits in its
input is set takes `(N - 1)/2` steps, with draws and calls too. -/
def HeldSearch : Prop := ∀ (O : Ladder.Oracles) (c : Code), c.NoBox → ∀ (N : ℕ) (G : Val ⊕ ℕ × Val → Val),
  (∀ g : Fin N → Bool, ∀ r ∈ (fixed G (run O.library c (code g))).support, r.1 = num 0 ↔ ¬ ∃ i, g i) →
  ∀ r ∈ (fixed G (run O.library c (code fun _ : Fin N => false))).support, N ≤ 2 * r.2 + 1
section
variable {Q' : Type} (R' : Q' → Type) [Data Q'] [∀ x, Data (R' x)] (E : Library) (ρ : ℕ)
/-- A loop whose body never stops it takes more steps than its count. -/
def LoopAt : Prop := ∀ b v, (∀ s, Gives R' E ρ b s (·.fst ≠ num 0)) → Ends R' E ρ (fun r _ => v.fst.rounds < r.2) (run E (.loop b) v) 0
/-- A reduction pays for its input. If it begins with a search over all values of `s₁` and none passes, it takes more than
`9^1280` steps. -/
def StartAt : Prop := ∀ (I Q α I' α' : Type) (R : Q → Type) [Data I] [Nonempty I] [Data Q] [∀ x, Data (R x)]
  [∀ x, Nonempty (R x)] [Data α] [Data I'] [Data α'] (M : Reduction) o (A : I → Prog Q R α) b ι T ok,
  M.Costs I' α' R' E o ρ b A ι T ok → (∀ x, ∃ r : R' x, (code r).size ≤ ρ) → ∀ i : I', (code i).size ≤ ι →
    (code i).size ≤ T ∧ ∀ test rest, M.first = .comp rest (exhaust (9 ^ 1280) test) →
      (∀ j, Gives R' E ρ test (pair (code i) (num j)) (· = num 0)) → 9 ^ 1280 < T
/-- A call that is no code of a query meets no bound on cost. -/
def JunkAt : Prop := ∀ v u n P, ¬ Codes Q' v → ¬ Pays R' E ρ .ask v u n P
/-- The shape that the layout gives holds each result of a run, and what is read of the result follows from what the circuit
reads and pays for. -/
def SoundAt : Prop := ∀ L : Lent, L.Fits R' E ρ →
  (∀ a g c t v, ∀ z ∈ lay L a g c t, t.Holds v → Gives R' E ρ c v (fun _ => True) → Gives R' E ρ c v z.out.Holds) ∧
  (L.Full → Follows L R' E ρ)
end
/-- The claim `P` holds for all calls below, libraries and bounds on replies. -/
def Always (P : ∀ {Q' : Type} (R' : Q' → Type) [Data Q'] [∀ x, Data (R' x)], Library → ℕ → Prop) : Prop :=
  ∀ (Q' : Type) (R' : Q' → Type) [Data Q'] [∀ x, Data (R' x)] E ρ, P R' E ρ
/-- **No free loops, no free input, no junk calls.** -/
def Loops : Prop := Always LoopAt ∧ Always StartAt ∧ Always fun R' _ _ => JunkAt R'
/-- **No free big numbers.** Numbers grow by at most one bit a step, so repeated squaring is paid by the bit. -/
def Growth : Prop := ∀ (E : Library) (c : Code), c.Still → ∀ v, ∃ w m, run E c v = pure (w, m) ∧ w.wide ≤ v.wide + m
/-- **No free copies.** A tree of `2^k` cells that shares its parts is made in `4 k + 1` steps, and a call, a key or a
comparison pays for all its cells. -/
def Sharing : Prop := ∀ (E : Library) (v t : Val) (k j : ℕ), ∃ w, run E (doubled k) v = pure (w, 4 * k + 1) ∧
  (∃ m, 2 ^ k ≤ m ∧ run E .ask w = .ask (.inl w) fun r => .ret (r, m)) ∧
  (∃ m, 2 ^ k ≤ m ∧ run E (.keep j) w = .ask (.inr (j, w)) fun r => .ret (r, m)) ∧
  2 ^ k ≤ (Op.run .eq w t).2 ∧ 2 ^ k ≤ (Op.run .get t w).2 ∧ 2 ^ k ≤ (Op.run .put t (pair w t)).2
/-- **No hidden channel in the codes.** Instances, forgeries and solutions have one-to-one codes, the code of an instance lists
its coefficients and nothing else, and the library of the ladder theorems makes no call. -/
def Codes : Prop := Function.Injective (code : Ladder.Instance → Val) ∧ Function.Injective (code : Bytes × Sig → Val) ∧
  Function.Injective (code : World.Target → Val) ∧ Function.Injective (code : Prop → Val) ∧
  (∀ (A : Mat) (t : Vec 6 Fq), code (A, t) = pair (code (List.ofFn fun i => List.ofFn fun j => List.ofFn fun k => (A i j k).val))
    (code (List.ofFn fun i => (t i).val))) ∧ ∀ O : Ladder.Oracles, O.library.Fair

/-! ## The circuit count -/
/-- **The layout is sound.** -/
def Sound : Prop := Always SoundAt
/-- **What is no circuit.** Loops, draws, subroutines and hosts are refused. A write gives a classical value. Only a marked
table is read at a key in wires, and only at a key of at most 32,768 bits. -/
def Refused : Prop := ∀ (L : Lent) (a g : ℕ) (t y u : Shape) (T : Val),
  (∀ b c j, lay L a g (.loop b) t = none ∧ lay L a g (.draw j) t = none ∧ lay L a g (.box j) t = none ∧
    lay L a g (.serve b c) t = none) ∧
  (∀ x ∈ lay L a g (.op .put) t, ∃ v, x.out = known v) ∧ (y.value = none → lay L a g (.op .get) (node (known T) y) = none ∧
    (keyBits < y.size → lay L a g (.op .get) (node (table T u) y) = none))
/-- **What a circuit pays.** A call pays its input, its fee and its permutations. A read pays key, answer and two addresses,
times the bits of an address. A test of equality pays both sides, an operation on classical values pays its steps, a test in wires pays both
branches, and a change of state pays a slot for each cell that differs. -/
def Paid : Prop := ∀ (L : Lent) (a g : ℕ) (t x y u : Shape) (d : Need) (T : Val), d ≠ .none →
  (∀ j, ∀ z ∈ called L g j t, z.out.value = none →
    t.whole + L.fee j t z.out d + g * ((t.size - 1) / 1088 + max 1 (L.squeeze j t z.out d)) ≤ (z.back d).1) ∧
  (y.value = none → u.value = none → ∀ z ∈ lay L a g (.op .get) (node (table T u) y), (y.whole + u.reads d + 2 * a) * a ≤ (z.back d).1) ∧
  (y.value = none → 1 < d.cut 2 → ∀ z ∈ lay L a g (.op .eq) (node x y), x.whole + y.whole ≤ (z.back d).1) ∧
  (∀ o p p', t.left.value = some p → t.right.value = some p' → ∀ z ∈ lay L a g (.op o) t, (o.run p p').2 < z.pre) ∧
  (∀ b c c' w, ∀ k ∈ lay L a g b t, k.out = cell w x y → ∀ z ∈ lay L a g (.ite b c c') t, z.out.value = none →
    ∃ z₁ ∈ lay L a g c t, ∃ z₂ ∈ lay L a g c' t,
      z₁.pre + (z₁.back (z.out.trim d)).1 + (z₂.pre + (z₂.back (z.out.trim d)).1) < z.pre + (z.back d).1) ∧
  ∀ κ s s' n (C : Finset Val), (∀ k ∈ C, k.size ≤ κ ∧ s.get k.path ≠ s'.get k.path) → (table T u).Writes κ s s' n →
    ∑ k ∈ C, (2 * k.size + u.whole) ≤ n

/-! ## What a theorem over the machine must fix -/
/-- **Four duties of a claim.** The definitions of cost leave some parameters to each theorem, and a careless choice makes it
empty. With a free library one step computes any function. With a bound of 0 bits on replies any code fits any budget after
one call. With addresses of 0 bits a table is read for nothing. With a shape that holds no real query, a routine with a loop
passes as a circuit. So a reader checks the library, the bounds on inputs and replies, the numbers `a` and `g`, and the
shapes. The ladder theorems fix a library of coin flips, bounds that all codes meet, and hold for each `a`, `g` and length. -/
def Duties : Prop :=
  (∀ f : Val → Val, ∃ E : Library, ∀ v, Pays (fun _ : ℕ => ℕ) E 0 (.box 0) v 0 1 fun r _ => r = f v) ∧
  (∀ (E : Library) (c : Code), Pays (fun _ : ℕ => ℕ) E 0 (.comp c .ask) (num 5) 0 0 fun _ _ => False) ∧
  (∀ T u L g, ∃ x ∈ lay L 0 g (.op .get) (node (table T u) (bits 16)), ∀ d, x.pre + (x.back d).1 ≤ 4) ∧
  (∀ L a g, Wired L a g ⟨.id, .ite .fst (.loop .id) .id, .id, .id⟩ (known (num 0)) (known (num 0)) (fun _ => 10) (num 0)) ∧
  (∀ i : Ladder.Instance, (code i).size ≤ 2 ^ 18) ∧ ∀ (O : Ladder.Oracles) x (r : O.R x), (code r).size ≤ O.ρ
end Cost.Controls
