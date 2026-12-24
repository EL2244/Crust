import Graupel.Statement.LockMask
import Common.Hops.Statement.Boxes
/-! # Graupel: the lock hides

A coordinator that reports a false value, or asks for a rejected attempt, must learn nothing from the lock. This file
states that as a pair of games over a `Setting`. In the real game the opened symbols carry the mask of `LockMask`. In the
ideal game they carry no mask if the lock opens, and are uniform otherwise. An adversary tells the games apart only by
solving module-LWE modulo 769 with real errors, or by calling the random oracle at a matrix before its commitment hash
is drawn:

  `Pr[real] ≤ Pr[ideal] + 2 (n + cap) cap 2^-380 + Σ_{m<5} Adv(reduction m)`

for `n` oracle calls and at most `cap` attempts. The oracle term is twice that of Lemma 6 in proofs/graupel.md and counts the attempts among
the calls, which costs about one bit. At `n = 2^128` and `cap = 2^60` it is about `2^-191`.

**What the games take as given.** The games are abstract: the adversary stands for the corrupt parties with the rest of
the protocol, and the games hold the five secrets, the matrices and all other oracles. Four facts about the protocol
must hold before the claims speak of it, and none of them is proved in this file:

* the 20 published rows that encrypt the lock secrets under the opening key are already uniform, as ring-LWE under that
  key gives (`Graupel.openingLwe`);
* the errors of the ciphertexts, which depend on the secrets and the matrices, and each party's own share are already
  simulated, so that the adversary may choose the offset at each place; the sum over the honest parties' shares at a
  place is then one draw, in the form that smudging gives it (`Graupel.Statement.Smudging`);
* the 16 candidates are fresh values that the game draws, and not answers of `H`, so `H` has already been reprogrammed
  at the 16 best offsets;
* each attempt gets one lock: the game refuses a second one, and in the protocol this rests on the views, the pads and
  state that is not copied.

Nor is the step from the parties' shares (`Graupel.lockValues`) to the mask proved here (see `LockMask`).

**The setting.** The claims hold for every `Setting` that meets `Setting.Fits`, which asks only that answers be countable,
that a fresh commitment hash be uniform and that the grid be fine enough. A setting may give its other oracles any
distribution and `select` any cost, and `Cost` counts calls alone, so a solver with unbounded work fits some setting at no counted
cost. The setting that Graupel's own choice of the challenge gives, in the clear, is `Graupel.Lock.pick`
(`Graupel.Statement.LockTies`). There each reduction is a reduction in the sense of `Common.Hop.Reduction`, with uniform
private oracles, and its advantage is one against the capped problem `Graupel.lockLwe`. The setting that the bound on
forgery uses is `Graupel.lockSetting`, and `Graupel.Statement.LockUse` ties it to the claims here.

**The problem.** `problem` has no cap on samples and leaves the grid free. The instance that the protocol meets is
`Graupel.lockLwe`: at most `2^60 · 768 · 64` rows, or `2^83.6` scalar samples, on one secret for the life of the key, at
the grid `2^-400`. It is module-LWE at a distribution of its own, not at ML-DSA's: the secret is ternary with 16 of
each polynomial's 256 coefficients fixed at 0, 64 in all, and the errors are real, with a uniform fraction.

**Memory.** For each attempt a reduction draws 17 families of 3,077 matrices, `2^31.7` values modulo 769, and keeps 16 of
them. At `2^60` attempts it holds more than `2^91` values, and its quantum form reads them in superposition. So the five
advantages are those of solvers of that size, whatever the adversary's own work. -/
noncomputable section
namespace Graupel.Lock
open Classical Finset Function Common Common.Hop

/-! ## The problem -/
/-- Module-LWE of rank 4 and degree 256 modulo 769. The secret is ternary on 960 coefficients, and each call returns a
sample with real errors (width 1.5, grid `1 / N`, uniform fraction), or a uniform sample. There is no cap on calls, and the grid is
free. `Graupel.Lock.Capped` ties it at `N = 2 ^ 400` to the capped problem `Graupel.lockLwe`. -/
def problem (N : ℕ) [NeZero N] (real : Bool) : Game Unit (fun _ : Unit => GridSample N) Bool :=
  .on (Z := Empty) (V := Nothing) (fun e => e.elim) (((), ·) <$> sample lockSecret)
    (fun _ g => (·, g) <$> sample (gridSample N real g)) fun b _ => pure b
/-- The advantage of a distinguisher that asks for samples one row at a time. -/
def advantage (N : ℕ) [NeZero N] (D : Prog Unit (fun _ => GridSample N) Bool) : ℝ :=
  |(problem N true).chance (fun _ => D) - (problem N false).chance fun _ => D|
/-- The five secrets of the lock. -/
def secrets : PMF (Fin 5 → LockSecret) := each 5 fun _ => lockSecret

/-! ## What the adversary may do -/
/-- The rest of the protocol, as far as the lock reads it: names of attempts, the other random oracles, the distribution
of a fresh hash value and the commitment hash that it gives, the code that selects the challenge among 16 candidates and
finds `v` and the verdicts, a cap on attempts, and the bits of the grid. Nothing here bounds the law of the other oracles
or the cost of `select`; `Graupel.Lock.pick` is the setting of Graupel's own choice. -/
structure Setting where
  (Attempt Data Value Other : Type) (Ans : Other → Type) (law : (z : Other) → PMF (Ans z)) (fresh : PMF Value)
  (hash : Value → Seed) (select : Data → (Fin 16 → Value) → Prog Other Ans (Option Picked)) (cap bits : ℕ)
variable (S : Setting)
abbrev Setting.N : ℕ := 2 ^ S.bits
/-- Answers are countable, a fresh commitment hash is uniform on 48 bytes, and the grid is at least as fine as `2 ^ -11`.
Nothing else is asked: the other oracles may have any law, and `select` any cost. -/
structure Setting.Fits : Prop where
  (countable : ∀ z, Countable (S.Ans z)) (fresh : S.fresh.map S.hash = unif Seed) (grid : 11 ≤ S.bits)
/-- An attempt with a commitment hash. -/
abbrev Label := S.Attempt × Seed
/-- The point of the random oracle that gives one matrix. -/
abbrev Cell := (_ : Label S) × LockTag
/-- The random oracles of the games: the setting's other oracles, and one cell for each matrix. -/
abbrev Oracle := S.Other ⊕ Cell S
/-- A cell answers a matrix. -/
abbrev Oracle.Ans : Oracle S → Type := Two S.Ans fun _ => LockMatrix
/-- A cell's matrix is uniform. -/
def Oracle.law : (z : Oracle S) → PMF (Oracle.Ans S z) := laws S.law fun _ => unif LockMatrix
/-- A request to open the lock: the reported value `v'`, the width of the remaining noise, and for each of `n` places an
offset, which holds the encoded strings and all that the adversary knows. Offsets and the width are real numbers, so a
reduction samples at arbitrary real centres. -/
structure Request where (v' : Fin P4) (width : ℝ) (n : ℕ) (offset : Fin n → ℝ) (pos : 0 < width) (fits : n ≤ 64 * 256)
def Request.place (q : Request) (π : Fin q.n) : LockPlace := π.castLE q.fits
/-- The adversary calls an oracle, has the challenge of an attempt chosen, or asks for the lock of an attempt. -/
inductive Call | oracle (z : Oracle S) | challenge (τ : S.Attempt) (x : S.Data) | lock (τ : S.Attempt) (q : Request)
abbrev Call.Reply : Call S → Type
  | oracle z => z.Ans S | challenge .. => Option ((Fin 16 → S.Value) × Option Picked) | lock _ q => Option (Fin q.n → Symbol)
def Call.isOracle {S : Setting} : Call S → Bool | oracle _ => true | _ => false

/-! ## The rules that both games and all reductions share -/
/-- An attempt has had no challenge yet, has one with its commitment hash, its choice and data `e`, or is over. -/
inductive Stage (E : Type) | new | ready (c : Seed) (a : Picked) (e : E) | over
/-- How many calls for a challenge were granted, with a choice or with none, and the stage of each attempt. -/
structure Attempts (E : Type) where (count : ℕ) (stage : S.Attempt → Stage E)
/-- No attempt has started. -/
def Attempts.start {S : Setting} {E : Type} : Attempts S E := ⟨0, fun _ => .new⟩
/-- The code in which games and reductions differ. It keeps a state `σ`, and data `E` for each attempt. -/
structure Rules (M : Type → Type _) (σ E : Type) where
  (read : σ → (z : Oracle S) → M (z.Ans S)) (opens : S.Attempt → σ → M ((Fin 16 → S.Value) × σ))
  (select : S.Data → (Fin 16 → S.Value) → M (Option Picked)) (picked : Label S → Picked → σ → M (E × σ))
  (answer : Label S → Picked → E → (q : Request) → σ → M (Fin q.n → Symbol))
/-- An attempt gets one challenge, within the cap, and then one lock. Other calls are refused. The adversary sees the 16
candidates, the choice, `v` and the verdicts. -/
def Rules.serve {S : Setting} {M : Type → Type _} [Monad M] {σ E : Type} (C : Rules S M σ E) :
    (x : Call S) → Attempts S E × σ → M (x.Reply × Attempts S E × σ)
  | .oracle z, s => (·, s) <$> C.read s.2 z
  | .challenge τ x, (t, s) => match t.stage τ with
    | .new => if t.count < S.cap then C.opens τ s >>= fun w => C.select x w.1 >>= fun
        | none => pure (some (w.1, none), ⟨t.count + 1, update t.stage τ .over⟩, w.2)
        | some a => (fun e => (some (w.1, some a), ⟨t.count + 1, update t.stage τ (.ready (S.hash (w.1 a.pick)) a e.1)⟩,
            e.2)) <$> C.picked (τ, S.hash (w.1 a.pick)) a w.2
      else pure (none, t, s)
    | _ => pure (none, t, s)
  | .lock τ q, (t, s) => match t.stage τ with
    | .ready c a e => (fun y => (some y, ⟨t.count, update t.stage τ .over⟩, s)) <$> C.answer (τ, c) a e q s
    | _ => pure (none, t, s)
/-- The 16 candidates. -/
def values : PMF (Fin 16 → S.Value) := each 16 fun _ => S.fresh
/-- The opened symbols under the mask `M`: mask plus offset plus noise at each place. -/
def masked (q : Request) (M : LockPlace → ℝ) : PMF (Fin q.n → Symbol) :=
  each q.n fun π => (noisyReal S.N q.width (M (q.place π) + q.offset π)).map Int.cast

/-! ## The two games -/
abbrev GameCode := Prog (Oracle S) (Oracle.Ans S)
/-- A game from its first state and its answer to a request. The adversary's output is the verdict. -/
def game {σ : Type} (start : PMF σ) (answer : Label S → Picked → (q : Request) → σ → GameCode S (Fin q.n → Symbol)) :
    Game Unit (Call.Reply S) Bool :=
  .on (Oracle.law S) ((fun s => ((), .start, s)) <$> sample start) (Rules.serve (E := Unit)
    { read _ := call, opens _ s := (·, s) <$> sample (values S),
      select x w := (S.select x w).via fun z => call (Sum.inl z),
      picked _ _ s := pure ((), s), answer k a _ := answer k a }) fun b _ => pure b
/-- The real game draws the secrets and reads the five matrices that `v'` names. -/
def real (law : PMF (Fin 5 → LockSecret) := secrets) : Game Unit (Call.Reply S) Bool := game S law fun k a q g => do
  let B ← each 5 fun j => call (Sum.inr ⟨k, lockTag j q.v'⟩)
  sample (masked S q (mask B g (a.delta q.v') (a.rejected q.v')))
/-- The ideal game has no secrets. It shows no mask if the lock opens, and uniform symbols otherwise. -/
def ideal : Game Unit (Call.Reply S) Bool := game S (pure ()) fun _ a q _ =>
  sample (if a.delta q.v' = 0 ∧ a.rejected q.v' = 0 then masked S q 0 else unif _)

/-! ## The reductions -/
/-- The matrices that a reduction has programmed, by attempt and commitment hash. -/
abbrev Written := Label S → Option Family
def Written.put {S : Setting} (T : Written S) (k : Fin 16 → Label S) (o : Fin 16 → Family) : Written S :=
  (List.finRange 16).foldl (fun T j => update T (k j) (some (o j))) T
/-- A reduction asks for samples, and keeps the oracles as its own. -/
abbrev ReductionCode := Prog (Unit ⊕ Oracle S) (Two (fun _ => GridSample S.N) (Oracle.Ans S))
/-- A call at a matrix that the reduction has programmed gets that matrix at once. Other calls go to the oracles. -/
def readCell (T : Written S) : (z : Oracle S) → ReductionCode S (z.Ans S)
  | .inl z => call (Sum.inr (Sum.inl z))
  | .inr c => (T c.1).elim (call (Sum.inr (Sum.inr c))) fun F => pure (F c.2)
/-- A filler at matrices that hold no sample. No step reads it. -/
def blank (N : ℕ) [NeZero N] : LockTag → Fin 64 → GridSample N := 0
/-- How the reduction for `g_m` answers a request, where `g` is 0 at `m` and `kept` holds the planted samples. If a secret
of an earlier turn leads, the symbols are uniform. If `g_m` leads, the sample stands for its term and the real error.
Otherwise `g_m` vanishes. -/
def planted (m : Fin 5) (a : Picked) (F : Family) (kept : LockTag → Fin 64 → GridSample S.N) (q : Request)
    (g : Fin 5 → LockSecret) : PMF (Fin q.n → Symbol) :=
  let d := a.delta q.v'; let r := a.rejected q.v'; let M := mask (fun j => F (lockTag j q.v')) g d r
  if ∃ k ∈ lead d r, turn k < turn m then unif _
  else if lead d r = some m then each q.n fun π => let x := q.place π; let y := kept (lockTag m q.v') x.divNat
    noisyMod q.width (M x + q.offset π + (gridPoint (y.2.1 x.modNat) + (y.2.2 x.modNat).val) / P)
  else masked S q M
/-- When a challenge is chosen, the reduction programs fresh matrices for all 16 candidates. For the chosen one it
programs them again, with its samples planted. -/
def planting (m : Fin 5) :
    Rules S (ReductionCode S) ((Fin 5 → LockSecret) × Written S) (Family × (LockTag → Fin 64 → GridSample S.N)) where
  read s := readCell S s.2
  opens τ s := do
    let w ← sample (values S); let o ← sample (unif (Fin 16 → Family))
    pure (w, s.1, s.2.put (fun j => (τ, S.hash (w j))) o)
  select x w := (S.select x w).via fun z => call (Sum.inr (Sum.inl z))
  picked k a s := do
    let rows ← each (plantCount m) fun _ => each 64 fun _ => call (Sum.inl ())
    let F := plant m a.v (← sample (unif Family)) fun e r => (rows e r).1
    pure ((F, extend (plantTag m a.v) rows (blank S.N)), s.1, update s.2 k (some F))
  answer _ a e q s := sample (planted S m a e.1 e.2 q s.1)
/-- The reduction for `g_m` draws the other four secrets and runs the adversary once. -/
def reduction (m : Fin 5) : Layer Unit (Call.Reply S) Bool Unit (fun _ : Unit => GridSample S.N) Bool where
  σ := Attempts S (Family × (LockTag → Fin 64 → GridSample S.N)) × (Fin 5 → LockSecret) × Written S
  Z := Oracle S
  V := Oracle.Ans S
  ν := Oracle.law S
  first _ := (fun g => ((), .start, update g m 0, fun _ => none)) <$> sample secrets
  host := (planting S m).serve
  last b _ := pure b

/-! ## Claims -/
/-- A fixed commitment hash is among 16 fresh ones with probability at most `2 ^ -380`. -/
def mass : ℝ := 16 / 2 ^ 384
/-- The sum of the five reductions' advantages. -/
def advantages (A : Caller (Call.Reply S)) : ℝ := ∑ m, advantage S.N ((reduction S m).run A ())
/-- The lock hides from a classical adversary with `n` oracle calls. -/
def Hides : Prop := ∀ S : Setting, S.Fits → ∀ A (n : ℕ), Law.Calls Call.isOracle (A ()) n →
  (real S).chance A ≤ (ideal S).chance A + 2 * ((n + S.cap) * S.cap * mass) + advantages S A
/-- The lock hides from a quantum adversary with `n` quantum calls in `d` layers and `h` classical calls.
`Near a b x e` says `√a ≤ √(b + e) + x`. The reductions behind `advantages` hold more than `2 ^ 91` values and read them
in superposition (see `Cost`). -/
def HidesQuantum : Prop := ∀ S : Setting, S.Fits →
  ∀ (A : Quantum.Attacker Unit (Call S) (Call.Reply S) Bool) (n d h : ℕ),
  A.Caps Call.isOracle 1 n d h → let e := (n + h + S.cap) * S.cap * mass
  Near ((real S).chance A.shadow) ((ideal S).chance A.shadow) (2 * √e) (2 * e + advantages S A.shadow)
/-- Both are cases of one bound, for an adversary whose gains from oracle calls `v` bounds. -/
def HidesWithin : Prop := ∀ S : Setting, S.Fits → ∀ A (v : Gains), v.Bounds Call.isOracle A →
  let x := v.freshX 1 S.cap S.cap mass; let e := v.freshE 1 S.cap S.cap mass
  0 ≤ x → 0 ≤ e → Near ((real S).chance A) ((ideal S).chance A) (2 * x) (2 * e + advantages S A)
/-- Each game forwards an oracle call unchanged, and the ideal game reads no matrix in its own steps. -/
def Forwards : Prop := ∀ S : Setting, (∀ z s, (real S).host (.oracle z) s = .ask (.inr z) fun o => .ret (o, s)) ∧
  (∀ z s, (ideal S).host (.oracle z) s = .ask (.inr z) fun o => .ret (o, s)) ∧
  (ideal S).Steps Call.isOracle (onSide (· matches .inr _)) (fun _ => True) 0
/-- At most 16 families are programmed for each attempt. -/
def Few {E σ : Type} (s : Attempts S E × σ × Written S) : Prop :=
  {k | s.2.2 k ≠ none}.encard ≤ (16 * s.1.count : ℕ) ∧ s.1.count ≤ S.cap
/-- A reduction's answer to an oracle call, read from its programmed matrices. It answers no other call here. -/
def answering (T : Written S) : (x : Call S) → ReductionCode S x.Reply
  | .oracle z => readCell S T z | .challenge .. | .lock .. => pure none
/-- The cost of a reduction. It answers an oracle call from its programmed matrices or by one call, a step makes no more
calls than `select` does, and it asks for 64 samples for each plant and attempt: under `2 ^ 83.6` scalars at `2 ^ 60`
attempts. Only calls are counted. The reduction's work and memory are not: for each attempt it draws 17 families of
3,077 matrices and keeps 16, more than `2 ^ 91` values at `2 ^ 60` attempts (`Graupel.Lock.Sizes`), and a quantum run
reads them in superposition. -/
def Cost : Prop := (∀ (S : Setting) m,
  (reduction S m).Reads Call.isOracle (fun _ => false) (·.2.2) (answering S) (fun _ => 1) ∧
  (∀ w, (∀ x y, Law.Calls (fun _ => true) (S.select x y) w) →
    (reduction S m).Steps Call.isOracle (Sum.elim (fun _ => false) fun _ => true) (Few S) w) ∧
  ∀ A, Sends (fun _ => false) ((reduction S m).run A) (S.cap * (plantCount m * 64))) ∧
  (∀ m, plantCount m ≤ 768) ∧ (2 ^ 60 * (768 * 64) * 256 : ℝ) ≤ 2 ^ (83.6 : ℝ) ∧ mass = 1 / 2 ^ 380
/-- A secret is ternary on 960 coefficients and 0 on the others. -/
def Support : Prop := #{i : Fin (4 * 256) | i.val % 256 < 240} = 960 ∧
  (∀ g ∈ lockSecret.support, ∀ i, 240 ≤ i.val % 256 → g i = 0) ∧
  ∀ i : Fin (4 * 256), i.val % 256 < 240 → lockSecret.map (· i) = ternary
/-- The claims on hiding, forwarding, cost and support. `Steps`, `Forced`, `IsMlwe` and `ErrorIsGaussian` are stated
apart. -/
def Claims : Prop := HidesWithin ∧ Hides ∧ HidesQuantum ∧ Forwards ∧ Cost ∧ Support

/-! ## The problem in integer form -/
/-- The distribution `χ` of the real error `f + k`, in units of `1 / N`. -/
def errorLaw (N : ℕ) [NeZero N] : PMF ℤ := (realError N).map fun w => N * w.2 + w.1.val
/-- Module-LWE with real errors: `(a, a g + e mod P)` with `e` from `χ` on the grid `1 / N`, written in units of `1 / N`
modulo `N P`, or a uniform pair. -/
def mlweSample (N : ℕ) [NeZero N] (χ : PMF ℤ) (real : Bool) (g : LockSecret) :
    PMF (LockRow ZP × (Fin 256 → ZMod (N * P))) :=
  if real then (unif (LockRow ZP)).bind fun a => (each 256 fun _ => χ).map fun e =>
    (a, fun i => N * (lockDot a (fun k => (g k : ZP)) i).val + e i)
  else unif _
/-- Joins the integer part `b` and the fraction `r / N` of a sample. -/
def join (N : ℕ) (y : GridSample N) : LockRow ZP × (Fin 256 → ZMod (N * P)) :=
  (y.1, fun i => N * (y.2.2 i).val + (y.2.1 i).val)
/-- The samples of `problem` are those of module-LWE with the error `χ`, under a one-to-one change of format. Both sides
are defined in this file, not by `Common.Hardness`. The secret is ternary with 64 coefficients fixed at 0, and
`X ^ 256 + 1` splits into 128 quadratic factors modulo 769 (by hand: 769 has order 2 modulo 512), so this is not a
usual instance of module-LWE. -/
def IsMlwe : Prop := ∀ (N : ℕ) [NeZero N], Bijective (join N) ∧
  ∀ real g, (gridSample N real g).map (join N) = mlweSample N (errorLaw N) real g
/-- At each point `χ` is within the factor `1 + 2 ^ -61` of the discrete Gaussian of width 1.5 on the grid. This ratio
is for one value. Over the `2 ^ 83.6` scalar samples of `Cost` it compounds past `2 ^ 6291456`
(`Graupel.Lock.RatioPerValue`), so it does not turn the problem into one with Gaussian errors: the assumption is on `χ`
itself. -/
def ErrorIsGaussian : Prop := ∀ (N : ℕ) [NeZero N],
  RatioLe (1 + 1 / 2 ^ 61) (errorLaw N) (gauss (1.5 * N)) ∧ RatioLe (1 + 1 / 2 ^ 61) (gauss (1.5 * N)) (errorLaw N)
end Graupel.Lock
