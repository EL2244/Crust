import SeedEngine.Specified.Statement.Whole
import SeedEngine.Specified.Statement.Strings

/-! # The engine as specified: the price of a cipher in counter mode

The remark *Long streams* and section 9 of `proofs/seed-engine.md` price AES in counter mode by the square of the blocks on which values depend, once for
each batch, use and hidden seed. `Form.squares` counts each start of each party, the longest stream for each use, and all spare blocks. The claims of
this file come closer to that price in three points.

1. The price counts the names that honest parties take, and the distinct labels of other steps under a hidden seed. For this the solvers keep a
   table of the answers of `H'`, so that one input gives one name.
2. Each use has a cap of its own on its blocks.
3. A *rule* says which blocks of a stream are read, and it may ask for a spare block only after a refusal. A solver against the cipher asks its
   challenge for these blocks and puts a fixed block at all other places. The price takes the square at the cap, and adds the chance that a uniform
   stream needs more blocks. In this file and the next the word always means such a `Probe`.

Here the rule of a use serves all programs of the profile, so it asks for each block that any of them reads. Positions move with the size of a batch. In `Statement.CipherSized`
each program has rules of its own.

**The figures for AES in `proofs/seed-engine.md` stay computed.** The claims give a price for any form of streams, and `BlockFigures` is arithmetic at lengths
from the cost scripts. No setting with the
lengths of a figure is shown. The instances at size hold programs of a link alone on a toy KEM, with one hidden seed where each figure prices two, and with far shorter streams.
`Witness.CipherLimits` checks the prices in the first three points below.

**Not covered.**
* *A fourth part.* A reading gives a value for each entry of the table of streams, also for entries that a seed does not serve. With the three labels of the specification their blocks count
  in the cap. The window at 42 attempts then has about 134,400, 200,100 and 1,000 blocks and costs between `2⁻⁹³` and `2⁻⁹²`, and first batches of Nunatak pass `2⁻⁹²` and `2⁻⁸⁸`. Local tests would keep
  `2⁻⁸⁹` by use, by a count that no row states. The lengths in all rows count served entries only. So the figures are instances at best for one layout and with
  a fourth part, which is not long and gives all other entries under a label of `F₀` that the
  specification lacks. No premise limits this part, and with all entries in it the price is zero. No claim says that a run ignores these entries.
* *The seed that reads most.* The bound for a name must hold for each seed, and `code/calc/variants/seed_engine_costs.py` and
  `code/calc/variants/seed_plain_costs.py` take the mean over the seeds of a party. At the seed that reads most, by a count that these scripts do not print,
  first batches of
  Nunatak have about 279,400 and 1,088,500 blocks, over the rows 259,000 and 1,006,000, and as one stream they pass `2⁻⁹²` and `2⁻⁸⁸`. Local tests with the binary top have about 614,900, over the
  row 565,000. `SeedFigures` in the next file has rows by use at this seed, which keep these figures. The row with the hash left alone has no count at this
  seed, and 1% more blocks break it as one stream.
* *A coordinator that cheats.* No figure over many batches covers it. It can make each batch fail, so that each name brings new items only. At the cap of `2⁶⁴` names the price then passes `2⁻³⁰`
  for the window, `2⁻²⁹` for Nunatak at 32 attempts and `2⁻²⁵` at 128. At the lengths of the rows it stays under `2⁻²⁹`, `2⁻²⁸` and `2⁻²⁴`. A name counts when a
  party takes its request, where `proofs/seed-engine.md` counts it at Join. A coordinator that gives each party a request of its own raises the count to
  one name for each start.
* *Other steps.* The rule for a label of another step depends on the label alone, so it covers all that any caller reads there. No figure prices these labels. Their number `o` has no cap of its
  own, and it adds `parts · o` terms for the cipher. In the instances a seed has one long label of another step, with no name in it and no spare block in its rule. A step that reads residues as the
  specification says does not meet `Heeds` there. So the uses `release`, `runmask` and `runblind` have no instance and no figure.
* *The work of solvers.* A rule limits the calls of the challenge only. Each solver still draws or enciphers each other label and each known seed at full length, which in the instance is up to
  `2^45.5` calls of the cipher for a step that reads (*Terms and work* in `Statement.Whole`). A search for a key at this work gives about `2⁻²⁵` for the `3 · 2⁶⁴` terms at the `2¹²⁰` reads of the
  instance. This lies above its price of `2⁻³⁵`, and falls under it only below `2¹¹⁰` reads. These numbers are by hand. Only calls are counted, and not the table of answers or the work of a rule.
* Only the length of a stream with all spare blocks bounds the calls of a solver against the cipher on all paths. `CapKept` bounds the chance that one rule passes its cap under a
  uniform permutation. No claim joins it to a solver or bounds this chance under the cipher.
* The figures count tags among the three streams. They are for words and strings modulo `q`.
* Spare blocks add under 1% from 120,000 blocks on only, and 16 bits serve a value modulo 1021 from 8,192 values on. Several priced streams are shorter.
* The limits that `Statement.Whole` lists hold here too. -/
noncomputable section
namespace SeedEngine.Specified
open Finset Function Classical Common
open SeedEngine.Setting (Counts Few)
open Setup.Setting (Serves Look Wire Hedging Derive hiddenSets reorder hedged unhedged freshOpens freshSimulator wiredBound)
open Keyed (Counter expanded expanding toLabel prf prp)
open Streaming Dealing

/-! ## The blocks that are read -/

/-- A rule that asks for entries of a table in turn. The next entry may depend on the answers so far. -/
inductive Probe (I V : Type)
  | stop
  | ask (i : I) (k : V → Probe I V)

namespace Probe
variable {I V Q : Type} {R : Q → Type}

/-- The entries that the rule asks for in the table `t`. -/
def asked (t : I → V) : Probe I V → Finset I
  | stop => ∅
  | ask i k => insert i ((k (t i)).asked t)

/-- Runs the rule, with one call of `get` for each entry that is not yet known. -/
def run (get : I → Prog Q R V) : Probe I V → (I → Option V) → Prog Q R (I → Option V)
  | stop, t => pure t
  | ask i k, t =>
    match t i with
    | some v => (k v).run get t
    | none => do let v ← get i; (k v).run get (update t i (some v))

/-- One rule after another. -/
def andThen : Probe I V → Probe I V → Probe I V
  | stop, q => q
  | ask i k, q => ask i fun v => (k v).andThen q

/-- Asks for entries in turn until one passes its test. -/
def untilGood : List (I × (V → Prop)) → Probe I V
  | [] => stop
  | x :: l => ask x.1 fun v => if x.2 v then stop else untilGood l

/-- Asks for all main entries, and then for the entries of each list until one passes its test. -/
def spares (main : List I) (strings : List (List (I × (V → Prop)))) : Probe I V :=
  (main.map (fun i => ask i fun _ => stop) ++ strings.map untilGood).foldr andThen stop

/-- On a uniform table the rule asks for more than `cap` entries with a chance of at most `beyond`. -/
def Capped [Fintype I] [Fintype V] (p : Probe I V) (cap : ℕ) (beyond : ℝ) : Prop :=
  (#{t : I → V | cap < #(p.asked t)} : ℝ) ≤ beyond * Fintype.card (I → V)
end Probe

section Programs
variable {Q O L α β : Type} {R : Q → Type} {RO : O → Type} {Y : L → Type}

/-- The program goes on in one way after two answers to a call that `same` relates. -/
def Heeds (same : (c : Q) → R c → R c → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Heeds same (k b)
  | .ask c k => (∀ r r', same c r r' → k r = k r') ∧ ∀ r, Heeds same (k r)

/-- On each path the weights of the distinct values that `f` reads from calls and their answers, with those in `s`, sum to at most `W`. With the weight 1 this is `Few`. -/
def Sums (f : (c : Q) → R c → Option β) (w : β → ℝ) (W : ℝ) : Prog Q R α → Finset β → Prop
  | .ret _, s => ∑ b ∈ s, w b ≤ W
  | .draw _ k, s => ∀ b, Sums f w W (k b) s
  | .ask c k, s => ∀ r, Sums f w W (k r) (s ∪ (f c r).toFinset)

/-- Asks for each input of the other oracles once, and keeps the answer in a table. -/
def noting : (c : O ⊕ L) → ((y : O) → Option (RO y)) → Prog (O ⊕ L) (Two RO Y) (Two RO Y c × ((y : O) → Option (RO y)))
  | .inl y, t =>
    match t y with
    | some v => pure (v, t)
    | none => (fun v : RO y => (v, update t y (some v))) <$> call (R := Two RO Y) (.inl y)
  | .inr l, t => (·, t) <$> call (R := Two RO Y) (.inr l)

/-- The program behind this table. One input gives one name on each path. -/
def noted (D : Prog (O ⊕ L) (Two RO Y) α) : Prog (O ⊕ L) (Two RO Y) α := Prod.fst <$> D.serve noting fun _ => none

/-- The long label that a call asks for. -/
def longAsked (long : L → Prop) : (c : O ⊕ L) → Two RO Y c → Option L
  | .inr l, _ => if long l then some l else none
  | .inl _, _ => none
end Programs

section Blocks
variable {O L Blk : Type} {RO : O → Type} {Y : L → Type} {long : L → Prop} (C : Counter {l // long l} (fun l => Y l) Blk)

/-- For each long label, a rule for its blocks and a cap on their number, with a bound on the chance to pass a cap. -/
structure Probes where
  probe : (l : {l // long l}) → Probe (Fin (C.len l)) Blk
  cap : L → ℕ
  beyond : ℝ

namespace Probes
variable {C} (N : Probes C)

/-- Each rule keeps to its cap but for this chance. -/
def Rare [Fintype Blk] : Prop := ∀ l, (N.probe l).Capped (N.cap l) N.beyond

/-- Two streams under a long label agree on the blocks that the rule asks for in the first. Under another label they are equal. -/
def Agree (l : L) (v v' : Y l) : Prop :=
  if h : long l then ∀ i ∈ (N.probe ⟨l, h⟩).asked ((C.join ⟨l, h⟩).symm v), (C.join ⟨l, h⟩).symm v' i = (C.join ⟨l, h⟩).symm v i
  else v = v'

/-- The same as a relation on answers to calls. -/
def Unseen : (c : O ⊕ L) → Two RO Y c → Two RO Y c → Prop
  | .inr l, v, v' => N.Agree l v v'
  | .inl _, _, _ => False

/-- Asks the cipher for the counters of the blocks that the rule names, and puts a fixed block at all other places. -/
def asking [Nonempty Blk] [∀ l, Nonempty (Y l)] : (c : O ⊕ L) → Prog (O ⊕ Blk) (Two RO fun _ => Blk) (Two RO Y c)
  | .inl y => call (R := Two RO fun _ => Blk) (.inl y)
  | .inr l => if h : long l then (fun t => C.join ⟨l, h⟩ fun i => (t i).getD (Classical.arbitrary Blk)) <$>
      (N.probe ⟨l, h⟩).run (fun i => call (R := Two RO fun _ => Blk) (.inr (C.ctr ⟨l, h⟩ i))) fun _ => none
    else pure (Classical.arbitrary (Y l))

/-- The price of a label: the square of its cap, and the chance to pass the cap. -/
def cost [Fintype Blk] (l : L) : ℝ := if long l then N.cap l * (N.cap l - 1) / 2 / Fintype.card Blk + N.beyond else 0
end Probes
end Blocks

/-- **From a generator to a cipher, by the blocks that are read.** Let `gen` be counter mode at each long label, let each rule keep to its cap but for the chance `beyond`, and let the program
depend only on blocks that the rules ask for. If it asks for at most `n` distinct long labels, whose prices sum to at most `W` on each path, then the term for the expanded function lies
within `W` of a term for `F₀` and `n` terms for the cipher. -/
def InBlocksRead : Prop := ∀ (O L K Blk κ : Type) (RO : O → Type) (Y Y₀ : L → Type) [∀ y, Nonempty (RO y)] [Fintype K] [Nonempty K]
  [Fintype Blk] [Nonempty Blk] [Fintype κ] [Nonempty κ] [∀ l, Fintype (Y l)] [∀ l, Nonempty (Y l)] [∀ l, Fintype (Y₀ l)]
  [∀ l, Nonempty (Y₀ l)] (E : Env O RO) (F₀ : K → (l : L) → Y₀ l) (gen : (l : L) → Y₀ l → Y l) (enc : κ → Equiv.Perm Blk) (long : L → Prop)
  (C : Counter {l // long l} (fun l => Y l) Blk) (N : Probes C), N.Rare → (∀ l, ¬ long l → expanded gen l = unif _) →
  (∀ l : {l // long l}, expanded gen l = (unif κ).map (C.gen enc l)) →
  ∀ (D : Prog (O ⊕ L) (Two RO Y) Prop) (n : ℕ) (W : ℝ), Heeds N.Unseen D → Few (longAsked long) n D ∅ → Sums (longAsked long) N.cost W D ∅ →
  |prf E (fun k l => gen l (F₀ k l)) D - (prf E F₀ (D.via (expanding gen)) +
    ∑ m ∈ range n, prp E enc ((toLabel gen long m D).via N.asking))| ≤ W

/-- **Under a uniform permutation a rule keeps to its cap too,** but for half the square of the cap over the number of values of a block, and twice the chance on a uniform
table. -/
def CapKept : Prop := ∀ (Blk : Type) [Fintype Blk] [Nonempty Blk] (n : ℕ) (c : Fin n ↪ Blk) (p : Probe (Fin n) Blk) (cap : ℕ) (beyond : ℝ),
  p.Capped cap beyond → (#{π : Equiv.Perm Blk | cap < #(p.asked fun i => π (c i))} : ℝ) ≤
    (cap * (cap - 1) / 2 / Fintype.card Blk + 2 * beyond) * Fintype.card (Equiv.Perm Blk)

/-! ## The engine -/

variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} (T : Serves E S.short P)
  {B α : Type} {RB : B → Type} (X : E.Profile) (I : Intake E) (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB)
  (C : Finset E.Sets)

/-- **The solver for the key `a`,** as `setSolver` with a table of the answers of `H'`. -/
def tableSolver (F : P.Dg → S.short.Fn) (a : E.KeyName) (A : Joint S P B RB Prop) : Solving S P Prop :=
  Keyed.toKey (fun k z => F z.1 k z.2) (fun z => S.short.keyOf z.2) ∅ (hiddenSets C) a (noted (revealed T X I F opens Z C A))

/-- The label of another step under which a party reads the seed of `U`. -/
def Top.under (U : E.Sets) : (c : (B ⊕ P.Look) ⊕ Top S P) → Two (Two RB Look.Ans) Top.Ans c → Option S.Other
  | .inr (.stream _ a x), some _ => if a = .inl U then some x else none
  | _, _ => none

namespace Form
variable (L : Form S P) (N : Probes L.counter)

/-- Two answers under a label agree in each part. -/
def Alike (z : P.Dg × S.short.Label) (a a' : S.short.Ans z.2) : Prop :=
  ∀ i, N.Agree (L.π.part z i) ((L.π.join z).symm a i) ((L.π.join z).symm a' i)

/-- The price of a label sums the prices of its parts, each at its own cap. -/
def cost (z : P.Dg × S.short.Label) : ℝ := ∑ i, N.cost (L.π.part z i)

/-- The premises on the rules for blocks. What a program of the profile reads from a stream, what time shows of it and the keys of its pages depend only on
blocks that the rules ask for. So time may show the strings that are refused before the first that fits (`lead`). This is a code of `refusedAt`, so `SparedTimed` and `Coded` give `Timed`.
The label of each seed under each name costs at most `β`, so the seed that reads most sets this bound. A label `x` of another step costs at most `γ x`. Nothing limits parts that are not long. -/
structure Spares (β : ℝ) (γ : S.Other → ℝ) : Prop where
  rare : N.Rare
  read : ∀ x y, X.parse x = Option.some y → ∀ n u a a', L.Alike N (n, .inl u) a a' → a.1 = a'.1 ∧
    ∀ w, S.read y.prog u (w, a.2) = S.read y.prog u (w, a'.2) ∧ S.shown y.prog u (w, a.2) = S.shown y.prog u (w, a'.2)
  keys : ∀ n y a a', L.Alike N (n, .inr y) a a' → a.1 = a'.1
  name : ∀ n r U, L.cost N (n, .inl (.seed r U)) ≤ β
  other : ∀ n U x, L.cost N (n, .inr (.inl U, x)) ≤ γ x

/-- Two streams under a label of another step have the same pages and agree in each part. -/
def Unread : (c : (B ⊕ P.Look) ⊕ Top S P) → Two (Two RB Look.Ans) Top.Ans c → Two (Two RB Look.Ans) Top.Ans c → Prop
  | .inr (.stream _ a x), .some r, .some r' => r.1 = r'.1 ∧ ∃ n κ, L.Alike N (n, .inr (a, x)) (κ, r.2) (κ, r'.2)
  | _, _, _ => False

/-- The counts of the price. Honest parties take at most `n` names. Under each hidden seed they read at most `o` distinct labels of other steps, whose bounds `γ` sum to
at most `V'` on each path. The environment, which stands for the code of these steps, uses only blocks that the rules ask for. Names of failed batches count too, and `o` has no cap of its own. -/
def Brings (γ : S.Other → ℝ) (A : Joint S P B RB α) (n o : ℕ) (V' : ℝ) : Prop :=
  Few Top.taken n A ∅ ∧ (∀ U ∈ C, Few (Top.under U) o A ∅ ∧ Sums (Top.under U) γ V' A ∅) ∧ Heeds (L.Unread N) A

/-- **The solver against the cipher** for the seed of `U` and its long part of number `m`. The rule serves its challenge only. It draws or enciphers all other labels and all known seeds at
full length. -/
def blockSolver (U : E.Sets) (m : ℕ) (A : Joint S P B RB Prop) : Prog (Y.Raw ⊕ L.Blk) (Two Y.Ans fun _ => L.Blk) Prop :=
  (toLabel L.gen L.long m ((tableSolver T X I opens Z C L.fn (.inl U) A).via L.π.asking)).via N.asking

/-- One term for `F₀` under each hidden seed and key for covers, and `parts` terms for the cipher for each hidden seed and each of `n` labels. -/
def blockTerms (A : Joint S P B RB Prop) (n : ℕ) : ℝ :=
  ∑ a ∈ hiddenSets C, prf Y.oracle L.F₀ (((tableSolver T X I opens Z C L.fn a A).via L.π.asking).via (expanding L.gen)) +
    ∑ U ∈ C, ∑ m ∈ range (L.parts * n), prp Y.oracle L.enc (L.blockSolver T X I opens Z C N U m A)
end Form

/-! ## The claims -/

/-- **Labels by use and long streams, by the blocks that are read.** The terms for the function on labels differ from the terms for `F₀` and the cipher by at most
`β` for each name and the bounds `γ` of the labels of other steps, for each hidden seed. -/
def ByBlocks : Prop := ∀ (E : Setting) [E.Chosen] (Y : Hashing E) (S : Streaming Y) (P : Setup.Setting) (T : Serves E S.short P)
  (X : E.Profile) (I : Intake E) (L : Form S P) (N : Probes L.counter) (β : ℝ) (γ : S.Other → ℝ), L.Spares X N β γ →
  ∀ (B : Type) (RB : B → Type) (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) (C : Finset E.Sets)
  (A : Joint S P B RB Prop) (n o : ℕ) (V' : ℝ), L.Brings C N γ A n o V' →
  |setTerms T X I L.fn opens Z C A - L.blockTerms T X I opens Z C N A (n + o)| ≤ #C * (n * β + V')

/-- **The engine as specified, from its set-up to the functionality,** as in `Whole`, with this price. It is paid at the cap on names, whether batches pass or fail. -/
def WholeBlocks : Prop := ∀ (E : Setting) [E.Chosen] (Y : Hashing E) (S : Streaming Y) (P : Setup.Setting), P.Ok →
  ∀ (T : Serves E S.short P) (X : E.Profile) (M C z), Premises S X M C z → (∀ U ∈ C, E.corrupt ⊆ U.1) →
  ∀ (I : Intake E) (L : Form S P) (N : Probes L.counter) (β : ℝ) (γ : S.Other → ℝ), L.Spares X N β γ →
  ∀ (K : Counts) (p m o : ℕ) (V' : ℝ),
  (∀ (W : P.Wiring) (D : Hedging W) (A : Joint S P (Wire W ⊕ Derive D) (Two Wire.Ans (Derive.Ans D)) Prop) (q q' : ℕ),
    Counted A K p m → L.Brings C N γ A K.names o V' → A.Calls (fun | .inl (.inl (.inl (.hash _))) => true | _ => false) q →
    A.Calls (fun | .inl (.inl (.inr _)) => true | _ => false) q' →
    let A' := (above T X I L.fn A).via (reorder D)
    hedged D A' ≤ goal T X I L.fn (freshOpens D) (freshSimulator D) C M A + wiredBound (unhedged D A') q +
      (q' + Fintype.card P.Id) * Fintype.card P.Id / Fintype.card D.Fresh + price Y X z K p m +
      |L.blockTerms T X I (freshOpens D) (freshSimulator D) C N A (K.names + o)| + #C * (K.names * β + V')) ∧
  ∀ (D : Dealing P) (A : Joint S P D.Post Post.Ans Prop) (d q : ℕ), Counted A K p m → L.Brings C N γ A K.names o V' →
    A.Calls (fun | .inl (.inl c) => c.deals | _ => false) d → A.Calls (fun | .inl (.inl c) => c.hashes | _ => false) q →
    let A' := above T X I L.fn A
    dealtFresh D A' ≤ goal T X I L.fn Post.opens (dealtSimulator D) C M A + dealtTerms D A' d + dealtCost D d q + price Y X z K p m +
      |L.blockTerms T X I Post.opens (dealtSimulator D) C N A (K.names + o)| + #C * (K.names * β + V')

/-- **The calls of these solvers.** The solver with the table keeps to the counts of `SetCalls`. A solver for `F₀` asks its challenge at most `parts` times for each call that reads, and a solver
against the cipher at most `blocks` times in all. Neither calls `H'` more often. A rule that runs on a table makes one call for each entry that it asks for. -/
def BlockCalls : Prop := (∀ (E : Setting) [E.Chosen] (Y : Hashing E) (S : Streaming Y) (P : Setup.Setting) (T : Serves E S.short P)
  (X : E.Profile) (I : Intake E) (L : Form S P) (N : Probes L.counter) (B : Type) (RB : B → Type) (opens : B → Option (P.Id × P.H × P.Terms))
  (Z : P.Simulator B RB) (C : Finset E.Sets), ∀ a ∈ hiddenSets C, ∀ (A : Joint S P B RB Prop) (K p m), Counted A K p m →
  let D := tableSolver T X I opens Z C L.fn a A
  D.Calls (Sum.elim (fun _ => false) fun z => S.short.keyOf z.2 ≠ a) 0 ∧ D.Calls Sum.isRight m ∧
  (X.Shaped → ∀ b, ∑ k, Y.first.count k ≤ b → (∀ l, ∑ k, (S.reach l).count k ≤ b) →
    D.Calls Sum.isLeft ((1 + b) * K.calls E + b * Fintype.card E.Sets * m + K.salts + p)) ∧
  ((D.via L.π.asking).via (expanding L.gen)).Calls Sum.isRight (L.parts * m) ∧
  (∀ h, D.Calls Sum.isLeft h → ((D.via L.π.asking).via (expanding L.gen)).Calls Sum.isLeft h) ∧
  ∀ U n, a = .inl U → (L.blockSolver T X I opens Z C N U n A).Calls Sum.isRight L.blocks ∧
    ∀ h, D.Calls Sum.isLeft h → (L.blockSolver T X I opens Z C N U n A).Calls Sum.isLeft h) ∧
  ∀ (I V : Type) (p : Probe I V) (t : I → V), (p.run call fun _ => none).serve (Q' := Empty) (R' := fun _ => Unit)
    (fun i n => pure (t i, n + 1)) 0 = pure (fun i => if i ∈ p.asked t then some (t i) else none, #(p.asked t))

/-! ## Spare strings -/

/-- The number of strings that are refused before the first that lies under `M`. -/
def lead (M : ℕ) {b n : ℕ} (x : Fin n → Fin (2 ^ b)) : ℕ := ((List.ofFn x).takeWhile (M ≤ ·.val)).length

/-- **Few strings are refused.** Value `i` has strings of `b i` bits, and each is refused with a chance of at most `1/64`. Let `μ` be the mean number of values whose first string is refused.
Then more than `2 μ + 256` strings are refused, spare strings among them, with a chance of at most `2⁻⁴⁰⁰`. -/
def Refusals : Prop := ∀ (ι : Type) [Fintype ι] (M b n : ι → ℕ), (∀ i, M i ≤ 2 ^ b i ∧ 1 - (M i : ℝ) / 2 ^ b i ≤ 1 / 64) →
  (#{x : (i : ι) → Fin (n i) → Fin (2 ^ b i) | 2 * ∑ i, (1 - (M i : ℝ) / 2 ^ b i) + 256 < ∑ i, (lead (M i) (x i) : ℝ)} : ℝ) ≤
    1 / 2 ^ 400 * Fintype.card ((i : ι) → Fin (n i) → Fin (2 ^ b i))

/-- Strings in a list of blocks. String `s` of value `i` lies in the block `place i s`, and the first string of each value lies in a main block. The strings share no bit. -/
structure Strung (I Blk ι : Type) (b n : ι → ℕ) where
  Rest : Type
  cut : (I → Blk) ≃ ((i : ι) → Fin (n i + 1) → Fin (2 ^ b i)) × Rest
  place : (i : ι) → Fin (n i + 1) → I
  pick : (i : ι) → Fin (n i + 1) → Blk → Fin (2 ^ b i)
  inside : ∀ t i s, (cut t).1 i s = pick i s (t (place i s))
  main : Finset I
  first : ∀ i, place i 0 ∈ main

/-- The rule of the specification: all main blocks, and the block of a spare string only if all earlier strings of its value are refused. -/
def Strung.probe {I Blk ι : Type} [Fintype ι] {b n : ι → ℕ} (w : Strung I Blk ι b n) (M : ι → ℕ) : Probe I Blk :=
  .spares w.main.toList ((univ : Finset ι).toList.map fun i => List.ofFn fun s => (w.place i s, fun v => (w.pick i s v).val < M i))

/-- **One block for each refusal.** This rule asks for all blocks on which the values, the numbers of refused strings and the main blocks depend. If each string is refused with a chance of at most `1/64`, it asks for more than the
main blocks and `2 μ + 256` others with a chance of at most `2⁻⁴⁰⁰`. The values may have different moduli, in one layout of strings. -/
def SpareBlocks : Prop := ∀ (I Blk ι : Type) [Fintype I] [Fintype Blk] [Fintype ι] (k m b n : ι → ℕ) [∀ i, NeZero (m i)] (w : Strung I Blk ι b n),
  let p := w.probe fun i => k i * m i
  (∀ t t', (∀ j ∈ p.asked t, t' j = t j) → (∀ j ∈ w.main, t' j = t j) ∧ ∀ i,
    spared (k i) (m i) ((w.cut t').1 i) = spared (k i) (m i) ((w.cut t).1 i) ∧ lead (k i * m i) ((w.cut t').1 i) = lead (k i * m i) ((w.cut t).1 i)) ∧
  ((∀ i, k i * m i ≤ 2 ^ b i ∧ 1 - (k i * m i : ℝ) / 2 ^ b i ≤ 1 / 64) →
    ∀ cap : ℕ, #w.main + 2 * ∑ i, (1 - (k i * m i : ℝ) / 2 ^ b i) + 256 ≤ cap → p.Capped cap (1 / 2 ^ 400))

/-- The cap for a stream of `b` main blocks, each with at most four strings modulo `q`. -/
def capQ (b : ℕ) : ℕ := b + b / 128 + 257

/-- The price of a name under two hidden seeds, for streams with these caps, blocks of 128 bits and a chance of `2⁻³⁹⁰` to pass a cap. -/
def namePrice (caps : List ℕ) : ℝ := 2 * (caps.map fun c : ℕ => (c * (c - 1) / 2 / 2 ^ 128 + 1 / 2 ^ 390 : ℝ)).sum

/-- **Two rules in turn** ask for the entries of both, and their caps and chances add. This serves a stream that programs read in two layouts. -/
def JoinedRules : Prop := ∀ (I V : Type) [Fintype I] [Fintype V] (p p' : Probe I V),
  (∀ t, (p.andThen p').asked t = p.asked t ∪ p'.asked t) ∧
  ∀ (c c' : ℕ) (b b' : ℝ), p.Capped c b → p'.Capped c' b' → (p.andThen p').Capped (c + c') (b + b')

/-- **The price of a label at these sizes.** Let blocks have 128 bits, let the chance to pass a cap be at most `2⁻³⁹⁰`, and let the list `caps` bound the caps of the long parts
of a label. Then two hidden seeds pay at most `namePrice caps` for it. -/
def NamePriced : Prop := ∀ (E : Setting) (Y : Hashing E) (S : Streaming Y) (P : Setup.Setting) (L : Form S P) (N : Probes L.counter)
  (z : P.Dg × S.short.Label) (caps : List ℕ), Fintype.card L.Blk = 2 ^ 128 → N.beyond ≤ 1 / 2 ^ 390 →
  List.Forall₂ (fun b c => N.cap b ≤ c) ((List.ofFn (L.π.part z)).filter L.long) caps → 2 * L.cost N z ≤ namePrice caps

/-- **Figures.** The cap `capQ` meets `SpareBlocks`, and it adds under 1% to a stream of 120,000 blocks or more. Modulo 1021, for 8,192 values or more, 16 bits for each value hold the
main blocks of twelve strings and the spare blocks. On cores the scripts `seed_engine_costs.py` and `seed_plain_costs.py` read all streams of a seed as one. Where this gives at
most `2⁻ᵉ` for `e` from 88 to 93, the price here is at most `1.03 · 2⁻ᵉ`. At the lengths that follow, rounded up (the scripts give more blocks than the rows 259,000 and 1,006,000), the price lies under each figure: 259,000 blocks in all for `2⁻⁹²`,
364,500 for `2⁻⁹¹`, 565,000 for `2⁻⁸⁹` and 1,006,000 for `2⁻⁸⁸`. The figure `2⁻⁹³` is for the window at 42 attempts, with 70,000 blocks of sources, 149,000 of masks and 1,000 of blinds.
These are lengths of the mean seed with served entries only, and the window takes the 28 bits of the script for a residue and four bits, where the specification takes 36. So the rows need the fourth part, the rows 259,000 and 1,006,000 and the line for the window do not hold the seed that reads most, nor does 565,000 with the
binary top, and no setting with these caps is shown. -/
def BlockFigures : Prop :=
  (∀ b : ℕ, b + 2 * (4 * b * (1 - (q : ℝ) / 2 ^ 23)) + 256 ≤ capQ b) ∧
  (∀ b : ℕ, 120000 ≤ b → 100 * capQ b < 101 * b) ∧
  (∀ n : ℕ, 2 ^ 13 ≤ n → ((n + 11) / 12 : ℕ) + 2 * (n * (1 - (1021 : ℝ) / 2 ^ 10)) + 256 ≤ (n / 8 : ℕ)) ∧
  (∀ a b c e : ℕ, 88 ≤ e → e ≤ 93 → (2 * (a + b + c) ^ 2 / 2 ^ 129 : ℝ) ≤ 1 / 2 ^ e →
    namePrice [capQ a, capQ b, capQ c] ≤ 1.03 / 2 ^ e) ∧
  (∀ x ∈ [(259000, 92), (364500, 91), (565000, 89), (1006000, 88)], ∀ a b c : ℕ, a + b + c ≤ x.1 →
    namePrice [capQ a, capQ b, capQ c] < 1 / 2 ^ x.2) ∧
  namePrice [capQ 70000, capQ 149000, capQ 1000] < 1 / 2 ^ 93

end SeedEngine.Specified
