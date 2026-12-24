import SeedEngine.Specified.Statement.Cipher

/-! # The engine as specified: the price of a cipher by the size of each batch

In `Statement.Cipher` each name pays for each block that any program of the profile reads. In `proofs/seed-engine.md` the price grows with the square of each batch.
Here the rule for the blocks of a stream may depend on the program of the batch, and each name pays for its own program. A label holds the name and not the
program, so a solver against the cipher finds the program in its table of answers of `H'`. If two inputs have one name, it asks for no more streams. The price pays
for this clash, which is a term beside those of `proofs/seed-engine.md`.

**The figures for AES in that file stay computed.** `SizeFigures` and `SeedFigures` are arithmetic at stated lengths, where the cost scripts give longer streams
at some rows, and no setting with these lengths is shown.
`Witness.CipherLimits` checks the prices at which rows fail.

**Not covered.**
* *A fourth part.* All programs read values of one type, with an entry for all that any program or seed may use. So each figure needs a fourth part that is not long and gives the entries that a batch
  does not use. The specification has no such part. Its answer may be as long as a whole table, and the term for `F₀` covers it. No premise limits it, with all entries in it the price is zero, and
  no claim says that a run ignores these entries. With the three parts of the specification alone each program pays for the whole table. Even the entries of all owners in a mean batch alone
  put the written prices of the first four rows of `SizeFigures` over their figures as one stream, at about 191,900, 261,100, 192,500 and 741,400 blocks or more.
* *A coordinator that cheats.* The bound on the sum over names must hold on each path and for all answers. The figures for mean batches assume that no batch fails and that a batch has one name, so
  they apply to an environment that stops at a budget. A coordinator that makes each batch fail brings batches of new items only, which are larger. At the cap of `2⁶⁴` names the price then passes
  `2⁻³⁰` for the window and `2⁻²⁵` for Nunatak at 128 attempts. With a request of its own for each of 13 parties the first row passes `2⁻²⁹`, at a count of names over this cap.
* *The seed that reads most.* The bounds `β` must hold for all seeds, and the rows of `SizeFigures` hold the mean seed. At the seed that reads most the first four rows grow to about 142,700, 214,100,
  145,500 and 544,500 blocks. Then the first keeps under 0.4% in length, the second fails at 10.9 signatures, and the others keep under 4% and 6%. `SeedFigures` has rows at this seed. The row with the
  hash left alone has no count at this seed.
* The scripts square the mean size of a batch. The price needs the root mean square, which is larger if sizes vary. The margins above are all that is left for it. At the mean seed the rows for the
  ring top and with the hash left alone leave 5% and 7%.
* *The work of solvers* is as in `Statement.Cipher`. At the caps of `SizeAtSize`, with `2¹²⁸` reads and two seeds, a search for a key at the work of the instance gives about `2⁻¹⁶` for the terms of the
  cipher, by hand. The table of a solver may keep up to `2¹⁸⁴` answers there, and no claim counts its size.
* The other limits of `Statement.Cipher` hold here too, among them those on labels of other steps. -/
noncomputable section
namespace SeedEngine.Specified
open Finset Function Classical Common
open SeedEngine.Setting (Counts Few)
open Setup.Setting (Serves Look Wire Hedging Derive hiddenSets reorder hedged unhedged freshOpens freshSimulator wiredBound wiredTerms)
open Keyed (Counter expanding toLabel prf prp every)
open Streaming Dealing

variable {E : Setting} [E.Chosen] {Y : Hashing E} {S : Streaming Y} {P : Setup.Setting} (T : Serves E S.short P)
  {B α : Type} {RB : B → Type} (X : E.Profile) (I : Intake E) (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB)
  (C : Finset E.Sets)

/-- A table of answers of `H'`. -/
abbrev Hashing.Table (Y : Hashing E) := (y : Y.Raw) → Option (Y.Ans y)

/-- Two inputs have one name. -/
def Hashing.Table.Clash (u : Y.Table) : Prop := ∃ x x' r, x ≠ x' ∧ u (.inl x) = some r ∧ u (.inl x') = some r

/-- The program of the request whose name stands in the label of a seed. -/
def Hashing.Table.owner (u : Y.Table) : S.short.Label → Option E.Program
  | .inl (.seed r _) => if h : ∃ x, u (.inl x) = some r then (X.parse h.choose).map (·.prog) else none
  | _ => none

namespace Form
variable (L : Form S P)

/-- A part of a label with the program that reads it. Labels of other steps have no program. -/
abbrev Piece := L.π.B × Option E.Program

/-- Counter mode at the long pieces. -/
def sized : Counter {l : L.Piece // L.long l.1} (fun l => L.π.Z l.1.1) L.Blk :=
  ⟨fun l => L.counter.len ⟨l.1.1, l.2⟩, fun l => L.counter.ctr ⟨l.1.1, l.2⟩, fun l => L.counter.join ⟨l.1.1, l.2⟩⟩

/-- Rules and caps for each part and program. -/
abbrev Rules := Probes (long := fun l : L.Piece => L.long l.1) (Y := fun l => L.π.Z l.1) L.sized

variable (N : L.Rules)

/-- Two answers under a label agree in each part, by the rules for the program `o`. -/
def AlikeFor (o : Option E.Program) (z : P.Dg × S.short.Label) (a a' : S.short.Ans z.2) : Prop :=
  ∀ i, N.Agree (L.π.part z i, o) ((L.π.join z).symm a i) ((L.π.join z).symm a' i)

/-- The price of a label for the program `o`. -/
def costFor (o : Option E.Program) (z : P.Dg × S.short.Label) : ℝ := ∑ i, N.cost (L.π.part z i, o)

/-- The premises of `Spares`, where each program of the profile has rules and a bound `β` of its own. The bound holds for all seeds, and nothing limits parts that are not long. -/
structure SparesFor (β : E.Program → ℝ) (γ : S.Other → ℝ) : Prop where
  rare : N.Rare
  read : ∀ x y, X.parse x = Option.some y → ∀ n u a a', L.AlikeFor N (.some y.prog) (n, .inl u) a a' → a.1 = a'.1 ∧
    ∀ w, S.read y.prog u (w, a.2) = S.read y.prog u (w, a'.2) ∧ S.shown y.prog u (w, a.2) = S.shown y.prog u (w, a'.2)
  keys : ∀ n y a a', L.AlikeFor N .none (n, .inr y) a a' → a.1 = a'.1
  name : ∀ x y, X.parse x = Option.some y → ∀ n r U, L.costFor N (.some y.prog) (n, .inl (.seed r U)) ≤ β y.prog
  other : ∀ n U x, L.costFor N .none (n, .inr (.inl U, x)) ≤ γ x

/-- Two streams under a label of another step have the same pages and agree in each part. -/
def UnreadFor : (c : (B ⊕ P.Look) ⊕ Top S P) → Two (Two RB Look.Ans) Top.Ans c → Two (Two RB Look.Ans) Top.Ans c → Prop
  | .inr (.stream _ a x), .some r, .some r' => r.1 = r'.1 ∧ ∃ n κ, L.AlikeFor N .none (n, .inr (a, x)) (κ, r.2) (κ, r'.2)
  | _, _, _ => False

/-- The counts of `Brings`. The bounds `β` of the programs of all names that honest parties take sum to at most `V` on each path. -/
def BringsFor (β : E.Program → ℝ) (γ : S.Other → ℝ) (A : Joint S P B RB α) (n o : ℕ) (V V' : ℝ) : Prop :=
  Few Top.taken n A ∅ ∧ Sums Top.taken (fun x => ((X.parse x).map fun y => β y.prog).getD 0) V A ∅ ∧
    (∀ U ∈ C, Few (Top.under U) o A ∅ ∧ Sums (Top.under U) γ V' A ∅) ∧ Heeds (L.UnreadFor N) A

/-- Keeps the table, and asks for each part of a label with the program that the table gives. After a clash it asks for no more streams. -/
def sizing : (c : Y.Raw ⊕ P.Dg × S.short.Label) → Y.Table → Prog (Y.Raw ⊕ L.Piece) (Two Y.Ans fun l => L.π.Z l.1)
    (Two Y.Ans (fun z : P.Dg × S.short.Label => S.short.Ans z.2) c × Y.Table)
  | .inl y, u => noting (Y := fun l : L.Piece => L.π.Z l.1) (.inl y) u
  | .inr z, u => if u.Clash then pure (Classical.arbitrary _, u) else (fun v => (L.π.join z v, u)) <$>
      every (L.π.count z) fun i => call (R := Two Y.Ans fun l : L.Piece => L.π.Z l.1) (.inr (L.π.part z i, u.owner X z.2))

/-- **The solver against the cipher** for the seed of `U` and its long part of number `m`. As in `blockSolver`, it draws or enciphers all other labels and all known seeds at full length. -/
def sizedSolver (U : E.Sets) (m : ℕ) (A : Joint S P B RB Prop) : Prog (Y.Raw ⊕ L.Blk) (Two Y.Ans fun _ => L.Blk) Prop :=
  (toLabel (Y₀ := fun l : L.Piece => L.Y₀ l.1) (fun l => L.gen l.1) (fun l => L.long l.1) m
    (Prod.fst <$> (setSolver T X I L.fn opens Z C (.inl U) A).serve (L.sizing X) fun _ => .none)).via N.asking

/-- The terms for `F₀` of `Form.terms`, and `parts` terms for the cipher for each hidden seed and each of `n` labels. With a fourth part the sum has `4 n` terms, where a name has three long
parts. By reading, a solver whose number passes the long parts that are asked never calls its challenge, and its term is zero. -/
def sizedTerms (A : Joint S P B RB Prop) (n : ℕ) : ℝ :=
  ∑ a ∈ hiddenSets C, prf Y.oracle L.F₀ (((setSolver T X I L.fn opens Z C a A).via L.π.asking).via (expanding L.gen)) +
    ∑ U ∈ C, ∑ m ∈ range (L.parts * n), prp Y.oracle L.enc (L.sizedSolver T X I opens Z C N U m A)
end Form

/-- **Each batch at its own size.** Let the solvers for hidden seeds call `H'` at most `h` times, which `SetCalls` bounds. For each hidden seed the price sums the bounds of all names and
of all labels of other steps, and twice a bound on the chance of a clash of names. -/
def BySize : Prop := ∀ (E : Setting) [E.Chosen] (Y : Hashing E) (S : Streaming Y) (P : Setup.Setting) (T : Serves E S.short P)
  (X : E.Profile) (I : Intake E) (L : Form S P) (N : L.Rules) (β : E.Program → ℝ) (γ : S.Other → ℝ), L.SparesFor X N β γ →
  ∀ (B : Type) (RB : B → Type) (opens : B → Option (P.Id × P.H × P.Terms)) (Z : P.Simulator B RB) (C : Finset E.Sets)
  (A : Joint S P B RB Prop) (n o h : ℕ) (V V' : ℝ), L.BringsFor X C N β γ A n o V V' →
  (∀ U ∈ C, (setSolver T X I L.fn opens Z C (.inl U) A).Calls Sum.isLeft h) →
  |setTerms T X I L.fn opens Z C A - L.sizedTerms T X I opens Z C N A (n + o)| ≤ #C * (V + V' + 2 * h ^ 2 / Fintype.card E.Dg)

/-- **The engine as specified, from its set-up to the functionality,** as in `Whole`, with this price. Here `h` is the bound of `SetCalls`, for at most `b` pages under a label or a first coin. -/
def WholeSize : Prop := ∀ (E : Setting) [E.Chosen] (Y : Hashing E) (S : Streaming Y) (P : Setup.Setting), P.Ok →
  ∀ (T : Serves E S.short P) (X : E.Profile) (M C z), Premises S X M C z → (∀ U ∈ C, E.corrupt ⊆ U.1) →
  ∀ (I : Intake E) (L : Form S P) (N : L.Rules) (β : E.Program → ℝ) (γ : S.Other → ℝ), L.SparesFor X N β γ →
  ∀ (K : Counts) (p m o b : ℕ) (V V' : ℝ), ∑ k, Y.first.count k ≤ b → (∀ l, ∑ k, (S.reach l).count k ≤ b) →
  let h : ℕ := (1 + b) * K.calls E + b * Fintype.card E.Sets * m + K.salts + p
  (∀ (W : P.Wiring) (D : Hedging W) (A : Joint S P (Wire W ⊕ Derive D) (Two Wire.Ans (Derive.Ans D)) Prop) (q q' : ℕ),
    Counted A K p m → L.BringsFor X C N β γ A K.names o V V' → A.Calls (fun | .inl (.inl (.inl (.hash _))) => true | _ => false) q →
    A.Calls (fun | .inl (.inl (.inr _)) => true | _ => false) q' →
    let A' := (above T X I L.fn A).via (reorder D)
    hedged D A' ≤ goal T X I L.fn (freshOpens D) (freshSimulator D) C M A + wiredBound (unhedged D A') q +
      (q' + Fintype.card P.Id) * Fintype.card P.Id / Fintype.card D.Fresh + price Y X z K p m +
      |L.sizedTerms T X I (freshOpens D) (freshSimulator D) C N A (K.names + o)| + #C * (V + V' + 2 * h ^ 2 / Fintype.card E.Dg)) ∧
  ∀ (D : Dealing P) (A : Joint S P D.Post Post.Ans Prop) (d q : ℕ), Counted A K p m → L.BringsFor X C N β γ A K.names o V V' →
    A.Calls (fun | .inl (.inl c) => c.deals | _ => false) d → A.Calls (fun | .inl (.inl c) => c.hashes | _ => false) q →
    let A' := above T X I L.fn A
    dealtFresh D A' ≤ goal T X I L.fn Post.opens (dealtSimulator D) C M A + dealtTerms D A' d + dealtCost D d q + price Y X z K p m +
      |L.sizedTerms T X I Post.opens (dealtSimulator D) C N A (K.names + o)| + #C * (V + V' + 2 * h ^ 2 / Fintype.card E.Dg)

/-- **The calls of a solver against the cipher.** It asks its challenge at most `blocks` times in all, which is the length for the largest program with all spare blocks, and
it calls `H'` no more often than `setSolver`. Its own calls of the cipher for other labels and known seeds are not counted. `FormCalls` counts the calls of the solvers for `F₀`. -/
def SizeCalls : Prop := ∀ (E : Setting) [E.Chosen] (Y : Hashing E) (S : Streaming Y) (P : Setup.Setting) (T : Serves E S.short P)
  (X : E.Profile) (I : Intake E) (L : Form S P) (N : L.Rules) (B : Type) (RB : B → Type) (opens : B → Option (P.Id × P.H × P.Terms))
  (Z : P.Simulator B RB) (C : Finset E.Sets) (U : E.Sets) (n : ℕ) (A : Joint S P B RB Prop),
  (L.sizedSolver T X I opens Z C N U n A).Calls Sum.isRight L.blocks ∧
    ∀ h, (setSolver T X I L.fn opens Z C (.inl U) A).Calls Sum.isLeft h → (L.sizedSolver T X I opens Z C N U n A).Calls Sum.isLeft h

/-- **The price of a label at the sizes of `proofs/seed-engine.md`,** as in `NamePriced`, for the program `o`. -/
def SizePriced : Prop := ∀ (E : Setting) (Y : Hashing E) (S : Streaming Y) (P : Setup.Setting) (L : Form S P) (N : L.Rules) (o : Option E.Program)
  (z : P.Dg × S.short.Label) (caps : List ℕ), Fintype.card L.Blk = 2 ^ 128 → N.beyond ≤ 1 / 2 ^ 390 →
  List.Forall₂ (fun b c => N.cap (b, o) ≤ c) ((List.ofFn (L.π.part z)).filter L.long) caps → 2 * L.costFor N o z ≤ namePrice caps

/-- The price of `n` names under two hidden seeds, if the three streams of a batch have `B` main blocks together, in the root mean square. -/
def batchesPrice (n B : ℕ) : ℝ := n * ((B + B / 128 + 771) ^ 2 / 2 ^ 128)

/-- **From lengths to the sum over names.** Let the three streams of a program have `a`, `b` and `c` main blocks, and let twice its bound be at most `namePrice` at the caps `capQ`. If at
most `n` names are taken and the squares of `a + b + c` sum on each path to at most `n B₀²`, then the bounds sum to at most half of `batchesPrice n B₀`. -/
def SquaresSum : Prop := ∀ (E : Setting) [E.Chosen] (Y : Hashing E) (S : Streaming Y) (P : Setup.Setting) (X : E.Profile) (B α : Type)
  (RB : B → Type) (A : Joint S P B RB α) (β : E.Program → ℝ) (a b c : E.Program → ℕ) (n B₀ : ℕ),
  (∀ x y, X.parse x = some y → 2 * β y.prog ≤ namePrice [capQ (a y.prog), capQ (b y.prog), capQ (c y.prog)]) → Few Top.taken n A ∅ →
  Sums Top.taken (fun x => ((X.parse x).map fun y => (a y.prog + b y.prog + c y.prog : ℝ) ^ 2).getD 0) (n * B₀ ^ 2) A ∅ →
  Sums Top.taken (fun x => ((X.parse x).map fun y => β y.prog).getD 0) (batchesPrice n B₀ / 2) A ∅

/-- **Figures for mean batches with no fail.** A row holds the sum of the blocks of the three streams, rounded up, the signatures of a batch in tenths, rounded down, and the exponent `e` of the figure `2⁻ᵉ` for `2⁶⁴` signatures. The rows are
Nunatak at 32 attempts, local tests with the binary top and with the ring top, Nunatak at 128 attempts, and cores with the hash left alone. The window at 32 attempts takes 53,300 blocks of sources,
115,400 of masks and 1,000 of blinds for 9.1 signatures. These are lengths of the mean seed with served entries only, for one name a batch, and the window takes the 28 bits of the script where the specification takes 36. So the rows need the fourth part, and they do not hold the
seed that reads most. -/
def SizeFigures : Prop :=
  (∀ x ∈ [(129100, 49, 32), (172300, 109, 32), (143600, 109, 33), (490000, 197, 30), (226800, 35, 30)],
    ∀ n : ℕ, x.2.1 * n ≤ 10 * 2 ^ 64 + x.2.1 → batchesPrice n x.1 < 1 / 2 ^ x.2.2) ∧
  ∀ n : ℕ, 91 * n ≤ 10 * 2 ^ 64 + 91 → n * namePrice [capQ 53300, capQ 115400, capQ 1000] < 1 / 2 ^ 33

/-- **Figures at the seed that reads most,** with served entries only, so these rows need the fourth part too. The lengths follow
`code/calc/variants/seed_engine_costs.py`, counted at this seed and rounded up, and the script does not print them. A seed
serves 13 of 25 dealers, and this seed serves all 13 parties that hold dithers or own pieces, which count as sources. The script takes half of both on cores and 13/25 of both for the window. For local tests with the
binary top the count lets 13 fixed parties hold the dithers, which is the largest case.

The first list holds the blocks of sources, masks and blinds in one batch, for the window at 42 attempts and for new items of Nunatak at 32 attempts, of local tests with the binary top at 128 and of
Nunatak at 128. The second list reads as in `SizeFigures`, for Nunatak at 32 attempts, local tests with the ring top and Nunatak at 128. The third list holds three lengths of a mean batch, for local tests with
the binary top and the window at 32 attempts. It bounds the price only if no batch passes these lengths, and first batches of local tests do pass them. The second list needs the root mean square
under its lengths. The two rows for the window spread the dealers evenly over 25 parties and take the 28 bits of the script for a residue and four bits. A seed may serve 13 of its 23 dealers, and the
long streams of the specification take 36 bits. With both changes the written price passes both figures by a little, by a count that no row states. -/
def SeedFigures : Prop :=
  (∀ x ∈ [([82500, 149000, 1000], 93), ([105700, 173700, 200], 92), ([239700, 375200, 200], 89), ([422700, 665800, 200], 88)],
    namePrice (x.1.map capQ) < 1 / 2 ^ x.2) ∧
  (∀ x ∈ [(142800, 49, 32), (145500, 109, 33), (544500, 197, 30)],
    ∀ n : ℕ, x.2.1 * n ≤ 10 * 2 ^ 64 + x.2.1 → batchesPrice n x.1 < 1 / 2 ^ x.2.2) ∧
  ∀ x ∈ [([110800, 103300, 200], 109, 32), ([62900, 115400, 1000], 91, 33)],
    ∀ n : ℕ, x.2.1 * n ≤ 10 * 2 ^ 64 + x.2.1 → n * namePrice (x.1.map capQ) < 1 / 2 ^ x.2.2

/-- **Both set-ups at the sizes of the specification,** as in `WholeAtSize`, with at most two hidden seeds, `2²⁴` pages under a label or a first coin, names of 512 bits, and the caps of `PriceAtSize` on calls, salts,
reads and sets. A batch of new items of Nunatak at 128 attempts takes about 44,700 pages for the weights of its ties. Beside the terms of solvers the bound is under `2⁻¹¹⁹ + 2 (V + V')`, with `2⁻¹⁶⁹` more for each
run on a KEM.

This is not the level of security. *Terms and work* in `Statement.Whole` counts the terms of solvers, and the cipher has `parts · (names + o)` terms for each hidden seed, which is `2⁶⁷` at four parts, two
seeds and `2⁶⁴` names. By `SizePriced` and `SquaresSum` a row for mean batches bounds `2 V` only in a form with a fourth part, and only if on each path the names keep to the count of the row and the root mean square at
the seed that reads most keeps under its length. This fails if batches fail. A row of three lengths bounds `2 V` only if no batch passes them. No figure bounds `V'`, and the specified reading of residues in other steps
has no instance. -/
def SizeAtSize : Prop := ∀ (E : Setting) [E.Chosen] (Y : Hashing E) (S : Streaming Y) (P : Setup.Setting), P.Ok →
  ∀ (T : Serves E S.short P) (X : E.Profile) (M C z), Premises S X M C z → (∀ U ∈ C, E.corrupt ⊆ U.1) →
  ∀ (I : Intake E) (L : Form S P) (N : L.Rules) (β : E.Program → ℝ) (γ : S.Other → ℝ), L.SparesFor X N β γ →
  ∀ (K : Counts) (p m o : ℕ) (V V' : ℝ), 0 ≤ V + V' → price Y X z K p m < 1 / 2 ^ 120 + 1 / 2 ^ 128 → #C ≤ 2 →
  ∑ k, Y.first.count k ≤ 2 ^ 24 → (∀ l, ∑ k, (S.reach l).count k ≤ 2 ^ 24) → K.calls E + p ≤ 2 ^ 128 → K.salts ≤ 2 ^ 128 → m ≤ 2 ^ 128 →
  Fintype.card E.Sets ≤ 2 ^ 31 → Fintype.card E.Dg = 2 ^ 512 → Fintype.card P.K = 2 ^ 256 → Fintype.card P.Dg = 2 ^ 512 →
  (∀ (W : P.Wiring) (D : Hedging W) (A : Joint S P (Wire W ⊕ Derive D) (Two Wire.Ans (Derive.Ans D)) Prop),
    Fintype.card P.Id ≤ 2 ^ 64 → Fintype.card P.H ≤ 32 → W.κ.failure ≤ 1 / 2 ^ 174 → Fintype.card D.Fresh = 2 ^ 512 →
    Counted A K p m → L.BringsFor X C N β γ A K.names o V V' →
    A.Calls (fun | .inl (.inl (.inl (.hash _))) | .inl (.inl (.inr _)) => true | _ => false) (2 ^ 128) →
    let A' := (above T X I L.fn A).via (reorder D)
    hedged D A' < goal T X I L.fn (freshOpens D) (freshSimulator D) C M A + wiredTerms (unhedged D A') +
      |L.sizedTerms T X I (freshOpens D) (freshSimulator D) C N A (K.names + o)| + 2 * (V + V') + 1 / 2 ^ 119 + Fintype.card P.Id / 2 ^ 169) ∧
  ∀ (D : Dealing P) (A : Joint S P D.Post Post.Ans Prop), Fintype.card D.Fresh = 2 ^ 512 → Counted A K p m →
    L.BringsFor X C N β γ A K.names o V V' → A.Calls (fun | .inl (.inl c) => c.deals | _ => false) (2 ^ 64) →
    A.Calls (fun | .inl (.inl c) => c.hashes | _ => false) (2 ^ 128) →
    let A' := above T X I L.fn A
    dealtFresh D A' < goal T X I L.fn Post.opens (dealtSimulator D) C M A + dealtTerms D A' (2 ^ 64) +
      |L.sizedTerms T X I Post.opens (dealtSimulator D) C N A (K.names + o)| + 2 * (V + V') + 1 / 2 ^ 119

end SeedEngine.Specified
