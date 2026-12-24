import Freshet.Dealing.Witness.Statement
import Freshet.Dealing.Statement.Costs
/-! # Freshet, the preparation: each committee of the specification, and the joined bound in figures

The setting `committee` is `design` (`Dealing.Witness.Statement`) at any size from 4 to 128 parties, with any corrupt set of
`f` parties, and with the parameter set (`Rows.rows`), the packing `ν` and the numbers of lots that the specification gives for
that size. Its sessions have `K L` views at the greatest `L` of the set, with the default spares. Keys that serve fewer views
and other numbers of spares, which the specification allows, are not instances. All figures are for one committee, whose
tables are numbered by session as in the game (`Dealing.Witness.Unnumbered` has the figures for attempts with no such
numbers, for `qh + (f + 1) qm ≤ 2^128` and with `2^-256` more). Each further
committee would pay the locks' term again.

* `CommitteeFit`: it meets all premises of the joined claims, at each size and so with each of the four parameter sets.
* `JoinedFigures`: the joined bound with the figures of the set put in. The core's terms carry the factor `U K`, and the
  locks' term has none.
* `JoinedAttempts`: the same for `2^30` views in sessions of 1,024 views with `A` attempts at each, which gives the table of
  `Dealing.Statement.Joined`. `ShowingAttempts` has the same figure for the game with leaves.
* `LateFigures` and `LateAttempts`: the same for the second form of the bound, with one term of MLWE for each key.
* `LocksValue`, a control: the printed figure for the locks is the value of their term within a bit. No attack is claimed.
* `Sizes`: other numbers that the statements print, at 25 parties. -/
noncomputable section
namespace Freshet.Dealing.Witness
open Common ShortLived Classical Finset Function

/-- The parameter set for `f` corrupt parties: the first for `f ≤ 8`, the second for `f ≤ 12`, the third for `f ≤ 21` and the
fourth above. -/
def rowOf (f : ℕ) : Rows.Row := Rows.rows.getD (if f ≤ 8 then 0 else if f ≤ 12 then 1 else if f ≤ 21 then 2 else 3) row8
/-- The values that share one polynomial: 2 at `f = 1`, 3 at `f = 2` or 3, and 5 from `f = 4`. -/
def nuOf (f : ℕ) : ℕ := if f ≤ 1 then 2 else if f ≤ 3 then 3 else 5
/-- The nonce lots that a dealer keeps, `⌈views (f + 1)/N⌉` for `K L` views. -/
def keptAt (N K : ℕ) : ℕ := (K * (rowOf ((N - 1) / 3)).L * ((N - 1) / 3 + 1) + (N - 1)) / N
/-- **The setting for `N` parties with the corrupt set `C`.** The other fields are those of `design`, but that the game's view
of a block is the number that it names less `start`. A chain numbers views from 1 in each epoch, which is `start = 1` with
`first = 0`, so that the sessions of all epochs and all attempts serve the same views of the game. A block
that names view 0 then counts as one of view 1, which gives the adversary more. -/
def committee (N : ℕ) (C : Finset (Fin N)) (U K : ℕ) (pre : Bytes) (start : ℕ) (first : Fin U → ℕ) : Setting :=
  let w := rowOf ((N - 1) / 3)
  { N := N, U := U, L := w.L, B := w.B, Λ := keyLots K + keptAt N K + 48, ks := keyLots K, ny := keptAt N K, b := w.b, R := 0
    C := C, share := Draw.pair w.s1 w.s2, nonce := Draw.pair w.y1 w.y2
    Γ := World.rom.mldsa false Stock.key 1000 55
    str := fun pk terms => pre ++ pk.encode ++ terms
    K := K, ν := nuOf ((N - 1) / 3), reps := 16, repsE := 10, F := Field9, Tag := Fin 10 → Fin 256
    view := fun M => numOf (M.take 8).reverse - start
    Bits := RangeKeys.Sampler.Blocks
    shape := fun a => if a.val < keyLots K then RangeKeys.Sampler.shapeOf w.s1 w.s2 else RangeKeys.Sampler.shapeOf w.y1 w.y2
    terms := fun s k => bytesOf (first s + k.val)
    covers := fun x v => v / w.L = numOf (x.drop 64)
    coords := field9Coords, first := first
    chunks := chunksOf (keyLots K + keptAt N K + 48) (keyLots K) (K * w.L), lay := layOf _ _ _ }

/-- **Each committee meets the premises of the joined claims**, from 4 to 128 parties with any `f` of them corrupt, for any
number of sessions with any first ranges, and at least one key a session. The premises are those of
`JoinedFit`, at the set for `f`. Beside them, a well-formed plan supplies a nonce for each view, and the terms of a key
cover exactly the views of its range, in the game's numbering. At 25 parties the setting is `design`. -/
def CommitteeFit : Prop := (∀ (N : ℕ) (C : Finset (Fin N)) (U K : ℕ) (pre : Bytes) (start : ℕ) (first : Fin U → ℕ),
  4 ≤ N → N ≤ 128 → #C = (N - 1) / 3 → 1 ≤ K →
  let G := committee N C U K pre start first
  let w := rowOf G.f
  w ∈ Rows.rows ∧ G.Fit ∧ G.SchemeCalls 2002 ∧ G.views.S = w.signer ∧ G.views.S.Fit w.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) ∧
  Core.ImageNear G.views.S Rows.imageE (1 / 2 ^ 200) ∧ Core.Late.RawNear w.widths Rows.rawE (1 / 2 ^ 200) ∧
  Nonempty G.views.S.Off ∧
  (∃ π : Plan G, π.Ok ∧ π.deal.Ok ∧ π.size = G.V) ∧
  ∀ (s : Fin G.U) (k : Fin G.K) (tab : Dig) (v : ℕ), G.covers (List.ofFn tab ++ G.terms s k) v ↔ v / G.L = G.first s + k.val) ∧
  (∀ w ∈ Rows.rows, ∃ N, 4 ≤ N ∧ N ≤ 128 ∧ rowOf ((N - 1) / 3) = w) ∧
  ∀ U K pre first, committee 25 (univ.filter fun i : Fin 25 => i.val < 8) U K pre 0 first = design U K pre first

/-- The solvers that the joined bound names have advantage at most `εM` against ML-DSA-65's MLWE and `εS` against its
SelfTargetMSIS, for each key and guess of a nonce. -/
def Solvers {G : Setting} (W : Widths) (o₀ : G.views.S.Off) (𝒜 : Adversary G) (εM εS : ℝ) : Prop := 0 ≤ εM ∧ 0 ≤ εS ∧
  ∀ j guess, World.rom.mlwe65 (toKey W (Core.embedWith o₀ guess (Views.toCore j (toViews 𝒜)))) ≤ εM ∧
    World.rom.stmsis65 (toSis W (Core.embedWith o₀ guess (Views.toCore j (toViews 𝒜)))) ≤ εS

/-- **The joined bound in figures.** Take a committee with at most `2^40` sessions of at most 16 keys, and
a forger with at most `2^128` calls and `2^64` other moves. It wins with chance at most the sum of five terms: the forged
identity keys; the lattice terms, `L + 1` for each key of each session; the budget with the core's other statistical terms,
as often; the locks, once for this committee; and the dealing. -/
def JoinedFigures : Prop := ∀ (N : ℕ) (C : Finset (Fin N)) (U K : ℕ) (pre : Bytes) (start : ℕ) (first : Fin U → ℕ),
  4 ≤ N → N ≤ 128 → #C = (N - 1) / 3 → 1 ≤ K → K ≤ 16 → U ≤ 2 ^ 40 →
  let G := committee N C U K pre start first
  ∀ (o₀ : G.views.S.Off) (𝒜 : Adversary G) (qh qm : ℕ) (εM εS : ℝ), (∀ i, (𝒜 i).Calls Move.isHash qh) →
  (∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) → qh ≤ 2 ^ 128 → qm ≤ 2 ^ 64 → Solvers (rowOf G.f).widths o₀ 𝒜 εM εS →
  chance 𝒜 Ending.Forged ≤ forged 𝒜 + 1.005 * (G.L + 1) * K * U * (εM + εS) + 1.001 * (G.L + 1) * K * U / 2 ^ 160 +
    2.001 * (qh + (2 * N + K + 10) * qm + N * U * K) / Common.q ^ 9 + (qh + qm * G.perMove) / 2 ^ 255

/-- **The same for `2^30` views, with `A ≤ 256` attempts.** Sessions have 1,024 views, and one committee runs at most `A 2^20` of them.
The lattice terms carry the factor `1.01 A 2^30`, the budget costs at most `1.01 A 2^-130`, the locks cost at most
`1.01 · 2^-206` a call of `G`, and all statistical terms together cost at most `1.02 · 2^-78` at `2^128` calls, for any such `A`. -/
def JoinedAttempts : Prop := ∀ (N : ℕ) (C : Finset (Fin N)) (U K A : ℕ) (pre : Bytes) (start : ℕ) (first : Fin U → ℕ),
  4 ≤ N → N ≤ 128 → #C = (N - 1) / 3 → K * (rowOf ((N - 1) / 3)).L = 1024 → 1 ≤ A → A ≤ 256 → U ≤ A * 2 ^ 20 →
  let G := committee N C U K pre start first
  ∀ (o₀ : G.views.S.Off) (𝒜 : Adversary G) (qh qm : ℕ) (εM εS : ℝ), (∀ i, (𝒜 i).Calls Move.isHash qh) →
  (∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) → qh ≤ 2 ^ 128 → qm ≤ 2 ^ 64 → Solvers (rowOf G.f).widths o₀ 𝒜 εM εS →
  chance 𝒜 Ending.Forged ≤ forged 𝒜 + 1.01 * A * 2 ^ 30 * (εM + εS) + 1.01 * A / 2 ^ 130 +
      1.01 * (qh + (2 * N + K + 10) * qm + N * U * K) / 2 ^ 206 + (qh + qm * G.perMove) / 2 ^ 255 ∧
    chance 𝒜 Ending.Forged ≤ forged 𝒜 + 1.01 * A * 2 ^ 30 * (εM + εS) + 1.02 / 2 ^ 78

/-- **The same with leaves and their showing** (`Showing.Unforgeable`), at the reduction `toBase`. The term for the salts of
leaves, `qh/2^256`, does not change the figure. -/
def ShowingAttempts : Prop := ∀ (N : ℕ) (C : Finset (Fin N)) (U K A : ℕ) (pre : Bytes) (start : ℕ) (first : Fin U → ℕ),
  4 ≤ N → N ≤ 128 → #C = (N - 1) / 3 → K * (rowOf ((N - 1) / 3)).L = 1024 → 1 ≤ A → A ≤ 256 → U ≤ A * 2 ^ 20 →
  let G := committee N C U K pre start first
  ∀ (o₀ : G.views.S.Off) (𝒜 : Showing.Adversary G) (qh qm : ℕ) (εM εS : ℝ), (∀ i, (𝒜 i).Calls Showing.Move.isHash qh) →
  (∀ i, (𝒜 i).Calls (fun x => !Showing.Move.isHash x) qm) → qh ≤ 2 ^ 128 → qm ≤ 2 ^ 64 →
  Solvers (rowOf G.f).widths o₀ (Showing.toBase 𝒜) εM εS →
  Showing.chance 𝒜 Ending.Forged ≤ forged (Showing.toBase 𝒜) + 1.01 * A * 2 ^ 30 * (εM + εS) + 1.02 / 2 ^ 78

/-- The solvers that the second form names have advantage at most `εM` against MLWE and `εS` against SelfTargetMSIS, for each key
and, at SelfTargetMSIS, each guess of a nonce. -/
def LateSolvers {G : Setting} (W : Widths) (𝒜 : Adversary G) (εM εS : ℝ) : Prop := 0 ≤ εM ∧ 0 ≤ εS ∧
  ∀ j, World.rom.mlwe65 (Core.Late.toKey W (Views.toCore j (toViews 𝒜))) ≤ εM ∧
    ∀ guess, World.rom.stmsis65 (Core.Late.toSis W guess (Views.toCore j (toViews 𝒜))) ≤ εS

/-- **The second form in figures**, for the committees and counts of `JoinedFigures`. MLWE and the budget are paid once for each
key of each session. -/
def LateFigures : Prop := ∀ (N : ℕ) (C : Finset (Fin N)) (U K : ℕ) (pre : Bytes) (start : ℕ) (first : Fin U → ℕ),
  4 ≤ N → N ≤ 128 → #C = (N - 1) / 3 → 1 ≤ K → K ≤ 16 → U ≤ 2 ^ 40 →
  let G := committee N C U K pre start first
  ∀ (𝒜 : Adversary G) (qh qm : ℕ) (εM εS : ℝ), (∀ i, (𝒜 i).Calls Move.isHash qh) →
  (∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) → qh ≤ 2 ^ 128 → qm ≤ 2 ^ 64 → LateSolvers (rowOf G.f).widths 𝒜 εM εS →
  chance 𝒜 Ending.Forged ≤ forged 𝒜 + 1.004 * K * U * εM + 1.005 * (G.L + 1) * K * U * εS + 1.001 * K * U / 2 ^ 160 +
    2.001 * (qh + (2 * N + K + 10) * qm + N * U * K) / Common.q ^ 9 + (qh + qm * G.perMove) / 2 ^ 255

/-- **The same for `2^30` views, with `A ≤ 256` attempts**, in sessions of 1,024 views and so of `K ≤ 4` keys. MLWE carries the factor
`1.004 A K 2^20` and SelfTargetMSIS `1.01 A 2^30`, the budget costs at most `1.001 A K 2^-140`, and all statistical terms together
cost at most `1.02 · 2^-78` at `2^128` calls. The last part is for the game with leaves and their showing. -/
def LateAttempts : Prop := ∀ (N : ℕ) (C : Finset (Fin N)) (U K A : ℕ) (pre : Bytes) (start : ℕ) (first : Fin U → ℕ),
  4 ≤ N → N ≤ 128 → #C = (N - 1) / 3 → K * (rowOf ((N - 1) / 3)).L = 1024 → 1 ≤ A → A ≤ 256 → U ≤ A * 2 ^ 20 →
  let G := committee N C U K pre start first
  K ≤ 4 ∧ ∀ (qh qm : ℕ) (εM εS : ℝ), qh ≤ 2 ^ 128 → qm ≤ 2 ^ 64 →
  (∀ 𝒜 : Adversary G, (∀ i, (𝒜 i).Calls Move.isHash qh) → (∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) →
    LateSolvers (rowOf G.f).widths 𝒜 εM εS →
    chance 𝒜 Ending.Forged ≤ forged 𝒜 + 1.004 * A * K * 2 ^ 20 * εM + 1.01 * A * 2 ^ 30 * εS + 1.001 * A * K / 2 ^ 140 +
        1.01 * (qh + (2 * N + K + 10) * qm + N * U * K) / 2 ^ 206 + (qh + qm * G.perMove) / 2 ^ 255 ∧
      chance 𝒜 Ending.Forged ≤ forged 𝒜 + 1.004 * A * K * 2 ^ 20 * εM + 1.01 * A * 2 ^ 30 * εS + 1.02 / 2 ^ 78) ∧
  ∀ 𝒜 : Showing.Adversary G, (∀ i, (𝒜 i).Calls Showing.Move.isHash qh) →
    (∀ i, (𝒜 i).Calls (fun x => !Showing.Move.isHash x) qm) → LateSolvers (rowOf G.f).widths (Showing.toBase 𝒜) εM εS →
    Showing.chance 𝒜 Ending.Forged ≤
      forged (Showing.toBase 𝒜) + 1.004 * A * K * 2 ^ 20 * εM + 1.01 * A * 2 ^ 30 * εS + 1.02 / 2 ^ 78

/-- **The value of the locks' term.** In any valid setting the lock's field has at most `q^9` elements. So the term `lockLoss` at
`2^128` calls of `G` is above `2^-78`, and at `A 2^77` calls it is above the budget's figure `1.01 A 2^-130`. At `A 2^75` calls it
is under `A 2^-130` in each committee, for `A ≤ 256`. Paid again for each of `2^20` committees, the first figure would pass
`2^-58`. The claim evaluates the term of this proof, and shows no attack that meets it. -/
def LocksValue : Prop := (∀ G : Setting, G.Valid → Fintype.card G.F ≤ Common.q ^ 9 ∧
    (1 : ℝ) / 2 ^ 78 < Views.lockLoss G.views (2 ^ 128) ∧
    ∀ A : ℕ, 0 < A → 1.01 * (A : ℝ) / 2 ^ 130 < Views.lockLoss G.views (A * 2 ^ 77)) ∧
  ∀ (N : ℕ) (C : Finset (Fin N)) (U K A : ℕ) (pre : Bytes) (start : ℕ) (first : Fin U → ℕ), 0 < A → A ≤ 256 →
    Views.lockLoss (committee N C U K pre start first).views (A * 2 ^ 75) < (A : ℝ) / 2 ^ 130

/-- **The printed sizes**, at 25 parties with one key a session and with 16: the lots of a dealer, `perMove` and `perAsk`, the
values modulo `q` in one answer of `weights`, and the bytes in one answer of `draw`. The last part is arithmetic: the price of
one oracle for SelfTargetMSIS (`Ladder.OneOracle`) over `1025 · 2^20` solvers with `2^128` calls each, at one attempt. It is
over `2^41` times the second form's figure for the budget. At four keys a session (`1028 · 2^20` solvers) and 256 attempts it is
under the first term of the locks. -/
def Sizes : Prop := (∀ U pre first,
    let G := design U 1 pre first
    let G' := design U 16 pre first
    G.Λ = 433 ∧ G'.Λ = 6203 ∧ G.perMove = 15149673 ∧ G'.perMove = 3389268168 ∧ G.perAsk = 23490 ∧ G'.perAsk = 335070 ∧
    Nat.card (Weights G) = Common.q ^ 14506 ∧ Nat.card (Weights G') = Common.q ^ 154094 ∧ Nat.card G.Bits = 256 ^ 200704) ∧
  (1 : ℝ) / 2 ^ 98 < 1025 * 2 ^ 20 * ((2 ^ 128 + 2) ^ 2 / 2 ^ 384) ∧
  (1025 : ℝ) * 2 ^ 20 * ((2 ^ 128 + 2) ^ 2 / 2 ^ 384) < 1 / 2 ^ 97 ∧
  (2 : ℝ) ^ 41 * (1.001 / 2 ^ 140) < 1025 * 2 ^ 20 * ((2 ^ 128 + 2) ^ 2 / 2 ^ 384) ∧
  (256 : ℝ) * (1028 * 2 ^ 20 * ((2 ^ 128 + 2) ^ 2 / 2 ^ 384)) < 2 * 2 ^ 128 / Common.q ^ 9
end Freshet.Dealing.Witness
