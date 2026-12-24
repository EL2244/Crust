import Flurry.Statement.Figures
import Flurry.Statement.Quantum
import Common.Ladder.Statement.Plant
/-! # One SelfTargetMSIS target for all keys

The game is that of `Flurry.Statement.Setup`. The bound there guesses the forged key, and so pays ML-DSA-65's MLWE and
SelfTargetMSIS once for each of the `U` opened offers. The bound of this file guesses nothing. It makes the keys uniform one at a time,
from the first to the last, and then plants one target in all of them. So it pays SelfTargetMSIS once, and `U` terms of MLWE with
a Gaussian secret (MLWE-G).

The factors of the `U` steps multiply, so each must be very near 1. Two things change for this. A step splits a Gaussian of widths
`σ₁`, `σ₂` off the hidden piece in place of a stock secret, whose factor 1.6 would enter to the power `U`. And a step pays for rounding
only the hints that use up precision, whose number `cap` the budget of one key bounds.

The adversary's hash calls enter through the rules on oracles alone, so one proof gives the classical and the quantum bound
(`Adversaries`), and `Solvers` says that the reductions are quantum programs.

**Limits.** Those of `Setup` (one list, static corruption, fresh coins), of `Ideal` (calls are counted, and work is not) and
of `Quantum` hold here too. `OneTargetGrid` prices precision and samplers.

*MLWE-G.* It is an assumption of its own for each pair of widths that `Splits` admits, and the bound pays it once for each opened
offer, so it loses the bits of `U` (40 at `2^40`). The rows take `(25.2, 5.6)`, where the stock secret has the deviation 2.58.
No claim here relates it to ML-DSA-65's own MLWE: the ladder's step `Ladder.WideGaussian` costs a distance of about 0.74 for each term at these
widths, and is void. If MLWE-G were only as hard as stock MLWE, and MLWE is the cheaper of the two problems (an estimate), this bound
would gain on `Setup.Figures` only the factor 1.63 against 1.002. `Splits` also admits secrets narrower than the stock one.

*Rows that are not wide.* On rows whose nonces are narrower than those of the specification, `Flurry.terms` also holds one term of
ML-DSA-65's MLWE for each deferred nonce, as in `Setup`.

*One list.* "All keys" are the keys of one list. Over `L` lists a sum would pay SelfTargetMSIS `L` times, 15 bits at `2^15` lists (no claim
here sums lists), and
`U` counts opened offers, so `2^40` of them are about `2^33` keys of 128 makers.

*The end.* SelfTargetMSIS has the standard's two calls of `H`. The step to the published form is paid once. `OneTarget.Published` (in `Statement/Calls.lean`) joins it to the bound for classical
adversaries, and no claim does so for quantum ones. It adds about
`2^-128` at `2^128` classical calls, and for quantum calls about `2^-59` at `2^96`, where it needs a quantum-secure permutation and
outweighs the small terms (under `2^-108` at depth `2^40`), and it is void near `2^127` quantum calls. The output `z - c g` may reach 724,452, above the 524,091 of FIPS 204's verifier, so it solves
SelfTargetMSIS at the bound 724,481 and is no ML-DSA-65 signature (`Common.Ladder.Statement.Plant`). The term `U/2^190` is a mean over a
uniform matrix. For a fixed seed it is an assumption on SHAKE128 (see `Plant`).

*Cost.* `toSis` draws all `U` shifts and planted keys before the player moves, whatever the player does. At `U = 2^40` this is
`2^40` products `A g` and about 7 PB of memory. -/
noncomputable section
open Common
namespace Flurry.OneTarget
open Classical Finset Function MeasureTheory Ladder Strong Setup
variable {G : Setting} {w : ℕ}

/-! ## The leak machine on a Gaussian secret -/
section Machine
variable (M : Machine) (σ1 σ2 : ℝ)
/-- MLWE on ML-DSA-65's matrix with a discrete Gaussian secret of widths `σ₁`, `σ₂`. -/
abbrev mlweG := World.rom.mlwe (gauss₂ σ1 σ2)
/-- The start is that of `Machine.toMlwe`, but the secret `s` of the sample is Gaussian. So the value `ν` that makes `s + ν` a Gaussian
of widths `a` around `-f` is Gaussian too. -/
def rest (e : Vec 5 ℝ × Vec 6 ℝ) : PMF Pair := gaussAt √(M.a1 ^ 2 - σ1 ^ 2) √(M.a2 ^ 2 - σ2 ^ 2) (-fracPart e)
/-- The measure holds the copy on the runs that draw `x = (ν, j)`, and its mass is the chance of `x`. -/
def opened (x : Pair × Pair) : Measure Copy :=
  (((normal 5 M.a1).prod (normal 6 M.a2)).withDensity fun e => rest M σ1 σ2 e x.1 * M.wide e x.2).map (M.copy x.2)
def opening : PMF (Pair × Pair) :=
  if h : HasSum (fun x => opened M σ1 σ2 x Set.univ) 1 then @id (PMF _) ⟨_, h⟩ else PMF.pure 0
/-- The reduction. It serves hints as `Machine.toMlwe` does, forwards calls of `H` and runs the player once. -/
def toMlwe (D : Hinted Prop) : World.rom.Distinguisher (Vec 6 Fq) := fun a b => do
  let x ← sample (opening M σ1 σ2)
  beside M.answer (D a.2 (b + image a.2 (x.1 + x.2))) (M.first, (opened M σ1 σ2 x Set.univ)⁻¹ • opened M σ1 σ2 x)
/-- The widths `σ` lie under the widths `a` that are left, and the split is smooth: `1/σ² + 1/(a² - σ²) ≤ 1/4`. -/
def Splits : Prop := 0 < σ1 ∧ 0 < σ2 ∧ σ1 < M.a1 ∧ σ2 < M.a2 ∧
  2 * M.a1 ≤ σ1 * √(M.a1 ^ 2 - σ1 ^ 2) ∧ 2 * M.a2 ≤ σ2 * √(M.a2 ^ 2 - σ2 ^ 2)
/-- A hint on a challenge other than 0 under at most `n` nonces takes the share `1/cap` or more of the precision. -/
def Caps (n cap : ℕ) : Prop := ∀ T, n * ((M.row T).σ2 ^ 2 - 4) * (1 / M.a2 ^ 2 - 1 / M.π2 ^ 2) ≤ cap
end Machine
/-- The calls for a hint on the challenge 0, or under more than `n` nonces. -/
def idle (n : ℕ) : Bytes ⊕ Ask → Bool := Sum.elim (fun _ => false) fun x => decide (x.c = 0 ∨ n < x.k)
/-- **The bridge to MLWE-G.** The player may ask for any number of hints, and the factors read `cap` alone. -/
def Bridge : Prop := ∀ M : Machine, M.Fits → ∀ σ1 σ2, Splits M σ1 σ2 → ∀ n cap, Caps M n cap →
  ∀ D : Hinted Prop, (∀ A t, Law.Calls (idle n) (D A t) 0) →
  M.chance True D ≤ rounding (cap + 1) * (mlweG σ1 σ2 (toMlwe M σ1 σ2 D) + rounding cap * M.chance False D)

/-! ## The reductions -/
/-- The last openers of the keys before the number `τ` show uniform vectors, and later keys are real. -/
def mixed (A : Mat) (τ : ℕ) : Maker := fun i _ s => if i < τ then unif _ else pure (image A s)
/-- The piece with the number `τ` has the image `t`, and its hints come from the leak machine. A hint on the challenge 0 reads no piece,
so the simulator draws it. A count of nonces above `N` is refused. -/
def leaking (A : Mat) (τ : ℕ) (t : Vec 6 Fq) : Core G (Two (fun _ : Bytes => Out) fun _ : Ask => Option Pair) where
  h y := call (Sum.inl (Sum.inl y))
  key rest K := if K.count = τ then pure (t, K) else ownKey (mixed A τ) rest K
  early := putOff
  last n i c K := if n = τ ∧ c ≠ 0 then (·, { K with off := update K.off i 0 }) <$>
      if K.off i < G.N then call (Sum.inl (Sum.inr (⟨i.2, K.off i + 1, c⟩ : Ask))) else pure none
    else ownHint n i c K
def toLeak (E : Event G) (𝒜 : Player G (Forgery G)) (τ : ℕ) : Hinted Prop := fun A t => simulate A (leaking A τ t) 𝒜 (won E)
/-- **To MLWE-G, for the key with the number `τ`.** It accepts on a win under any key. -/
def toKey (a1 a2 σ1 σ2 : ℝ) (E : Event G) (𝒜 : Player G (Forgery G)) (τ : ℕ) : World.rom.Distinguisher (Vec 6 Fq) :=
  toMlwe (G.machine a1 a2) σ1 σ2 (toLeak E 𝒜 τ)
/-- The key with the number `i` has the vector `k i`. (No number reaches `U`.) -/
def planted (A : Mat) (k : Fin G.U → Vec 6 Fq) : Maker :=
  fun i rest s => pure (if h : i < G.U then k ⟨i, h⟩ - rest else image A s)
/-- **To SelfTargetMSIS.** Each key has the high part of `t + A g` for a shift `g` of its own. The output is a signature whose point the
simulator did not set, with the shift of its key taken out of `z`. -/
def toSis (𝒜 : Player G (Many G w)) (a : Rho × Mat) (t : Vec 6 Fq) : World.rom.Prog World.Target := do
  let g ← sample (each G.U fun _ => wideShift); let k ← sample (each G.U fun j => plantedKey a.2 t (g j))
  let c := sim a.2 (solo (planted a.2 k))
  aside Own.law (play (guard c) a.2 .empty 𝒜 (readingAll c a.2 fun f _ x _ K =>
    let s : Vec 5 ℤ := (K.plant f.r.kid).elim 0 fun p => if h : p.1 < G.U then g ⟨p.1, h⟩ else 0
    (((List.ofFn fun i => ((x i).1, (x i).2.1, (f.sig i).z - scale (x i).2.2 (modq s))).find?
      fun y => K.set (y.1 ++ w1Encode y.2.1) = none).getD ([], 0, 0) : World.Target)))

/-! ## The bound -/
/-- The widths that a piece keeps, the widths of the secret of MLWE-G, and the bound on the hints of one key. -/
structure Widths where (a1 a2 σ1 σ2 : ℝ) (cap : ℕ)
def Widths.Fit (W : Widths) (G : Setting) : Prop :=
  G.Keeps W.a1 W.a2 ∧ Splits (G.machine W.a1 W.a2) W.σ1 W.σ2 ∧ Caps (G.machine W.a1 W.a2) G.N W.cap
/-- The factor of one step. -/
def Widths.step (W : Widths) : ℝ := rounding (W.cap + 1) * rounding W.cap
/-- The lattice terms for keys: MLWE-G for each key, SelfTargetMSIS once, the distance of planted keys from uniform ones, and the
chance that two key ids have one public key. An advantage of MLWE-G carries a sign, so each has its own factor. -/
def keyTerms (W : Widths) (𝒜 : Player G (Many G w)) : ℝ :=
  ∑ τ ∈ range G.U, W.step ^ τ * rounding (W.cap + 1) * mlweG W.σ1 W.σ2 (toKey W.a1 W.a2 W.σ1 W.σ2 Past (wrap 𝒜) τ) +
    W.step ^ G.U * (World.rom.stmsis65 (toSis 𝒜) + G.U / 2 ^ 190 + G.U ^ 3 / 2 ^ 15357)
/-- The terms of `Strong.terms`, with these terms for keys. -/
def terms (eS : ℝ) (W : Widths) (𝒜 : Player G (Many G w)) (qS qD v : ℕ) (r : Rules) : ℝ :=
  (if 1 < w then World.rom.msis65 (toMsis 𝒜) else 0) +
    Flurry.terms eS Past (wrap 𝒜) qS qD v (.of (r.under id (7 * w)) (mine G qS) G.N qD v) (keyTerms W 𝒜)
/-- **One-more unforgeability with ideal set-up.** -/
def IdealBound : Prop := ∀ (G : Setting) eS (W : Widths), G.Fit eS → W.Fit G →
  ∀ (w : ℕ) (𝒜 : Player G (Many G w)) qS qD v r, Sends 𝒜 qS qD v → Obeys r 𝒜 → Strong.odds 𝒜 Beyond ≤ terms eS W 𝒜 qS qD v r
variable {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey}
/-- The bound of `Setup.bound`, with these terms for keys. -/
def bound [Inhabited I.Sig] (S : Strings G K) (eS : ℝ) (W : Widths) (qI : ℕ) (𝒜 : Adversary G I K w) (qS qD v : ℕ) (r : Rules) : ℝ :=
  let r' := r.under id (2 * (qI + 1) * G.N ^ 2 * (qS + 2))
  ∑ p ∈ G.Cᶜ, I.euf World.rom.env (toEuf S 𝒜 p) + ∑ x ∈ pairs G, (K.cca World.rom.env (toKem S 𝒜 x) + failure K) +
    hashing r' (mine G (2 * qS)) (terms eS W (toIdeal S 𝒜) (2 * qS) qD v r')
/-- **Flurry is unforgeable, with one term of SelfTargetMSIS.** The game and the win are those of `Setup.Unforgeable`. -/
def Unforgeable : Prop := ∀ (G : Setting) eS (W : Widths), G.Fit eS → W.Fit G →
  ∀ (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (K : Kem Bytes (fun _ => Out) PairKey) (S : Strings G K) qI,
  S.Apart → Bounded I K qI → ∀ (w : ℕ) (𝒜 : Adversary G I K w) qS qD v (r : Rules), Moves 𝒜 qS qD v → r.Bounds Move.isHash 𝒜 →
  chance S 𝒜 ≤ bound S eS W qI 𝒜 qS qD v r
/-- The claim for a classical adversary with `q` hash calls, and for a quantum adversary with `q` quantum hash calls in `d`
layers and `h` classical ones, at its classical shadow. -/
def Adversaries : Prop := ∀ (G : Setting) eS (W : Widths), G.Fit eS → W.Fit G →
  ∀ (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (K : Kem Bytes (fun _ => Out) PairKey) (S : Strings G K) qI,
  S.Apart → Bounded I K qI → ∀ (w qS qD v q : ℕ),
  (∀ 𝒜 : Adversary G I K w, Moves 𝒜 qS qD v → (∀ i, Law.Calls Move.isHash (𝒜 i) q) →
    chance S 𝒜 ≤ bound S eS W qI 𝒜 qS qD v (.counted q)) ∧
  ∀ (𝒜 : Quantum.Attacker _ (Move G I K) Move.Reply (Output G I w)) d h, 𝒜.Caps Move.isHash 1 q d h →
    Moves 𝒜.shadow qS qD v → chance S 𝒜.shadow ≤ bound S eS W qI 𝒜.shadow qS qD v (.quantum q d h)
/-- **The two new reductions are quantum programs,** in the sense and with the counts of `Setup.Solvers`, which has the others. The solver of
SelfTargetMSIS draws its `U` shifts and keys in its first step. -/
def Solvers : Prop := ∀ (G : Setting) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (K : Kem Bytes (fun _ => Out) PairKey)
  (S : Strings G K) (qI w : ℕ), 0 < G.N → Bounded I K qI →
  let n := 8 * (G.N + 4) * (G.N ^ 2 * (qI + 1) + 6) + 42 * w; let all := fun _ : Bytes => true
  (∀ a1 a2 σ1 σ2 τ, Solves all (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) =>
    toKey a1 a2 σ1 σ2 Past (wrap (toIdeal (I := I) (w := w) S 𝒜)) τ i.1 i.2) Tables.size Tables.Same 2 n) ∧
  Solves all (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toSis (toIdeal (I := I) (w := w) S 𝒜) i.1 i.2) Tables.size Tables.Same 2 n

/-! ## The rows -/
/-- The widths for the rows of the specification at the larger budget, which it prints. -/
def atRows : Widths := ⟨25.28, 6, 25.2, 5.6, 2 ^ 28⟩
/-- **The rows meet the premises,** for up to 128 parties, and `2^40` steps have a factor under `1 + 2^-30`. -/
def RowsFit : Prop := (∀ N T U (C : Finset (Fin N)), N ≤ 128 → atRows.Fit (Rows.setting true N T U C)) ∧
  ∀ k ≤ 2 ^ 40, atRows.step ^ k * rounding (atRows.cap + 1) ≤ 1 + 1 / 2 ^ 30
/-- **The bound in numbers,** for classical adversaries, at the counts of `Setup.Figures` and up to `2^40` opened offers. Beside the identity keys,
the KEM and MSIS, a win costs MLWE-G at `(25.2, 5.6)` once for each opened offer and SelfTargetMSIS once, at a factor 1.002. -/
def Figures : Prop := ∀ (N T U : ℕ) (C : Finset (Fin N)), #C < T → T ≤ N → N ≤ 128 → let G := Rows.setting true N T U C
  ∀ (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (K : Kem Bytes (fun _ => Out) PairKey) (S : Strings G K) qI,
  S.Apart → Bounded I K qI → ∀ (w q qS qD v : ℕ) (𝒜 : Adversary G I K w), Moves 𝒜 qS qD v →
  (∀ i, Law.Calls Move.isHash (𝒜 i) q) → q + mine G (2 * qS) + 7 * w + 2 * (qI + 1) * N ^ 2 * (qS + 2) ≤ 2 ^ 128 →
  qS ≤ 2 ^ 64 → qD ≤ 2 ^ 64 → U + v ≤ 2 ^ 64 → U ≤ 2 ^ 40 → let ℬ := toIdeal S 𝒜
  chance S 𝒜 ≤ ∑ p ∈ Cᶜ, I.euf World.rom.env (toEuf S 𝒜 p) + ∑ x ∈ pairs G, (K.cca World.rom.env (toKem S 𝒜 x) + failure K) +
    (if 1 < w then World.rom.msis65 (toMsis ℬ) else 0) + 1.002 * (∑ τ ∈ range U,
      |mlweG 25.2 5.6 (toKey 25.28 6 25.2 5.6 Past (wrap ℬ) τ)| + World.rom.stmsis65 (toSis ℬ)) + 1.01 / 2 ^ 127
/-- **The bound in numbers for quantum adversaries,** at the counts of `Setup.QuantumFigures` and up to `2^40` opened offers. The factor is 1.01, on MSIS too,
the terms for the oracles are those of `Setup.QuantumFigures`, and most of the last term is the distance of the planted keys. -/
def QuantumFigures : Prop := ∀ (N T U : ℕ) (C : Finset (Fin N)), #C < T → T ≤ N → N ≤ 128 → let G := Rows.setting true N T U C
  ∀ (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (K : Kem Bytes (fun _ => Out) PairKey) (S : Strings G K) qI,
  S.Apart → Bounded I K qI → ∀ (w q d h qS qD v c : ℕ) (𝒜 : Quantum.Attacker _ (Move G I K) Move.Reply (Output G I w)),
  𝒜.Caps Move.isHash 1 q d h → Moves 𝒜.shadow qS qD v → q + h + (mine G (2 * qS) + 7 * w + 2 * (qI + 1) * N ^ 2 * (qS + 2)) ≤ c →
  d ≤ q → c ≤ 2 ^ 256 → qS ≤ 2 ^ 64 → qD ≤ 2 ^ 64 → U + v ≤ 2 ^ 64 → U ≤ 2 ^ 40 → let ℬ := toIdeal S 𝒜.shadow
  chance S 𝒜.shadow ≤ ∑ p ∈ Cᶜ, I.euf World.rom.env (toEuf S 𝒜.shadow p) +
    ∑ x ∈ pairs G, (K.cca World.rom.env (toKem S 𝒜.shadow x) + failure K) +
    1.01 * (if 1 < w then World.rom.msis65 (toMsis ℬ) else 0) + 1.01 * (∑ τ ∈ range U,
      |mlweG 25.2 5.6 (toKey 25.28 6 25.2 5.6 Past (wrap ℬ) τ)| + World.rom.stmsis65 (toSis ℬ)) +
    c ^ 3 / 2 ^ 506 + (d + 1) * c / 2 ^ 245 + 1 / 2 ^ 149
end Flurry.OneTarget
