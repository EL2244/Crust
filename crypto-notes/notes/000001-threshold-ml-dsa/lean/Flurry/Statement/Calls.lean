import Flurry.Statement.OneTargetGrid
import Common.Ladder.Statement.Published
/-! # The reductions' calls, and the step to the published SelfTargetMSIS

`Hosts` and `Setup.Calls` ask that the adversary's count of hash calls holds on all paths of its program, also after a draw of
probability 0 (`Prog.Calls`). `Setup.Adversaries` and `Setup.Figures` ask it only on the paths whose draws can occur, on any
replies to calls (`Law.Calls`). The claims here give the same counts under that weaker premise (with `qI + 1` for `qI` at the identity keys and the KEM), and join them for the reductions
that the bounds name around an adversary of the full game. They also count signatures and decapsulations, and they use the
count of calls in the step to the published form of SelfTargetMSIS.

The moves that are no hash calls are counted on all paths, as in the bounds (`Sends`, `Setup.Moves`). The adversary is classical,
except in `Setup.FewOwnCalls`. The counts around a quantum adversary are in `Setup.Solvers` for the exact solvers,
`Setup.GridSolver` for the grid and `Setup.SamplerSolvers` for samplers.

**What the count measures.** It counts calls of `H` alone. This is a parameter of hardness for SelfTargetMSIS, and for the identity
signature and the KEM as far as they run on `H`. The problems MLWE and MSIS do not read `H`, so the count is no measure of the cost
of their solvers. Work and the calls of a reduction's private oracles are not counted. A call of `G` at a new commitment costs the
simulator two private calls and none of `H`, so a solver's calls of all oracles may reach `2 q` and more. `Cost.Statement.Flurry`
counts steps, of other programs than the reductions named here, and for the bound with terms for each offer alone. -/
noncomputable section
open Common
namespace Flurry
open Finset Strong

/-- **With ideal set-up.** Take a player with at most `q` hash calls on each path whose draws can occur, on any replies, and at most
`qS` other calls on all paths. Each reduction of `IdealBound` calls `H` at most `q + 3 qS + 7` times. For up to `w` signatures,
those of `Strong.IdealBound` to SelfTargetMSIS and MSIS call it at most `q + 3 qS + 7 w` times, and those to MLWE at most
`q + 3 qS + 7 w + 7` times. -/
def IdealCalls : Prop := ∀ (G : Setting) (q qS qD v τ : ℕ) (a : Rho × Mat) (t : Vec 6 Fq), let all := fun _ : Bytes => true
  (∀ 𝒜 : Player G (Forgery G), (∀ rho A, Law.Calls Call.isHash (𝒜 rho A) q) → Sends 𝒜 qS qD v → let m := q + 3 * qS + 7
    (∀ E a1 a2, Law.Calls all (toNonce E 𝒜 τ a t) m ∧ Law.Calls all (toKey a1 a2 E 𝒜 τ a t) m) ∧
    Law.Calls all (Flurry.toSis 𝒜 τ a t) m) ∧
  ∀ w (ℬ : Player G (Many G w)), (∀ rho A, Law.Calls Call.isHash (ℬ rho A) q) → Sends ℬ qS qD v → let m := q + 3 * qS + 7 * w
    Law.Calls all (Strong.toSis ℬ τ a t) m ∧ Law.Calls all (toMsis ℬ a) m ∧ Law.Calls all (toNonce Past (wrap ℬ) τ a t) (m + 7) ∧
    ∀ a1 a2, Law.Calls all (toKey a1 a2 Past (wrap ℬ) τ a t) (m + 7)
namespace Setup
/-- **Around an adversary of the full game** with `q` hash calls and `qS` other moves, counted as above, and up to `w` signatures. The
claim covers each reduction that `bound`, `Figures`, `GridFigures` and `SamplerFigures` name. Here `c` adds the calls of the two schemes and of the
last check to the adversary's. The reductions to the identity keys and the KEM call `H` at most `c + 4 qS` times, those to MSIS
and SelfTargetMSIS `c + 6 qS` times, and those to MLWE `c + 6 qS + 7` times. The largest count is within the sum that `Figures`
caps at `2^128`. The bounds of `OneTarget` share the reductions to the identity keys, the KEM, MSIS and MLWE for a nonce, and
`OneTarget.FullCalls` counts their other two.

The numbers are computed for 128 parties and ML-DSA-65 identity keys with 814 passes, on ideal draws and beside a toy KEM, where
`qI = 1,632` (`Wit.StockBounded`). Each move is then charged `2^25.7` calls. At `2^64` moves the term for the two schemes is `2^89.7`, which
is far under the cap, and the count says nothing finer for a smaller `q`. The charge is loose: the list is paid once and the
dearest move that can be repeated is one signature, which would give about `2^74.7` (read off the game, and proved by no claim). The
standard's own expansion of nonces would add five calls to each pass, with answers of 640 bytes, which `Out` cannot hold. -/
def FullCalls : Prop := ∀ (G : Setting) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (K : Kem Bytes (fun _ => Out) PairKey)
  (S : Strings G K) (qI w q qS qD v : ℕ) (𝒜 : Adversary G I K w), 0 < G.N → Bounded I K qI → Moves 𝒜 qS qD v →
  (∀ i, Law.Calls Move.isHash (𝒜 i) q) →
  let c := q + 2 * (qI + 1) * G.N ^ 2 * (qS + 2) + 7 * w; let ℬ := toIdeal S 𝒜; let all := fun _ : Bytes => true
  (∀ p pk, Law.Calls Sum.isLeft (toEuf S 𝒜 p pk) (c + 4 * qS)) ∧ (∀ x ch, Law.Calls Sum.isLeft (toKem S 𝒜 x ch) (c + 4 * qS)) ∧
  (∀ a1 a2 τ a t, Law.Calls all (toMsis ℬ a) (c + 6 * qS) ∧ Law.Calls all (Strong.toSis ℬ τ a t) (c + 6 * qS) ∧
    Law.Calls all (toNonce Past (wrap ℬ) τ a t) (c + 6 * qS + 7) ∧ Law.Calls all (toKey a1 a2 Past (wrap ℬ) τ a t) (c + 6 * qS + 7) ∧
    (∀ Γ, Law.Calls all (toKeyGrid Γ a1 a2 Past (wrap ℬ) τ a t) (c + 6 * qS + 7)) ∧
    ∀ (f : Sampler) ε, f.Near ε → Law.Calls all (toSisBy f ℬ τ a t) (c + 6 * qS) ∧
      ∀ Γ, Law.Calls all (toKeyBy f Γ a1 a2 Past (wrap ℬ) τ a t) (c + 6 * qS + 7)) ∧
  c + 6 * qS + 7 ≤ q + mine G (2 * qS) + 7 * w + 2 * (qI + 1) * G.N ^ 2 * (qS + 2)
/-- **Signatures and decapsulations.** The list is fixed once, each party joins once, and in this game a refused Join decapsulates nothing.
So the forger against an identity key asks for at most `N + qS` signatures, and the attacker on a KEM key for at most `N`
decapsulations. At the caps of `Figures` these are `2^64 + 128`, just past the usual limit of `2^64`, and 128. There `OwnCalls` gives
more than `2^79` for both. The count follows from the moves alone, so it also holds at the shadow of a quantum adversary. Both terms `N`
are for one list: the keys are lasting, so over several lists the counts would add. A refused Join may be sent again. -/
def FewOwnCalls : Prop := ∀ (G : Setting) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (K : Kem Bytes (fun _ => Out) PairKey)
  (S : Strings G K) (w qS qD v : ℕ) (𝒜 : Adversary G I K w), Moves 𝒜 qS qD v →
  (∀ p pk, Law.Calls Sum.isRight (toEuf S 𝒜 p pk) (G.N + qS)) ∧ ∀ x ch, Law.Calls Sum.isRight (toKem S 𝒜 x ch) G.N

/-! ## The step to the published SelfTargetMSIS

The step is `Ladder.toOne` around the solver that the bound names. It keeps a table of `H`, so the claims are for classical adversaries
alone, and the headers of `Figures` and `OneTarget` give the sizes for quantum ones. Its own draws stay exact, also beside samplers,
and its work is counted neither here nor in `Cost.Statement.Flurry`. -/
/-- `P` holds under the premises of `Figures`, at the count `n = c + 6 qS` of `FullCalls`. -/
def AtCaps (P : ∀ (G : Setting) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (K : Kem Bytes (fun _ => Out) PairKey) (w : ℕ),
    Strings G K → Adversary G I K w → ℕ → Prop) : Prop :=
  ∀ (N T U : ℕ) (C : Finset (Fin N)), #C < T → T ≤ N → N ≤ 128 → let G := Rows.setting true N T U C
  ∀ (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (K : Kem Bytes (fun _ => Out) PairKey) (S : Strings G K) qI,
  S.Apart → Bounded I K qI → ∀ (w q qS qD v : ℕ) (𝒜 : Adversary G I K w), Moves 𝒜 qS qD v →
  (∀ i, Law.Calls Move.isHash (𝒜 i) q) → q + mine G (2 * qS) + 7 * w + 2 * (qI + 1) * N ^ 2 * (qS + 2) ≤ 2 ^ 128 →
  qS ≤ 2 ^ 64 → qD ≤ 2 ^ 64 → U + v ≤ 2 ^ 64 → P G I K w S 𝒜 (q + 2 * (qI + 1) * N ^ 2 * (qS + 2) + 7 * w + 6 * qS)
/-- The advantage in the published problem, with one oracle onto the challenges, and the price of the step at `n` calls. -/
def published (B : Rho × Mat → Vec 6 Fq → World.rom.Prog World.Target) (n : ℕ) : ℝ :=
  Ladder.stmsisPublished (Ladder.toOne B) + Ladder.oracleLoss n
/-- The price is at most `2^-128`, and the solver calls the oracle of the published problem at most `n + 2` times. -/
def Priced (B : Rho × Mat → Vec 6 Fq → World.rom.Prog World.Target) (n : ℕ) : Prop :=
  Ladder.oracleLoss n ≤ 1 / 2 ^ 128 ∧ ∀ A t, Law.Calls (fun _ => true) (Ladder.toOne B A t) (n + 2)
/-- `FiguresWith` at the published problem. -/
def PublishedWith (key : KeySolver) (sis : SisSolver) (ε : ℝ) : Prop := AtCaps fun G _ _ _ _ S 𝒜 n => let ℬ := toIdeal S 𝒜
  chance S 𝒜 ≤ outer S 𝒜 + 1.63 * (∑ τ ∈ range G.U, (|World.rom.mlwe65 (key Past (wrap ℬ) τ)| + published (sis ℬ τ) n)) + ε ∧
  ∀ τ, Priced (sis ℬ τ) n
/-- **The bounds of `Figures`, `GridFigures` and `SamplerFigures` at the published SelfTargetMSIS,** for classical adversaries. Each opened
offer pays the step, so it adds at most `1.63 U / 2^128` in all. This is about `2^-87.3` at `U = 2^40` and `2^-64.3` at `U = 2^63`, and near
the cap it outweighs the rest `1.01 · 2^-127` from `U = 2` on. The price falls with the square of `n`. -/
def Published : Prop := PublishedWith (toKey 25 6) Strong.toSis (1.01 / 2 ^ 127) ∧ ∀ Γ : Grid, Γ.Serves →
  PublishedWith (toKeyGrid Γ 25 6) Strong.toSis (1.01 / 2 ^ 127 + 1 / 2 ^ 260) ∧ ∀ f : Sampler, f.Near (1 / 2 ^ 512) →
    PublishedWith (toKeyBy f Γ 25 6) (toSisBy f) (1.01 / 2 ^ 127 + 1 / 2 ^ 260)
end Setup
namespace OneTarget
open Setup
/-- The classical `OneTarget.FiguresWith` at the published problem. -/
def PublishedWith (key : KeySolver) (sis : OneSolver) : Prop := AtCaps fun G _ _ _ _ S 𝒜 n => G.U ≤ 2 ^ 40 → let ℬ := toIdeal S 𝒜
  Setup.chance S 𝒜 ≤ outer S 𝒜 + 1.002 * (∑ τ ∈ range G.U, |mlweG 25.2 5.6 (key Past (wrap ℬ) τ)| + published (sis ℬ) n) +
    1.01 / 2 ^ 127 ∧ Priced (sis ℬ) n
/-- **The same for the bounds with one target,** which assume MLWE with a Gaussian secret. The step is paid once, so it adds at
most `1.002 / 2^128`. -/
def Published : Prop := PublishedWith (toKey 25.28 6 25.2 5.6) toSis ∧ ∀ Γ : Grid, Γ.Serves →
  PublishedWith (toKeyGrid Γ 25.28 6 25.2 5.6) toSis ∧ ∀ f : Sampler, f.Near (1 / 2 ^ 512) →
    PublishedWith (toKeyBy f Γ 25.28 6 25.2 5.6) (toSisBy f)
end OneTarget
end Flurry
