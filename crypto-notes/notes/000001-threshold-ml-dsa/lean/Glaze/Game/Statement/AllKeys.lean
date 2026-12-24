import Glaze.Game.Statement.EngineKeys
import Glaze.Game.Statement.InNumbers

/-! # Glaze: the joined bounds, with matrices, channel keys, pads and names from the key

The bounds of `Statement/All`, `Streams`, `Closed`, `ClosedCode` and `InNumbers` in the game of `Statement/EngineKeys`, with the same numbers, ideal parts and limits but for
those that this game removes. Each claim covers the game of `All` (`seeded`) and the game of `Streams` (`streamed`). `G` is called as in `Statement/EngineParts`, and the other
oracles give whole answers.

`keyLoss` is the price of the new steps. The proof in proofs/glaze.md bounds the mass of a value of `t₁` by `2⁻⁸⁹⁰`, given the other pieces and the estimates.
Here it is `R 2⁻¹⁰⁰⁰`, given the
matrix alone. That proof counts the pairs of honest parties, and here all `N²` pairs count. The loss for the dealer's seeds is paid twice more, once for each guess.
The limits on work and advice are those of `EngineKeys` and `InNumbers`. The run and the controls for this game are in `Witness/Keys`. Those of the other files are not stated
for it. -/
noncomputable section
namespace Glaze.Game.OnKeys
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine
open Finset hiding image
open MoulinUnaided.EngineWire (Suite Wider naming guesses)
variable {Γ : Setting}

/-- A form of the game: a protocol over ideal coins, its caps, its pair keys, its number of deals, and the reduction to direct draws and an ideal dealer with
its loss. -/
structure Form (D : Draws Γ.ρ Γ.R) : Type 1 where
  (P : Above Γ) (M : Numbers → ℕ → Model P.scheme) (pair : P.S.State → Party Γ.ρ → B32) (d : ℕ) (loss : Numbers → ℝ)
  (direct : Finset (Party Γ.ρ) → Adversary P.scheme (Forgery (types Γ)) → Adversary D.scheme (Forgery (types Γ)))
/-- The game of `Statement/All`, and that of `Statement/Streams`. -/
def seeded (D : Draws Γ.ρ Γ.R) (oneKey : Bool) (d : ℕ) : Form D :=
  ⟨_, All.model D oneKey d, (·.1.1.1.1.2.2.pair), d, (seedLoss · d Γ.ρ.N), fun C => All.unseeded C⟩
def streamed {P : Routine Γ.ρ Γ.R} (N : Tapes P.draws) (oneKey : Bool) (d : ℕ) : Form P.draws :=
  ⟨_, Streams.seededModel N oneKey d, (·.1.1.1.1.2.2.pair), d, fun n => seedLoss n d Γ.ρ.N + (n.q + n.qM) / 2 ^ 256,
    fun C A => Streams.unstreamed (Streams.unseeded C A)⟩
/-- A claim on both forms, with at most `d` deals, for each fair reader. -/
def Both (P : Routine Γ.ρ Γ.R) (d : ℕ) (claim : Form P.draws → Prop) : Prop :=
  ∀ oneKey, claim (seeded P.draws oneKey d) ∧ ∀ N : Tapes P.draws, N.Fair → claim (streamed N oneKey d)
/-- **Both forms keep what `ToCoins` asks.** -/
def Kept : Prop := ∀ (Γ : Setting) (P : Routine Γ.ρ Γ.R) d (n : Numbers), Γ.ρ ∈ rows → Γ.Δ.Sound n.R → Both P d fun F => Even F.P F.pair ∧
  ∀ h, Spread F.P h (n.R * h / 2 ^ 1000 + seedLoss n d Γ.ρ.N) ∧ ∀ C R Qr, #C < Γ.ρ.T →
    Hides F.P (F.M n Qr) C R F.pair n.q h (Γ.ρ.N ^ 2 * (n.q + h + Γ.ρ.N ^ 2) / 2 ^ 256 + seedLoss n d Γ.ρ.N)
/-- Names, early reads under the key's seed, guesses of pair keys, and the dealer's seeds twice. -/
def keyLoss (n : Numbers) (d N r m q h : ℕ) : ℝ := nameLoss r m q h + (n.R * h / 2 ^ 1000 + 2 * h / 2 ^ 512) +
  N ^ 2 * (n.q + 2 * h + 2 * N ^ 2) / 2 ^ 256 + 2 * seedLoss n d N
variable {D : Draws Γ.ρ Γ.R} (F : Form D) (n : Numbers)
/-- A claim for all adversaries within the counts. `B` is the forger over ideal coins, an ideal dealer and exact draws, and `Bound x` puts the terms of the engine and
its channels, the loss of the form and `keyLoss` around `x`. -/
def Form.Each (claim : ∀ (_C : Finset (Party Γ.ρ)) (_Qr : ℕ) (_B : Adversary (scheme₃ Γ) (Forgery (types Γ))) (_Bound : ℝ → Prop), Prop) : Prop :=
  ∀ C R Qr (Φ : Suite (setup Γ C R)) (Ψ : Wider Φ) (Ξ : Widest Ψ) r T (A : Attacker (F.M n Qr) Φ) m q h, Counts T A m q h n.q n.qM →
  claim C Qr (D.recast (F.direct C (reduce Ξ F.pair r T A))) fun x =>
    forgery Ξ F.pair r T A ≤ total Ξ F.pair r T A m q (F.loss n + x) + keyLoss n F.d Γ.ρ.N r m q h
/-- The bound `f` on the advantages at the end. The key-only forger makes at most `k` hash calls. -/
def Form.Bound (k : ℕ) (f : Finset (Party Γ.ρ) → ℕ → ℝ → ℝ) : Prop := F.Each n fun C Qr B Bound => ∀ (U : PieceSet Γ.ρ) j, C ⊆ U.1 →
  Bound (f C Qr (hardness U (solver C n Qr U j B))) ∧ ∀ o x, Law.Calls (fun _ => true) (solver C n Qr U j B o x) k
/-- **All steps around each bound** on the chance over ideal coins, as `All.Around`. -/
def Around : Prop := ∀ (Γ : Setting) (P : Routine Γ.ρ Γ.R) e d (n : Numbers), Γ.ρ ∈ rows → Γ.Δ.Sound n.R → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e →
  Both P d fun F => F.Each n fun C Qr B Bound => #C < Γ.ρ.T →
    Counted₃ n B ∧ ∀ x, advantage₃ C n Qr B ≤ x → Bound (redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price e) x)
/-- **Unforgeability**, as `All.Secure` and `Streams.Secure`. -/
def Secure : Prop := ∀ (Γ : Setting) (P : Routine Γ.ρ Γ.R) e d (n : Numbers), Γ.Specified n → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e → n.total ≤ 2 ^ 180 →
  Both P d fun F => F.Bound n (n.extracted.realized.calls + (64 * (n.L + 1) + 2) * n.Qa) fun C Qr x =>
    redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price e) (n.inPrint Qr x)
/-- **With a named dealer and a written sampler**, as `ClosedAll`. -/
def ClosedAll : Prop := AtCounts fun Γ n => ∀ (P : Routine Γ.ρ Γ.R) d, P.Meets (2 ^ (-44.25 : ℝ)) →
  Both P d fun F => F.Bound n (n.total + 2 ^ 22 * n.Qa) fun C Qr x =>
    redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price (2 ^ (-44.25 : ℝ))) (n.inPrint Qr x)
/-- **In print**, as `ClosedPrinted`. -/
def ClosedPrinted : Prop := AtCounts fun Γ n => ∀ P : Routine Γ.ρ Γ.R, P.Meets (2⁻¹ ^ 44) →
  Both P 256 fun F => F.Bound n (n.total + 2 ^ 22 * n.Qa) fun _ Qr x => 2⁻¹ ^ 219 + n.Qa / 2 ^ 204 +
    1.053 * (n.total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 162) ^ (1 - 1 / 16384 : ℝ) +
    2 ^ (0.56 : ℝ) * 1.55 * max (2⁻¹ ^ 192) (x + n.Qa / 2 ^ 272 + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513)
/-- A claim on the programs of the code, for each row, list of sets and counts within the caps. -/
def ForCode (claim : ∀ (Γ : Setting) (_ : Numbers) (_ : Routine Γ.ρ Γ.R), Prop) : Prop := ∀ reciprocal root, Starts reciprocal root →
  ∀ ρ ∈ rows, ∀ L Qa Qs q qM, Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → claim (ρ.written L) (.proved Qa Qs q qM) (programs ρ (.printed ρ reciprocal root))
/-- **For the programs of the code**, as `ClosedCode` and `Streams.Closed`. -/
def ClosedCode : Prop := ForCode fun _ n P => n.total ≤ 2 ^ 180 → ∀ d, Both P d fun F => F.Bound n (n.total + 2 ^ 22 * n.Qa) fun C Qr x =>
  redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price (2 ^ (-44.25 : ℝ))) (n.inPrint Qr x)
/-- The advantages in `total`: `8192 + 262 r` against ring-LWE and module-LWE of the engine, one against the PRF and one against the hash. All else is taken out. -/
def engineAdvantages {P : Above Γ} {M : Model P.scheme} {C R} {Φ : Suite (setup Γ C R)} {Ψ : Wider Φ} (Ξ : Widest Ψ)
    (pair : P.S.State → Party Γ.ρ → B32) (r : ℕ) (T : Early M Φ) (A : Attacker M Φ) (m q : ℕ) : ℝ := total Ξ pair r T A m q 0 - (128 * #(naming OnWire.limits (setup Γ C R)).cover / 2 ^ 294 +
  Moulin.Engine.soundnessError r + Moulin.Engine.factor r * (r * 2 ^ (-135 : ℝ)) + guesses Φ m q)
/-- The bound in numbers, with `ε` for the terms that are no advantages. -/
def Form.InNumbers (ε : ℝ) : Prop := ∀ C R Qr (Φ : Suite (setup Γ C R)) (Ψ : Wider Φ) (Ξ : Widest Ψ) r T (A : Attacker (F.M n Qr) Φ) m q h
  (U : PieceSet Γ.ρ) j, Counts T A m q h n.q n.qM → C ⊆ U.1 → n.total ≤ 2 ^ 128 → Qr ≤ 2 ^ 64 → r ≤ 2 ^ 64 → m ≤ 2 ^ 72 → q ≤ 2 ^ 180 → h ≤ 2 ^ 128 →
  Fintype.card Φ.Tag = 2 ^ 256 → let B := solver C n Qr U j (D.recast (F.direct C (reduce Ξ F.pair r T A)))
  forgery Ξ F.pair r T A ≤ ε + engineAdvantages Ξ F.pair r T A m q + 1.0003 * (2 ^ (0.56 : ℝ) * 1.55 * max (2⁻¹ ^ 192) (hardness U B + 2⁻¹ ^ 199)) ∧
  ∀ o x, Law.Calls (fun _ => true) (B o x) (2 ^ 128 + 2 ^ 94)
/-- **The bound in numbers**, as `InNumbers` and `OnStreams`, with their caps and their one premise, and with `2¹²⁸` calls and early points of the five oracles. The new
steps add `2⁻¹¹⁷`. -/
def InNumbers : Prop := ForCode fun _ n P => ∀ oneKey, (seeded P.draws oneKey 256).InNumbers n (2⁻¹ ^ 63 + 2⁻¹ ^ 117) ∧
  (streamed (Streams.tries P) oneKey 256).InNumbers n (2⁻¹ ^ 63 + 2⁻¹ ^ 117 + 2⁻¹ ^ 127)

end Glaze.Game.OnKeys
