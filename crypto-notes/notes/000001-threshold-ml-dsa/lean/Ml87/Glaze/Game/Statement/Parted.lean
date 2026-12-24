import Ml87.Glaze.Game.Statement.Twists
-- A copy of `Glaze.Game.Statement.Parted` at the constants of ML-DSA-87.
/-! # Glaze: the joined bounds, with solvers that draw one part for a call

The bounds of `Statement/All`, `Streams`, `Closed`, `ClosedCode` and `InNumbers`, with the same numbers, ideal parts and limits. `G` is called as in `Statement/EngineParts`, and the
other oracles as in `Statement/Cuts`. Each claim covers the game of `All` (`seeded`) and the game of `Streams` (`streamed`). Unfolded, a claim on `F.Bound n k f` reads
`forgery r A ≤ total r A m q (F.loss n + f C Qr (hardness U (solverParts C n Qr U j (F.direct C (reduce r A)))))` for each adversary `A` within the counts.

**Draws for a call.** A *small* call is one of an oracle, or of `G` for a commitment or a part. On the written rows and for cuts into light parts, it costs the key-only forger one
hash call, one draw of at most `2¹⁹` bits or one Gaussian pair (`FewDraws`), and so it does the other solvers (with `OneDraw`). For a part of a twist the claim stops at the forger over the check and
leaves out the toss of an attempt. The bounds themselves hold for all fair cuts. The largest parts are `n₀` on the tape of tries (487,424 bits), the matrix (329,728), the columns of a
block (216,832) and the weights of the argument (177,100). The adversary pays one block of cSHAKE256 for a call, so the factor on work is up to 448 if the solver draws by cSHAKE256 too. At the caps of
`InNumbers` the draws are under `2¹⁴⁷` bits for Glaze's oracles and `2¹⁹⁸` bits for `G`, whose calls for whole values are weighed (`Weighed`).
**What binds.** For scale, read an advantage against MLWE as these draws, at one gate for a bit, over `2^242.8` gates, as `InNumbers` does. Then Glaze's oracles give `2^-95.8` at the caps, and `G` gives `2^-44.8`. Calls of `G`
pass `2⁻⁶³` from about `2¹⁶²` calls on, where whole answers pass it from `2¹⁴⁷`. At `2¹⁸` gates for a block (the price of a hash call in Table 1 of
security/margins.md, model Gates) these read `2⁻⁸⁸`, `2^-36.9` and `2¹⁵⁴` (all computed). For the same count of calls
the argument at 192 bits binds first: its term `Q/2^191.8` is `2^-63.8` at `2¹²⁸` calls and `2^-11.8` at `2¹⁸⁰`, and it passes 1 at `2¹⁹²`, whatever the width of the key.
**All other work is in no claim.** The figures are by reading, at the caps. The first call for a twist under the tag of a pool makes the toss of its attempt: `N` twists
(up to `2^27.2` bits), up to 64 hash calls, and rarely up to `2¹⁹` rounds. Before Prove and Answer on scored blocks the forger may read `2^103.8` bits of twists whole, and its loops draw up to `2¹⁰⁵`
bits and `2⁸⁸` Gaussian pairs. At the start the lattice solvers draw an open deal (up to `2^33.8` Gaussian values, and `2^41.9` additions for its estimates) and `2^N` noise keys. The factor 448 counts
draws alone. A small call for the noise of a group with a corrupt member reads a sum of pieces, which the programs as written form at each call. This takes up to `2^31.4` additions at 17 of 25, or
`2^159.4` at `2¹²⁸` calls, and a table of all such sums takes `2^41.9` additions once. The last reductions, in `hardness`, pass hash calls on. Messages on which a party of the engine
opens or reads a toss cost whole tosses and 128 matrices, about `2¹⁰⁶` entries. The solvers for the engine, the PRF and the hash run the parties and the dealer, who read whole answers:
`2^111.2` bits on tapes of tries, `2^119.4` bits in Score and `2^95.6` bits in Pool1, which read before their checks (`2^31.6` bits for each request of a pool,
whose number `InNumbers` alone caps), and up to 3,850,756 vectors for a deal, whose check on all sets takes, with zero terms skipped, `2^56.3`
additions at 17 of 25. Time is not counted.
`Witness/Parts` shows that an honest run signs in the first game with a positive chance, as `Witness/WireSigns` does, and that three calls forge if no deal is made. No run on streams is shown. -/
noncomputable section
namespace Glaze.Game.OnParts
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine
open Finset hiding image
open MoulinUnaided.EngineWire (Suite Asks naming guesses)
variable {Γ : Setting}

/-- A form of the game: a protocol over ideal coins, its caps, the loss of the reduction `direct` to direct draws and an ideal dealer, and the calls for a twist. -/
structure Form (ω : Cut Γ.R.Word) (D : Draws Γ.Δ Γ.R) : Type 1 where
  (P : Above Γ) (M : Numbers → ℕ → Model P.scheme) (loss : Numbers → ℝ) (twist : P.O → Bool)
  (direct : Finset (Party Γ.ρ) → Adversary P.scheme (Forgery (types Γ)) → Spinner ω D.scheme (Forgery (types Γ)))
/-- The game of `Statement/All`, and that of `Statement/Streams`. -/
def seeded (ω : Cut Γ.R.Word) (D : Draws Γ.Δ Γ.R) (oneKey : Bool) (d : ℕ) : Form ω D :=
  ⟨_, All.partedModel ω D oneKey d, (seedLoss · d Γ.ρ.N), (·.1 matches .inl (.inr (.inl (.inr (.tossOut ..))))), fun C => All.unseededParts C⟩
def streamed (ω : Cut Γ.R.Word) {P : Routine Γ.Δ Γ.R} (N : Tapes P.draws) (τ : Cut N.Tape) (oneKey : Bool) (d : ℕ) : Form ω P.draws :=
  ⟨_, Streams.partedModel ω N τ oneKey d, fun n => seedLoss n d Γ.ρ.N + (n.q + n.qM) / 2 ^ 256,
    (·.1 matches .inl (.inl (.inr (.inl (.inr (.tossOut ..)))))), fun C => Streams.unstreamedParts C⟩
/-- A claim on both forms, with at most `d` deals, for each fair reader and all fair cuts of its tape and of the word of a twist. -/
def Both (P : Routine Γ.Δ Γ.R) (d : ℕ) (claim : ∀ {ω}, Form ω P.draws → Prop) : Prop := ∀ (ω : Cut Γ.R.Word) oneKey, ω.Fair Γ.R.law →
  claim (seeded ω P.draws oneKey d) ∧ ∀ (N : Tapes P.draws) (τ : Cut N.Tape), N.Fair → τ.Fair N.law → claim (streamed ω N τ oneKey d)
variable {ω : Cut Γ.R.Word} {D : Draws Γ.Δ Γ.R} (F : Form ω D) (n : Numbers)
/-- A claim for all adversaries with `r` runs of the engine, `m` messages to its honest parties and `q` weighed calls of `G`. `B` is the forger over ideal coins, an ideal
dealer and direct draws. -/
def Form.Each (claim : ∀ C R Qr (Φ : Suite (setup Γ C R)) (_r : ℕ) (_ : Attacker (F.M n Qr) Φ) (_m _q : ℕ)
    (_B : Spinner ω D.scheme (Forgery (types Γ))), Prop) : Prop := ∀ C R Qr (Φ : Suite (setup Γ C R)) r (A : Attacker (F.M n Qr) Φ) m q,
  Asks A m q → Weighed A q → Counted A n.q n.qM → claim C R Qr Φ r A m q (F.direct C (reduce r A))
/-- The bound `f` on the advantages at the end stands beside the loss of the form and inside the terms of the engine. The key-only forger makes at most `k` hash calls. -/
def Form.Bound (k : ℕ) (f : Finset (Party Γ.ρ) → ℕ → ℝ → ℝ) : Prop := F.Each n fun C _ Qr _ r A m q B => ∀ (U : PieceSet Γ.ρ) j, C ⊆ U.1 →
  forgery r A ≤ total r A m q (F.loss n + f C Qr (hardness U (solverParts C n Qr U j B))) ∧ ∀ o x, Law.Calls (fun _ => true) (solverParts C n Qr U j B o x) k
/-- **All steps around each bound** on the chance over ideal coins, as `All.Around`. -/
def Around : Prop := ∀ (Γ : Setting) (P : Routine Γ.Δ Γ.R) e d (n : Numbers), Γ.ρ ∈ rows → Γ.Δ.OnRows → Γ.Δ.Sound n.R → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e →
  Both P d fun F => F.Each n fun C _ Qr _ r A m q B => #C < Γ.ρ.T → let B := P.draws.recast (wholeTwists B)
    Counted₃ n B ∧ ∀ x, advantage₃ C n Qr B ≤ x →
    forgery r A ≤ total r A m q (F.loss n + redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price e) x)
/-- **Unforgeability**, as `All.Secure` and `Streams.Secure`. -/
def Secure : Prop := ∀ (Γ : Setting) (P : Routine Γ.Δ Γ.R) e d (n : Numbers), Γ.Specified n → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e → n.total ≤ 2 ^ 180 →
  Both P d fun F => F.Bound n (n.extracted.realized.calls + (64 * (n.L + 1) + 2) * n.Qa) fun C Qr x =>
    redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price e) (n.inPrint Qr x)
/-- **With a named dealer and a written sampler**, as `ClosedAll`. -/
def ClosedAll : Prop := AtCounts fun Γ n => ∀ (P : Routine Γ.Δ Γ.R) d, P.Meets (2 ^ (-44.4 : ℝ)) →
  Both P d fun F => F.Bound n (n.total + 2 ^ 22 * n.Qa) fun C Qr x =>
    redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price (2 ^ (-44.4 : ℝ))) (n.inPrint Qr x)
/-- **In print**, as `ClosedPrinted`. -/
def ClosedPrinted : Prop := AtCounts fun Γ n => ∀ P : Routine Γ.Δ Γ.R, P.Meets (2⁻¹ ^ 44) →
  Both P 256 fun F => F.Bound n (n.total + 2 ^ 22 * n.Qa) fun _ Qr x => 2⁻¹ ^ 290 + n.Qa / 2 ^ 204 +
    1.072 * (n.total / 2 ^ (191.8 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 165) ^ (1 - 1 / 16384 : ℝ) +
    2 ^ (0.53 : ℝ) * 1.1 * max (2⁻¹ ^ 192) (x + n.Qa / 2 ^ 272 + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513)
/-- A claim on the programs of the code, for each row, list of sets and counts within the caps. The cut is that of the printed rotation. -/
def ForCode (claim : ∀ (Γ : Setting) (_ : Numbers) (_ : Routine Γ.Δ Γ.R) (_ : Cut Γ.R.Word), Prop) : Prop := ∀ reciprocal root, Starts reciprocal root →
  ∀ ρ ∈ rows, ∀ L Qa Qs q qM, Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → claim (ρ.written L) (.proved Qa Qs q qM) ((ρ.written L).Δ.code reciprocal root) vectors
/-- **For the programs of the code**, as `ClosedCode` and `Streams.Closed`. -/
def ClosedCode : Prop := ForCode fun _ n P _ => n.total ≤ 2 ^ 180 → ∀ d, Both P d fun F => F.Bound n (n.total + 2 ^ 22 * n.Qa) fun C Qr x =>
  redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price (2 ^ (-44.4 : ℝ))) (n.inPrint Qr x)
/-- The advantages in the terms of the engine and its channels, as `Game.engineAdvantages`. -/
def engineAdvantages {P : Above Γ} {M : Model P.scheme} {C R} {Φ : Suite (setup Γ C R)} (r : ℕ) (A : Attacker M Φ) (m q : ℕ) : ℝ :=
  let K := (draw (M := M)).after layout; let ν := naming OnWire.limits (setup Γ C R)
  (MoulinUnaided.Engine.Shared.trapdoorTerms ν (rules r) K (compile A) - 128 * ν.cover.card / 2 ^ 294) +
    Moulin.Engine.factor r * (MoulinUnaided.Engine.Shared.hidingTerms ν (rules r) K (compile A) - r * 2 ^ (-135 : ℝ)) +
    (cost (rules r) ((rest C R M).after layout) A m q - guesses Φ m q)
/-- The bound in numbers, with `ε` for the terms that are no advantages. -/
def Form.InNumbers (ε : ℝ) : Prop := F.Each n fun C _ Qr Φ r A m q B => ∀ (U : PieceSet Γ.ρ) j, C ⊆ U.1 →
  n.total ≤ 2 ^ 128 → Qr ≤ 2 ^ 64 → r ≤ 2 ^ 64 → m ≤ 2 ^ 72 → q ≤ 2 ^ 180 → Fintype.card Φ.Tag = 2 ^ 256 →
  forgery r A ≤ ε + engineAdvantages r A m q +
    1.0003 * (2 ^ (0.53 : ℝ) * 1.1 * max (2⁻¹ ^ 192) (hardness U (solverParts C n Qr U j B) + 2⁻¹ ^ 199)) ∧
  ∀ o x, Law.Calls (fun _ => true) (solverParts C n Qr U j B o x) (2 ^ 128 + 2 ^ 94)
/-- **The bound in numbers**, as `InNumbers` and `OnStreams`, with the caps and the one premise that these state. -/
def InNumbers : Prop := ForCode fun _ n P ω => ∀ oneKey, (seeded ω P.draws oneKey 256).InNumbers n (2⁻¹ ^ 63) ∧
  (streamed ω (Streams.tries P) (Streams.triesCut P) oneKey 256).InNumbers n (2⁻¹ ^ 63 + 2⁻¹ ^ 127)
/-- All answers are light at `2¹⁹` bits. The key-only forger answers a small call by one such draw or one hash call, unless it asks for a part of a twist. The forger
over the check answers each small call by one such draw or one oracle call, beside reading the toss of an attempt, for which `t` stands. -/
def Form.FewDraws : Prop := (∀ z, Light (2 ^ 19) (F.P.ν z)) ∧ ∀ C R n Qr (Φ : Suite (setup Γ C R)) r,
  let B (A : Attacker (F.M n Qr) Φ) := F.direct C (reduce r A)
  (∀ (U : PieceSet Γ.ρ) j o x, Frugal (2 ^ 19) (isSmall (!F.twist ·)) (fun _ => true) fun A => solverParts C n Qr U j (B A) o x) ∧
  ∀ (t : B32 → ℕ → Option (Party Γ.ρ → Twist Γ.R)) x, Frugal (R' := Move.Reply) (2 ^ 19) (isSmall fun _ => true) Move.isOracle fun A =>
    (overCheck C n.Qa n.Qs Qr (overBoard C n.Qa n.Qs Qr (B A)) x).via fun | .ideal none (.twist id k) => pure (some (t id k)) | y => call y
/-- **The draws for one call**, in the written setting and for each cut of the tape into light parts, such as those of the tape of tries for the printed programs
and those of a tape of bytes. -/
def FewDraws : Prop := ∀ ρ ∈ rows, ∀ L oneKey d, let Γ := ρ.written L; (∀ D : Draws Γ.Δ Γ.R, (seeded vectors D oneKey d).FewDraws) ∧
  (∀ (P : Routine Γ.Δ Γ.R) (N : Tapes P.draws) (τ : Cut N.Tape), (∀ i, Light (2 ^ 19) (τ.β i)) → (streamed vectors N τ oneKey d).FewDraws) ∧
  (∀ σ i, Light (2 ^ 19) ((Streams.triesCut (Γ := Γ) (Γ.Δ.programs σ)).β i)) ∧ ∀ k i, Light 1088 ((Cut.blocks k).β i)

end Glaze.Game.OnParts
