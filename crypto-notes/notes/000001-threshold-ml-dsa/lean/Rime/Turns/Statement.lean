import Rime.Statement
import Rime.Proof.Bound.Statement.Wit
import Rime.Turns.Statement.Reductions
/-! # Rime in turns: the statement

In Rime in turns (proofs/rime-in-turns.md) the key withstands f corrupt parties. A set W of f + 1 workers signs, and the other
parties of a signer set S of T parties approve the message by one reply. This file states Theorem 1 and Corollary 1 on Rime's
own keys for f + 1 of N with N ≤ 5, at the 30 rows of Rime/Model/Rows.lean, with one K from f + 2 up to the row's own. The
claims hold for each T, and they have content for f + 1 ≤ T ≤ N. The new rows for accept bits first (proofs/rime-in-turns.md, section 5) and smaller sessions are not covered.

Read in this order: the signer (Rime/Turns/Statement/Signer.lean), the game below, the two new layers
(Rime/Turns/Statement/Reductions.lean), the reductions and the bounds. The problems are those of Rime/Statement/Problems.lean.

The game is Rime.game of Rime/Model/Protocol.lean, the inner game of Rime's proof, with key generation, certification, Recover
and sessions in full. Against the forgery game of Rime/Model/Game.lean it has these limits.
* Each use of SHAKE256 is a random oracle of its own, on typed inputs, and ExpandA is one random function of ρ.
* Steps past the caps are refused: Q_run runs, Q_g runs of the party h, Q_off offers, and Q_c commitments and Q_s sessions under
  each key. Four tests that fail only at a zero output of the hash are on.
* The adversary names rnd for identity signatures, so the term for identity keys asks more than EUF-CMA of the hedged signer.
* Requests are typed too. That S has T parties and W has f + 1, a test of (V12) on which the quorum win rests, is the type of
  the request, as are ranges and lengths. No claim frames the inputs of approval and gate on bytes.
* A link serves one Commit (Statement/Signer.lean gives an argument and no claim).
* Q_g counts the runs of a party h that is fixed before the game. In section 3 of proofs/rime.md some honest party makes at most Q_g runs.
* The description is Rime's. The form and T are fixed with the game, and no field of the description names them.
* Corruption is static. Fresh bytes are uniform and unseen, no state is copied, and each step runs whole.
* No running time is counted, only calls, and a term has content through its written reduction alone.

Left out: keys over other covers and teams with their rows (Rime/Turns/Statement/Covers.lean has their counts alone), K named
at Commit, accept bits first, adaptive corruption (Corollary 2), bound turns and copies, Theorem QT of proofs/rime-quantum.md, and
correctness: no claim says that an honest session gives a signature. -/
noncomputable section
namespace Rime.Turns
open Classical Finset Function Shared.Games Common Rime.Keygen
open Rime.Masked (setting)
variable {ρ : Row} {W : World ρ.n} {T : ℕ} {form : Form} {quorum : Bool}

/-! ## The game -/
/-- An adversary gets the honest parties' identity keys, calls the oracles and sends messages. -/
abbrev Adversary (ρ : Row) (W : World ρ.n) (T : ℕ) (form : Form) (quorum : Bool) := Attacker (signer ρ W T form quorum)
def win (strong : Bool) : Win := if strong then .strong else .released
/-- The probability that A forges. It hands in recovery data that Check accepts for the description that it named, and a
signature on a context and a message that ML-DSA-65 verifies under the key of these data. If quorum holds, it wins when fewer
than T parties are corrupt or approved the pair under this group. Otherwise it wins when the challenge input is not the pick of
a released attempt. If strong holds, it also wins by two different signatures with one challenge input. Theorem 1 (b) of proofs/rime-in-turns.md has this
for the released win alone, and beside quorum it is no strong unforgeability. -/
def forgeChance (strong : Bool) (A : Adversary ρ W T form quorum) : ℝ := (game (signer ρ W T form quorum) (win strong)).chance A
/-- A sends at most qM messages on each path, refused ones too. Approve is a message. -/
def Moves (A : Adversary ρ W T form quorum) (qM : ℕ) : Prop := Sends Call.isOra A qM
/-- A makes at most qH calls of the oracles on each path. -/
def Calls (A : Adversary ρ W T form quorum) (qH : ℕ) : Prop := ∀ keys, Law.Calls Call.isOra (A keys) qH

/-! ## The reductions

U is a set of f parties that holds the corrupt ones, i is the dealer of the piece that U misses, and r numbers the runs of key
generation of the party h. All layers but down are Rime's: upper, toDealt, toKem and toPrf are in Rime/Proof/KeyGeneration,
frame is in Rime/Statement/Reductions.lean, and Bound.whole with Bound.masked is in Rime/Proof/Bound/Statement/Terms.lean. -/
/-- The new layer for each win. -/
def down (form : Form) (U : PieceSet (setting ρ W)) : (quorum : Bool) → Down (ρ := ρ) (W := W) (T := T) form quorum
  | true => late form U | false => plain form U
/-- With gates the quorum win ends at Rime's bound for the weak win. All other cases end at the bound for the released win. -/
def weakEnd (form : Form) (quorum : Bool) : Bool := quorum && form = .gates
section
variable (U : PieceSet (setting ρ W)) (i : Fin ρ.n) (r : ℕ) (strong : Bool) (A : Adversary ρ W T form quorum)
/-- The program that plays key generation around run r, and the one that plays it without the hidden piece. -/
def runStage := (upper U i (signer ρ W T form quorum) r).run A
def dealtStage := (toDealt (signer ρ W T form quorum) U i r).run A
/-- The program that signs by simulation: the new layer, Rime's sessions with masks and pads removed, and the ideal box. -/
def boxStage := (Core.Many.toIdeal U).run ((Share.toSums U).run ((down form U quorum).run (dealtStage U i r A)))
def identityForger (l : HonestParty (setting ρ W)) := (toSigner (setting ρ W).W.identity l).run ((Shell.toEuf _).run A)
def kemDistinguisher (j : ℕ) (l : Fin W.qRun) :=
  (Tool.Hyb.toPairLate (setting ρ W).W.kem (ρ.n ^ 2) j l).run ((toKem _ (win strong) U i).run (runStage U i r A))
def prfDistinguisher (κ : HiddenKey (setting ρ W)) := (toKey (setting ρ W).W.prf κ).run ((toPrf _ (win strong) U i).run (runStage U i r A)) ()
def mlweDistinguisher := (Core.toKey (frame ρ W 480) (.claim (weakEnd form quorum))).run (boxStage U i r A)
def selfTargetSolver := (Core.toSis (frame ρ W 480)).run (boxStage U i r A)
def keyOnlyForger := rename ((Core.toMu (frame ρ W 480)).run (boxStage U i r A))
/-- The solver of MSIS for the strong win reads a short vector off two signatures. -/
def msisSolver := (Sess.toMsis _ U).run (dealtStage U i r A)

/-! ## The bound with numbers, for classical adversaries

With ε = ((f + 2) Q_h + 2^35 (Q_m + 1) + 2^86) / 2^256 and p > 0.9996, as in Rime/Statement.lean, and within Rime's caps,

  Pr ≤ (6 + Q_run / 2^15) ε + ID + Σ_r ( (1.001 Q_run + 13) ε + Σ CCA + Σ PRF + 1.51 (MLWE^p + c End) [+ MSIS] ).

The factor c is 1 for the quorum win with gates. With tags, and for the released and the strong win, it is the printed upper bound flip on
M / (M - 1): 2.16 at the stock row for 2 of 5, 1.79 at 3 of 5, and at most 3.16 at the rows of this claim. MLWE is at the law of
the pieces, which on Gaussian pieces is an instance of its own. The terms that turns add, for guesses of keys that were not sent
and for collisions of digests, are under 2 ε of the 13. The rows with Gaussian pieces and f + 1 = N, which (V1) refuses, are
left out here, so that p_pass = 1.

The terms of the machinery are larger than those of Theorem 1. Guesses of run secrets and IND-CCA stand inside the sum over
runs, where Table 3 of proofs/rime.md pays them once, so IND-CCA counts Q_g N² Q_run times. With all advantages at 0, Q_h = 2^128 and Q_m = 2^93
the bound is near 2^-121 at Q_g = 1 and Q_run = 5, near 2^-77 at Q_g = Q_run = 2^24, and above 1 at Q_g = Q_run = 2^64, within
the caps. -/
/-- The bound on M / (M - 1), in thousandths, by the kind of pieces, f + 1 and N. -/
def flip (ρ : Row) : ℕ := ((if ρ.dist = .uniform then [[2683, 2448, 2276, 2158], [2341, 2016, 1790], [2127, 1746], [1977]]
  else [[3473, 3155, 2939, 2742], [3022, 2520, 2171], [2742, 2119], [2512]]).getD (ρ.t - 2) []).getD (ρ.n - ρ.t) 4000
/-- MSIS of ML-DSA-65 at the bounds of strong unforgeability (Common.World.msis65). -/
def msisAdv (D : Mat → P (Vec 5 Fq × Vec 6 Fq)) : ℝ := Common.World.rom.msis65 fun a => D a.2
/-- End: the smaller of ST^p and NMA^p + MLWE65^p + ε. -/
def endTerm (ε : ℝ) : ℝ := min (stmsisAdv (selfTargetSolver U i r A) ^ power)
  (nmaAdv (keyOnlyForger U i r A) ^ power + stockMlweAdv (keyOnlyForger U i r A) ^ power + ε)
def runTerms (ε : ℝ) : ℝ :=
  (1001 / 1000 * W.qRun + 13) * ε + ∑ j ∈ range (ρ.n ^ 2), ∑ l : Fin W.qRun, ccaAdv W.kem (kemDistinguisher U i r strong A j l)
    + ∑ κ, prfAdv W.prf (prfDistinguisher U i r strong A κ)
    + 151 / 100 * (mlweAdv ρ.dist.exact (mlweDistinguisher U i r A) ^ power +
        (if weakEnd form quorum then 1 else (flip ρ : ℝ) / 1000) * endTerm U i r A ε)
    + if strong then msisAdv (msisSolver U i r A) else 0
end
/-- **Theorem 1 and Corollary 1, with numbers.** Bound.Fit asks that h is honest, that U holds the corrupt parties, that i
deals the piece that U misses, that there are at most 2^256 runs, and that a returned identity signature verifies. -/
def Numbers : Prop := ∀ ρ ∈ allowed, (ρ.dist = .uniform ∨ ρ.t < ρ.n) → ∀ (W : World ρ.n) T form quorum U i, Bound.Fit U i → Capped W →
  ∀ strong (A : Adversary ρ W T form quorum) qH qM, Calls A qH → Moves A qM → let ε := unit ρ qH qM
    forgeChance strong A ≤ (6 + W.qRun / 2 ^ 15) * ε + ∑ l, namedRndAdv W.identity (identityForger A l) +
      ∑ r ∈ range W.qG, runTerms U i r strong A ε
/-- The table flip bounds M / (M - 1) at each row, and its values at three rows. -/
def Figures : Prop := (∀ ρ ∈ allowed, Core.rowM ρ / (Core.rowM ρ - 1) ≤ flip ρ / 1000 ∧ flip ρ ≤ 3473) ∧
  flip stockRows[3] = 2158 ∧ flip stockRows[6] = 1790 ∧ flip gaussRows[3] = 2742

/-! ## The bound for any gains, and quantum adversaries -/
/-- A bound on the calls of one step of the signer. -/
def work (ρ : Row) : ℕ := Share.work ρ + (ρ.n + 2)
/-- What the quorum win adds to a bound x under the layer late: a collision of two digests, and a guess of a key that was
not sent. A guess of a hidden opening is inside x. -/
def added (ρ : Row) (quorum : Bool) (v : Gains) (N : ℕ) (x : ℝ) : ℝ := if quorum then
  (√(x + v.collide 2 ((Share.work ρ + 9) * (N + 2)) (1 / 2 ^ 512) + v.hideE 1 (N + 2) (1 / 2 ^ 256)) + v.hideX 1 (N + 2) (1 / 2 ^ 256)) ^ 2
  else x
/-- The right side at the gains v, for the proof's free choices y: Rime's terms of key generation (Bound.whole) around Rime's
terms of the masked form (Bound.masked), read at the adversary under the new layer. -/
def exactBound (U : PieceSet (setting ρ W)) (i : Fin ρ.n) (y : Bound.Choice) (strong : Bool) (A : Adversary ρ W T form quorum)
    (v : Gains) (qM : ℕ) : ℝ :=
  Bound.whole solvers _ (work ρ) (win strong) U i A v qM fun _ B v N => added ρ quorum v N
    (Bound.masked U y (weakEnd form quorum) ((down form U quorum).run B) (v.under (max · 2) (3 * (N + 2))) N)
def AtRows (P : ∀ (ρ : Row) (W : World ρ.n) (_ : ℕ) (_ : Form) (_ : Bool), PieceSet (setting ρ W) → Fin ρ.n → Prop) : Prop :=
  ∀ ρ ∈ allowed, ∀ W T form quorum U i, Bound.Fit U i → P ρ W T form quorum U i
/-- **Classical adversaries**, at all counts up to 2^256 runs. -/
def ClassicalBound : Prop := AtRows fun ρ W T form quorum U i => ∀ y : Bound.Choice, y.Ok →
  ∀ strong (A : Adversary ρ W T form quorum) qH qM, Calls A qH → Moves A qM →
    forgeChance strong A ≤ exactBound U i y strong A (Gains.counted qH) qM
/-- **Quantum adversaries**, with q calls in superposition in d layers, c classical calls and classical messages. There is no
form with numbers, and no witness puts the right side below 1. -/
def QuantumBound : Prop := AtRows fun ρ W T form quorum U i => ∀ y : Bound.Choice, y.Ok →
  ∀ strong (F : Bound.Foe (signer ρ W T form quorum)) q d c qM, F.Caps Call.isOra 1 q d c → Moves F.shadow qM →
    forgeChance strong F.shadow ≤ exactBound U i y strong F.shadow (Gains.quantum q d c) qM
/-- The counts of the reductions. The game answers a call by one call of a random oracle (Bound.Host). The solvers for
identity keys, ML-KEM, F and MSIS are quantum programs with counted calls, in the forms of Rime/Proof/Bound/Statement/Rows.lean.
The new layer answers a call of a hash by one call below, or by at most two calls of its own tables, with no draw and no
change of state. For N messages it makes at most 3 (N + 2) calls of the hashes below and sends at most N messages. No clause
joins it with the layers under it into one quantum program for MLWE or SelfTargetMSIS.

Profile counts calls alone. A call of the gate also reads the keys that were sent and the gates that were set, and no clause
bounds the size of these tables. RowsKey and Msis are in the weaker form Solver (Common/Hops/Statement/Solver.lean), which hides
the routine and asks nothing of private tables. RowsKey counts the distinguisher for ML-KEM that draws all its seeds first.
No clause counts the calls of selfTargetSolver, keyOnlyForger or kemDistinguisher. -/
def Solvers : Prop := Bound.Host ∧ AtRows fun ρ W T form quorum U i =>
  (∀ r, Bound.RowsKey (signer ρ W T form quorum) (work ρ) U i r ∧ Bound.AsksKey (signer ρ W T form quorum) (work ρ) U i r ∧
    Bound.Msis (signer ρ W T form quorum) (work ρ) U i r) ∧
  let L := down (T := T) form U quorum
  L.Profile Dealt.Call.isOra Dealt.Call.isOra (max · 2) ∧ ∀ B N, Sends Dealt.Call.isOra B N →
    L.Own Dealt.Call.isOra (onBelow Dealt.Call.isOra) B (3 * (N + 2)) ∧ Sends Dealt.Call.isOra (L.run B) N
/-- **The purpose of the approval keys.** Under renamed F the approval key is read from F at the purpose 15 and the counter p,
and each use other than a tag is read as from F. The term for renamed F is the advantage against F of the same distinguisher,
with its calls exchanged. -/
def Purposes : Prop := ∀ F : Prf,
  (∀ K p lab, 1 ≤ p → B.take 32 ((renamed F).use K (.tag (4 + p) lab) : B 80) = (F K 15 p lab).cut 0 32) ∧
  (∀ K (u : Use), (∀ c lab, u ≠ .tag c lab) → (renamed F).use K u = F.use K u) ∧
  ∀ D, prfAdv (renamed F) D = |Common.prf Env.closed (fun K (x : ℕ × ℕ × Dig) => pure (F K x.1 x.2.1 x.2.2))
    (((fun b => b = true) <$> D.via blocks).via fun
      | .inl e => e.elim | .inr x => call (Sum.inr ((exchange (x.1, x.2.1)).1, (exchange (x.1, x.2.1)).2, x.2.2)))|
end Rime.Turns
