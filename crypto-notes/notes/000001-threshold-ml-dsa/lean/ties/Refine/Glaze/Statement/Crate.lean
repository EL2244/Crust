import Refine.Glaze.Statement.Untailed
import Refine.Glaze.Statement.Steered
import Refine.Glaze.Statement.Recoded
import Refine.Glaze.Statement.CarriedMore
import Refine.Glaze.Statement.Chunks
import Refine.Glaze.Statement.Written
/-! # The game with the crate's steering, verifier and proof bytes

This file joins Bytes, Pairs, Chunks, Untailed, Steered and Recoded, which are best read after Carried and in this order. No code
is refined in the bounds, and they hold for classical adversaries at 12 of the crate's 81 rows. The signers run the text of Steps
on whole streams of one random table h. They read h at each label but three (glaze/pads, glaze-proof/block-coins and
glaze-proof/nonce), they digest leaves, steer and verify proofs by the text of the crate's programs, and
they write proofs in the crate's bytes. The form of K is the reduction's, and Statement/InBytes gives such a K for each prover that writes these bytes. Keys hold no list, and steering reads no file. The adversary names streams, sees L bytes
of each, and sees the reason of each refusal. In the bounds it names how much it reads of a stream of coefficients, as in
Statement/Chunks. It also calls the typed oracles (SHAKE256, the pads and the prover's points at seeds), and q counts these calls.

These parts still come from K and the game: the prover (blockCommit, leaf and prove, with its secrets at typed points and 43
challenges that no stream shows), the verifier of signatures, SHAKE256 as an oracle with 256 bytes, the pads of the coins,
kappa^-1 and phi, the dealer with a matrix apart from its seed, and the ideal coins. The test of pair keys in Pool1 is left out. The host and the other limits are those of
Statement/Carried, Bytes, Pairs and Chunks. The reduction parses by choice, and it samples conditional laws for which no
program is given.

* **The prover.** The crate's prover is no part of this game, and the secrecy of the key rests on the game's prover alone. A prover
  that sends kappa meets all claims on the code. Calls does not fit the crate's prover as it stands. It asks the proof for
  one chosen witness of several, and a stop after 2^20 tries of the work. No claim covers another choice.
* **Cost.** Calls are counted, and time is not. L is free, and the solver draws L bytes for each stream that is named (3 L at a
  toss). One rotation needs L above 2^18. Against 136 bytes a call, 3 L bytes are 12.5 bits there, 23.5 bits at L = 2^29 and
  34.5 bits at L = 2^40.
* **cSHAKE256** is one table, of which no bound speaks. Its labels are not separate streams above 255 or at the empty label, which
  no signer reads.
* **Progress.** Argument.Welcomes shows that the verifier accepts the prover's proofs unless the work runs out of tries, and Relayed that a session signs on typed
  tables, at one row with a zero key. No claim shows that a signer answers on streams, and no control wins under ClosedCrate's
  dealer. -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function glaze
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup}

/-- The functions K with proofs in the crate's bytes, the text of its verifier, and its steering. -/
def Funs.crate (K : Funs Y) : Funs Y := (K.recode (Argument.accepts · Argument.level192)).steered
/-- The adversary of the game on streams, with masks of 80 bits. -/
def Funs.reduced (K : Funs Y) (A : Reader Y) := toModel K (recoded K.φ (filled A))
/-- At most q calls of oracles, w of them at the label of the coefficients, and M moves. -/
def Reader.Counted (A : Reader Y) (q w M : ℕ) : Prop :=
  ∀ x, Common.Law.Calls Sum.isLeft (A x) q ∧ Common.Law.Calls Asked.isWeight (A x) w ∧ Common.Law.Calls Sum.isRight (A x) M
/-- The same for an adversary that reads chunks. -/
def Funs.thin (K : Funs Y) (A : Chunker Y) := toModel K (recoded K.φ (thinned A))
/-- Calls that cost q in all, and M moves. -/
def Chunker.Counted (A : Chunker Y) (q M : ℕ) : Prop := ∀ x, CostsAtMost Asked₈.cost (A x) q ∧ Common.Law.Calls Asked₈.isMove (A x) M

/-- **The crate's programs give way to the game's**, where the bytes of a Commit past L are drawn at the call. -/
def OnTapes : Prop := ∀ (Y : Setup) (K : Calls Y) (A : Reader Y) R (q w M : ℕ), Y.ρ ∈ rows → Y.Δ.Sound R → Y.C.card < Y.ρ.T →
  Y.rules = .spec Y.ρ.T Y.ρ.dev₂ → A.Counted q w M →
  chanceBytes K.toFuns.crate A ≤
    Y.model.adv (.random biased) Y.C (Y.model.unapproved 0) (K.toFuns.reduced A) + q / 2 ^ 256 + (q + 2 ^ 24 * M) / 2 ^ 400 ∧
  ∀ x, Common.Law.Calls (·.isOracle) (K.toFuns.reduced A x) (q + 2 ^ 16 * w + 2 ^ 23 * M) ∧
    Common.Law.Calls (!·.isOracle) (K.toFuns.reduced A x) (2 * M)
/-- **The bound on whole streams**: the bound in print under a power and a factor for the masks of Qs answered blocks, with a term for
guesses of keys and seeds.
R, the missed part, Qr and the sampler of heavy draws are free, and ClosedCrate fixes them. With no cap on R the bound may be void. -/
def SecureCrate : Prop := ∀ (Y : Setup) (K : Calls Y) (A : Chunker Y) (U : PieceSet Y.ρ) j (q M : ℕ) (a : ℝ), Y.G.Specified Y.n → Y.C ⊆ U.1 →
  Y.shape.Sharp Y.ρ → Y.rules = .spec Y.ρ.T Y.ρ.dev₂ → A.Counted q M → q + (2 ^ 23 + 38) * M ≤ Y.n.q → 2 * M ≤ Y.n.qM →
  Y.n.total ≤ 2 ^ 180 → 1 < a → a ≤ 2 ^ 14 → ∃ x ≥ 0, Bounded (unmask (K.toFuns.thin A)) U j x ∧
    chanceWhole K.toFuns.crate A.wide ≤ 403 * (Y.n.q + 2 ^ 10) / 2 ^ 256 + Real.exp (380 * Y.n.Qs * a / 2 ^ (108.8 : ℝ)) * x ^ (1 - 1 / a)
/-- **The bound with the choices of Setup.written.** The total is q + (3 · 2^23 + 38) M + 2^23 + 2^17 Qa, and hardness is as in
ClosedInBytes. The first clause is the coarser form of SecureCrate at the order 2^14, and the second gives figures at 2^128. -/
def ClosedCrate : Prop := ∀ reciprocal root, Starts reciprocal root → ∀ ρ ∈ rows, ∀ listed L C Qa Qs Qr q M, Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 →
  let Y := Setup.written ρ listed reciprocal root L C Qa Qs Qr (q + (2 ^ 23 + 38) * M) (2 * M)
  Y.n.total ≤ 2 ^ 180 → ∀ (K : Calls Y) (A : Chunker Y) (U : PieceSet Y.ρ) j, Y.C ⊆ U.1 → A.Counted q M →
  let D := unmask (K.toFuns.thin A); let B := solving₅ D U j
  chanceWhole K.toFuns.crate A.wide ≤ 403 * (Y.n.q + 2 ^ 10) / 2 ^ 256 + 1.002 * printed D U j 204 1.053 0.56 ^ (1 - 1 / 16384 : ℝ) ∧
  (Y.n.total ≤ 2 ^ 128 → Qr ≤ 2 ^ 64 → chanceWhole K.toFuns.crate A.wide ≤
    1.01 / 2 ^ 63 + 2 ^ (1.21 : ℝ) * max (2⁻¹ ^ 192) (hardness (Γ := Y.G) U B + 2⁻¹ ^ 199) ^ (1 - 1 / 16384 : ℝ)) ∧
  ∀ o k, Common.Law.Calls (fun _ => true) (B o k) (Y.n.total + 2 ^ 22 * Qa)
/-- **The figures hold for a solver with the written form of proofs**, at some functions that read the tables. The solver reads
these functions through their form alone. -/
def ClosedWritten : Prop := (∀ (Y : Setup) (K K' : Funs Y) (A : Chunker Y), K.φ = K'.φ → K.thin A = K'.thin A) ∧
  ∀ reciprocal root, Starts reciprocal root → ∀ ρ ∈ rows, ∀ listed L C Qa Qs Qr q M, Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → Qr ≤ 2 ^ 64 →
  let Y := Setup.written ρ listed reciprocal root L C Qa Qs Qr (q + (2 ^ 23 + 38) * M) (2 * M)
  Y.n.total ≤ 2 ^ 128 → ∃ K : Calls Y, K.φ.enc = writeProof ∧ K.φ.dec = readProof ∧
    ∀ (A : Chunker Y) (U : PieceSet Y.ρ) j, Y.C ⊆ U.1 → A.Counted q M → chanceWhole K.toFuns.crate A.wide ≤ 1.01 / 2 ^ 63 +
      2 ^ (1.21 : ℝ) * max (2⁻¹ ^ 192) (hardness (Γ := Y.G) U (solving₅ (unmask (K.toFuns.thin A)) U j) + 2⁻¹ ^ 199) ^ (1 - 1 / 16384 : ℝ)
/-- **At cSHAKE256 and SHAKE256 these are four more texts of own**, which Joined ties to the code under its premises. With
SameAsOwn, which gives the samplers, the key and the nonce, the signer has the hash, the leaf digest and the verifier of own,
by unfolding. It has the steering of own, with no file, if the group holds the game's matrix and low part. The game draws its
matrix apart from the seed, so a dealt group of the crate almost never does. SteerMet fits a key of the game to a group,
and no deal is shown. Statement/AsCode joins these parts to replies. -/
def CrateAsOwn : Prop := ∀ [glaze.Ext] g A K Z a, Made g A Argument.level192 → params.ROWS = .ok a → g.row ∈ a.val →
  g.per_block = g.row.per_block → (keyOf K).Fits (own g A Argument.level192 K Z) (setting g) →
  ∃ ρ ∈ rows, ∃ A', HEq A A' ∧ ∀ Δ rules heavy shape L C n Qr, let Y : Setup := ⟨ρ, Δ, rules, heavy, shape, L, C, n, Qr⟩
    ∀ (F : Funs Y) T B s i S, let X := (F.crate.over (uncurry cshake)).X T B
    X.shake = Fips204.real.H → (setting g).pk = s.1.pk.encode →
    let O := own g A Argument.level192 K Z; let P := programsFor (Y := Y) X s i S fun _ => 0
    setting g = Y.numbers X s.1 ∧ X.H = O.H ∧ P.leafDigest = O.leafDigest ∧ P.verify = O.verify ∧
    (SameMatrix A' s.1 → g.public.t0.val.map ip = (Fips204.ofVec (Common.low s.1.2)).toList → ∀ mu x, P.steer mu x ρ.T = O.steer mu x ρ.T)
/-- Witness: the premises of SecureCrate, at some R, and of ClosedCrate hold together at each row, at calls that cost 2^127
and 2^99 moves. In the proof the adversary makes no call. -/
def CrateMet : Prop := ∀ ρ ∈ rows, ∃ a b, Starts a b ∧ ∃ U : PieceSet ρ,
  let Y := Setup.written ρ (fun _ => True) a b (2 ^ 40) U.1 (2 ^ 72) (2 ^ 64) (2 ^ 64) (2 ^ 127 + (2 ^ 23 + 38) * 2 ^ 99) (2 * 2 ^ 99)
  Nonempty (Calls Y) ∧ Y.n.total ≤ 2 ^ 128 ∧ (∃ r ≤ 1.55, Y.G.Specified { Y.n with R := r }) ∧ Y.shape.Sharp Y.ρ ∧
  Y.rules = .spec ρ.T ρ.dev₂ ∧ ∃ A : Chunker Y, A.Counted (2 ^ 127) (2 ^ 99)
/-- Control: under a dealer that passes the key zero alone, which is not shown sound, three calls and no move win on whole streams
with chance one. -/
def WonWhole : Prop := ∀ Y : Setup, (Y.Δ.pass = fun d => d.secret = 0) → ∃ A : Reader Y, A.Counted 3 0 0 ∧ ∀ K, chanceWhole K A = 1
/-- Control: at each row all premises of SecureCrate hold in a game that three calls and no move win with chance one, against
the crate's functions. In the proof the dealer passes the key zero alone and lists no set, so R is huge. -/
def WonUnder : Prop := ∀ ρ ∈ rows, ∃ (Y : Setup) (K : Calls Y) (A : Chunker Y) (U : PieceSet Y.ρ), Y.ρ = ρ ∧ Y.G.Specified Y.n ∧ Y.C ⊆ U.1 ∧
  Y.shape.Sharp Y.ρ ∧ Y.rules = .spec Y.ρ.T Y.ρ.dev₂ ∧ A.Counted 3 0 ∧ 3 ≤ Y.n.q ∧ Y.n.total ≤ 2 ^ 180 ∧
  chanceWhole K.toFuns.crate A.wide = 1
/-- Witness: the premise of CrateAsOwn on SHAKE256 holds for functions that the bounds count, with the written form of proofs, at a
table of values that the oracles can give. -/
def ShakeMet : Prop := ∀ Y : Setup, Y.ρ ∈ rows → ∃ (K : Calls Y) (T : Y.Tables), K.φ.enc = writeProof ∧ K.φ.dec = readProof ∧ Y.Drawn T ∧
  ∀ B, ((K.toFuns.crate.over (uncurry cshake)).X T B).shake = Fips204.real.H
/-- Witness: the premises of CrateAsOwn on group and key, with those of its clause on steering, hold together at each row of Table 1.
At T = N the key also passes the test of scale and pair keys. In the proof the key is zero, and the matrix is read from the group. -/
def SteerMet : Prop := ∀ a, params.ROWS = .ok a → ∀ r ∈ a.val, r.format = .MlDsa65 →
  ∃ (_ : glaze.Ext) (g : session.Group) (A : MatrixOf g) (K : session.Key) (Z : Prover),
    g.row = r ∧ Made g A Argument.level192 ∧ g.per_block = g.row.per_block ∧ (keyOf K).Fits (own g A Argument.level192 K Z) (setting g) ∧
    (r.n.val ≤ r.t.val → (keyOf K).Sound (setting g)) ∧ ∀ A', HEq A A' → ∃ k : Common.KeyOnly.Public, (setting g).pk = k.pk.encode ∧ SameMatrix A' k ∧
      g.public.t0.val.map ip = (Fips204.ofVec (Common.low k.2)).toList

end Refine.Glaze.Play
