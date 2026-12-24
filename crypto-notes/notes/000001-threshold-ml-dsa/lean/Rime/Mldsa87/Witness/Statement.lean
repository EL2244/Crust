import Rime.Mldsa87.Masked.Witness.Live.Spec
import Rime.Mldsa87.Statement.Claims
import Rime.Mldsa87.Witness.Game.Rows
/-! # Rime at ML-DSA-87: witnesses for the forgery game

The claims show that the steps of the game can run to an answer from each honest signer, that three named branches of
the wins can be reached, and that the premises of the bounds do not contradict each other.
Rime.Mldsa87.Witness.FurtherStatement adds a fourth branch, a win after a session, and the premises on worlds and
wires at each row. The runs stand at 22 of the 48 rows: all rows with stock pieces, and 2 of 2 and 2 of 3 with
Gaussian pieces, each with its own K and with fewer attempts. Apart from K these are 12 of 38 sets of parameters, all
with at most five parties (Sets). At the other 26 rows with Gaussian pieces no claim shows that key generation or a
session can end.

*The worlds.* Each claim says that some world exists, and the proofs use toy primitives: an identity scheme that
anyone can forge, a KEM whose ciphertext is its key, and an F that gives pieces, nonces and masks 0. The frame asks
two properties of them, Scheme.Binds and Live.Sound (the KEM never fails), only so that the toys are not void. These
two are no premises of the bounds, and the real primitives need not meet them.

*Limits.* Each proof follows one fixed list of moves on one table of the oracles, so it shows a probability above 0
and no rate of success. The table gives the matrix 0, so the public key is 0. On typed oracles this matrix has the
chance q^-14,336, under 2^-329,707 (computed), and each path also fixes the honest seeds and fresh bytes. No claim
puts a win and a right side under 1 in one world, so these claims are no test of the bounds. In a list of moves the
adversary chooses what it delivers, and Rime.Mldsa87.Witness.HonestStatement has the runs in which messages are
relayed honestly. -/
open Rime.Mldsa87.MaskedForm.Model
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.Keygen
variable {ρ : Row} {W : World ρ.n}

abbrev Event (ρ : Row) (W : World ρ.n) := Model.State ρ W → Group (setting ρ W) → Output ρ W → Bytes → Prop
/-- The last checks of the win, with the event E in place of its condition. -/
def tested (k : Model.Counts) (least : Prop) (E : Event ρ W) (f : Output ρ W × ℕ) (s : Model.State ρ W) : X (signer ρ W) Bool :=
  s.description.elim (pure false) fun p => do
    (← (check p f.1.recoveryData).run).elim (pure false) fun g => do
      let a ← pointOf (fun y => call (Ora.f y)) g.pk (format f.1.ctx f.1.msg) f.1.sig
      pure (decide (f.1.ctx.length < 256 ∧ (∃ y ∈ a, E s g f.1 y) ∧ Within k least s ∧ f.2 ≤ k.qH))
/-- The probability that a run passes all last checks and counts of the win, with the event E in place of the weak or the
released condition. -/
def eventChance (x : Tests) (Φ : Face (signer ρ W)) (k : Model.Counts) (least : Prop) (E : Event ρ W) (A : Player Φ (Output ρ W)) : ℝ :=
  (Game.on Φ.ν (setup.via Φ.text) (host x Φ) fun f s => (tested k least E f s).via Φ.text).chance (tallied A)
/-- The condition of the weak win: no honest party bound a session on the message under the group. -/
def Unbound : Event ρ W := fun s g f _ => ∀ j S con, (j, .bind S con (format f.ctx f.msg)) ∉ under (G := setting ρ W) s.log g.gid
/-- The condition of the released win: the challenge input is not that of a released attempt. -/
def Unreleased : Event ρ W := fun s g _ y => ¬ Released (under (G := setting ρ W) s.log g.gid) y
/-- With the event Unbound or Unreleased, this probability is that of the weak or the released win. -/
def WinIsEvent : Prop := ∀ (ρ : Row) (W : World ρ.n) x (Φ : Face (signer ρ W)) k least weak A,
  printed x Φ k least weak A = eventChance x Φ k least (if weak then Unbound else Unreleased) A

abbrev Moves (ρ : Row) (W : World ρ.n) := Live.Play (Move.Reply (ρ := ρ) (W := W))
/-- The moves of the list, as calls of an adversary. -/
def sent (Φ : Face (signer ρ W)) (l : Moves ρ W) : Live.Play (Replies Φ) := l.map fun c => ⟨.inr c.1, c.2⟩
/-- It sends the moves of l, and returns a if each reply is the listed one and b otherwise. -/
def sender {α : Type} (Φ : Face (signer ρ W)) (l : Moves ρ W) (a b : α) : Player Φ α := fun _ =>
  (fun r => if r = sent Φ l then a else b) <$> Live.script (sent Φ l)
/-- It sends the moves of l, and hands in f if each reply is the listed one, and else an output whose context is too long. -/
def player (Φ : Face (signer ρ W)) (l : Moves ρ W) (f : Output ρ W) : Player Φ (Output ρ W) :=
  sender Φ l f { f with ctx := .replicate 256 0 }
/-- The recovery data hold the certification that a run of each honest party sent, and each honest party recovers from
them. The messages delivered to the runs are free. -/
def Keyed (l : Moves ρ W) (s : Model.State ρ W) (r : RecoveryData (setting ρ W)) : Prop := ∀ i ∉ W.C,
  (∃ m rp, s.runs[m]? = some (i, none) ∧ ⟨.deliver m rp, some (.certification r.view r.publicValues (r.certifications i))⟩ ∈ l) ∧ ⟨.recover i r, true⟩ ∈ l
/-- Each honest signer j takes Offer, Commit and Reveal on one session, which lists the digests that the signers sent and
the sum of their padded values. Then P holds of j, its process and its handle. -/
def Opened (l : Moves ρ W) (s : Model.State ρ W) (g : Group (setting ρ W)) (S : SignerSet (setting ρ W)) (ctx msg : Bytes)
    (P : Fin ρ.n → ℕ → Dig → Prop) : Prop := ∃ (cms : Fin ρ.n → Dig) (sw : Fin ρ.n → Masked.Wraps ρ), ∀ j ∈ S.1, j ∉ W.C →
  ∃ m a hd salt hd' sd, s.processes[m]? = some (g, a) ∧ a.i = j ∧ ⟨.request m .offer, some hd⟩ ∈ l ∧
    ⟨.request m (.commit hd salt), some (cms j, sw j, hd')⟩ ∈ l ∧
    ⟨.request m (.reveal hd S cms (∑ i ∈ S.1, sw i) ctx msg), some sd⟩ ∈ l ∧ P j m hd
/-- Each honest signer j answers the attempt k with z j. The values of z at corrupt signers are free, and so are the
openings in each Sign request. -/
def Answered (l : Moves ρ W) (s : Model.State ρ W) (g : Group (setting ρ W)) (S : SignerSet (setting ρ W)) (ctx msg : Bytes) (k : Fin ρ.K)
    (z : Fin ρ.n → Vec 7 Fq) : Prop :=
  Opened l s g S ctx msg fun j m hd => ∃ sds o, ⟨.request m (.sign hd sds), some o⟩ ∈ l ∧ o k = some (z j)

/-- The counts, in the order of the structure: one hash call, N runs in all, one run at a party, 2 T offers, T commitments
and one session. -/
def counts (ρ : Row) : Model.Counts := ⟨1, ρ.n, 1, 2 * ρ.t, ρ.t, 1⟩
/-- The frame of the claims. At each row of liveRows, and for each corrupt set of fewer than T parties and each honest
party h, some world meets the premises Fit, Under and Wired, and P holds in it on all faces and for all settings of
the checks. Scheme.Binds and Live.Sound keep the toy primitives from being void. -/
def InToyWorlds (P : ∀ (ρ : Row) (W : World ρ.n), Face (signer ρ W) → Tests → Prop) : Prop :=
  ∀ ρ ∈ liveRows, ∀ (C : Finset (Fin ρ.n)) (h : Fin ρ.n), #C < ρ.t → h ∉ C → ∃ W : World ρ.n, W.C = C ∧ W.h = h ∧
    Live.Scheme.Binds W.identity ∧ Live.Sound W ∧ (∃ C' ld, Bound.Fit (G := setting ρ W) C' ld) ∧ (counts ρ).Under W ∧
    (∃ w : Encoding.Wire (setting ρ W), Wired w) ∧ Faces fun Φ => ∀ x, P ρ W Φ x
/-- Some fixed list of moves, with its output, passes all checks with the event E with a probability above 0. -/
def May (Φ : Face (signer ρ W)) (x : Tests) (E : Moves ρ W → Event ρ W) : Prop := ∀ least, ∃ l f,
  0 < eventChance x Φ (counts ρ) least (fun s g f y => Keyed l s f.recoveryData ∧ E l s g f y) (player Φ l f)
/-- For each signer set, key generation, Recover and a whole session can run to an answer from each honest signer, a
signature verifies, and this run is no win. The clause on the sum tests no algebra: in the proof the matrix and the
answers are 0, so any short z verifies, and the offset and the hint are free. Rime.Mldsa87.Witness.CombineStatement
has the identity that honest responses meet. -/
def Lives : Prop := InToyWorlds fun _ _ Φ x => ∀ S, May Φ x fun l s g f y => (∃ k z κ σ, Answered l s g S f.ctx f.msg k z ∧
  Strong.sigDecode f.sig = some σ ∧ σ.z = shiftOf κ + ∑ j ∈ S.1, z j) ∧ ¬ Unbound s g f y ∧ ¬ Unreleased s g f y
/-- Three branches of the two wins can be reached, by luck on FIPS 204's hash: both wins on another message after a whole
session, the released win alone before any Sign, and the released win alone at another challenge input with the same μ
(its first 64 bytes) as a released one. Partial adds the branch in which one honest signer has answered and another
has not. No claim shows the weak win alone, which needs two messages with one μ. -/
def Wins : Prop := InToyWorlds fun _ _ Φ x => ∀ S,
  (May Φ x fun l s g f y => (∃ ctx msg k z, Answered l s g S ctx msg k z) ∧ Unbound s g f y ∧ Unreleased s g f y) ∧
  (May Φ x fun l s g f y => Opened l s g S f.ctx f.msg (fun _ _ _ => True) ∧ (∀ m hd sds r, ⟨.request m (.sign hd sds), r⟩ ∉ l) ∧
    ¬ Unbound s g f y ∧ Unreleased s g f y) ∧
  May Φ x fun l s g f y => (∃ k z, Answered l s g S f.ctx f.msg k z) ∧ ¬ Unbound s g f y ∧ Unreleased s g f y ∧
    ∃ y', y'.take 64 = y.take 64 ∧ ¬ Unreleased s g f y'
/-- For each setting of the checks, the specification's among them, an adversary meets the hypotheses of Bound, Counted,
Quantum and Printed and wins with a probability above 0. The claim asks for no honest step before the win, and the
caps are upper limits that an adversary with no oracle call meets, so it shows that the hypotheses agree and no more.
MetAfter asks for key generation, a session and one layer. The first three clauses meet the premises Ok: some free
choices are allowed, each row of liveRows has an allowed setting (by the check on empty deals alone), and at the
second listed row, 2 of 3, the setting with no extra check is allowed, since N = T + 1. -/
def Met : Prop := (∃ y : Choice, y.Ok) ∧ (∀ ρ ∈ liveRows, ∃ x : Tests, x.Ok ρ) ∧ noTests.Ok rows[1] ∧
  InToyWorlds fun ρ _ Φ x => ∀ least weak, ∃ (F : QuantumAdversary Φ) (N : ℕ), F.Caps Sum.isLeft 1 1 1 0 ∧ Sends Sum.isLeft F.shadow N ∧
    (∀ i, Law.Calls Sum.isLeft (F.shadow i) 1) ∧ (Pos (Gains.counted 1) ∧ (Gains.counted 1).Bounds Sum.isLeft F.shadow) ∧
    0 < chance x Φ (counts ρ) least weak F.shadow ∧ 0 < printed x Φ (counts ρ) least weak F.shadow
/-- The witnesses together. -/
def Claims : Prop := WinIsEvent ∧ Lives ∧ Wins ∧ Met
end Rime.Mldsa87.MaskedForm.Witness
