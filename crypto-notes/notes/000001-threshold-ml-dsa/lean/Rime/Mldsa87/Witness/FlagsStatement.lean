import Rime.Mldsa87.Statement.Flags
import Rime.Mldsa87.Witness.Statement
/-! # Rime at ML-DSA-87 with accept bits first: witnesses

The frame, the toy schemes and the limits are those of the witnesses of the masked game. Lives runs a session through
Sign and Respond, and a signature verifies at the matrix 0, which tests no algebra. Flagged shows that flags alone
release an attempt. Wins meets three named branches of the two wins. Met meets all hypotheses of the bounds with an
adversary that wins by luck, and asks for no honest step before the win. -/
open Rime.Mldsa87.MaskedForm.Model Rime.Mldsa87.MaskedForm.Model.Flags
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Witness.Flags
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.Keygen
open Rime.Mldsa87.MaskedForm.Witness (Event tested Unbound Unreleased counts)
variable {ρ : Row} {W : World ρ.n}

/-- The chance that a run passes the last tests and counts of the win, with the event E in place of the win itself. -/
def reach (x : Tests) (Φ : Face (signer ρ W)) (k : Model.Counts) (least : Prop) (E : Event ρ W) (A : Flags.Player Φ (Output ρ W)) : ℝ :=
  (Game.on Φ.ν (opening.via Φ.text) (Flags.host x Φ) fun f s => (tested k least E f s.base).via Φ.text).chance (Flags.tallied A)
/-- The win with the count of calls is the event Unbound (weak) or Unreleased (released) under these tests. -/
def Same : Prop := ∀ (ρ : Row) (W : World ρ.n) x (Φ : Face (signer ρ W)) k least weak A,
  Flags.printed x Φ k least weak A = reach x Φ k least (if weak then Unbound else Unreleased) A

/-- A list of moves with their replies. -/
abbrev Moves (ρ : Row) (W : World ρ.n) := Live.Play (Flags.Move.Reply (ρ := ρ) (W := W))
/-- The moves as calls of the game on a face. -/
def sent (Φ : Face (signer ρ W)) (l : Moves ρ W) : Live.Play (Flags.Replies Φ) := l.map fun c => ⟨.inr c.1, c.2⟩
/-- The adversary that sends the moves. It outputs f if the replies are the listed ones, and otherwise f with a context
that is too long. -/
def player (Φ : Face (signer ρ W)) (l : Moves ρ W) (f : Output ρ W) : Flags.Player Φ (Output ρ W) := fun _ =>
  (fun r => if r = sent Φ l then f else { f with ctx := .replicate 256 0 }) <$> Live.script (sent Φ l)
/-- The recovery data hold the certification that a run of each honest party sent, and each honest party recovers from
them. -/
def Keyed (l : Moves ρ W) (s : Model.State ρ W) (r : RecoveryData (setting ρ W)) : Prop := ∀ i ∉ W.C,
  (∃ m rp, s.runs[m]? = some (i, none) ∧ ⟨.deliver m rp, some (.certification r.view r.publicValues (r.certifications i))⟩ ∈ l) ∧ ⟨.recover i r, true⟩ ∈ l
/-- Each honest signer j takes Offer, Commit and Reveal on one session at a process of the group g, where Reveal lists the
commitments sent and the sum of the padded commitments. Then P holds of j, its process and its handle. -/
def Opened (l : Moves ρ W) (s : Model.State ρ W) (g : Group (setting ρ W)) (S : SignerSet (setting ρ W)) (ctx msg : Bytes)
    (P : Fin ρ.n → ℕ → Dig → Prop) : Prop := ∃ (cms : Fin ρ.n → Dig) (sw : Fin ρ.n → Masked.Wraps ρ), ∀ j ∈ S.1, j ∉ W.C →
  ∃ m a hd salt hd' sd, s.processes[m]? = some (g, a) ∧ a.i = j ∧ ⟨.request m .offer, some hd⟩ ∈ l ∧
    ⟨.request m (.commit hd salt), some (cms j, sw j, hd')⟩ ∈ l ∧
    ⟨.request m (.reveal hd S cms (∑ i ∈ S.1, sw i) ctx msg), some sd⟩ ∈ l ∧ P j m hd
/-- A Sign at the process m under the handle hd sends the flag k set. -/
def Raised (l : Moves ρ W) (k : Fin ρ.K) (m : ℕ) (hd : Dig) : Prop := ∃ sds b, ⟨.request m (.sign hd sds), some b⟩ ∈ l ∧ b k
/-- Each honest signer j flags the attempt k, and responds to it with z j. -/
def Answered (l : Moves ρ W) (s : Model.State ρ W) (g : Group (setting ρ W)) (S : SignerSet (setting ρ W)) (ctx msg : Bytes) (k : Fin ρ.K)
    (z : Fin ρ.n → Vec 7 Fq) : Prop := Opened l s g S ctx msg fun j m hd => Raised l k m hd ∧
  ∃ want o, ⟨.request m (.respond hd want), some o⟩ ∈ l ∧ want k ∧ o k = some (z j)

/-- At each row of liveRows, each corrupt set of fewer than T parties and each honest h, some world meets the premises of
the bounds, and P holds on its faces for each setting of Tests. -/
def Each (P : ∀ (ρ : Row) (W : World ρ.n), Face (signer ρ W) → Tests → Prop) : Prop :=
  ∀ ρ ∈ liveRows, ∀ (C : Finset (Fin ρ.n)) (h : Fin ρ.n), #C < ρ.t → h ∉ C → ∃ W : World ρ.n, W.C = C ∧ W.h = h ∧
    Live.Scheme.Binds W.identity ∧ Live.Sound W ∧ (∃ C' ld, Bound.Fit (G := setting ρ W) C' ld) ∧ (counts ρ).Under W ∧
    (∃ w : Encoding.Wire (setting ρ W), Flags.Wired w) ∧ Flags.Faces fun Φ => ∀ x, P ρ W Φ x
/-- Some list of moves with its output passes all tests, with Keyed and the event E, with a probability above 0. -/
def May (Φ : Face (signer ρ W)) (x : Tests) (E : Moves ρ W → Event ρ W) : Prop := ∀ least, ∃ l f,
  0 < reach x Φ (counts ρ) least (fun s g f y => Keyed l s f.recoveryData ∧ E l s g f y) (player Φ l f)
/-- For each signer set, a session can run through Sign and Respond, a signature verifies, and this run is no win. The
clause on the sum tests no algebra, since the matrix and the responses are 0 in the proof and those of corrupt signers
are free. Rime.Mldsa87.Witness.CombineStatement has the identity that honest responses of the masked form meet. No
claim here shows a forgery on an attempt that only some honest signers flagged. -/
def Lives : Prop := Each fun _ _ Φ x => ∀ S, May Φ x fun l s g f y => (∃ k z κ σ, Answered l s g S f.ctx f.msg k z ∧
  Strong.sigDecode f.sig = some σ ∧ σ.z = shiftOf κ + ∑ j ∈ S.1, z j) ∧ ¬ Unbound s g f y ∧ ¬ Unreleased s g f y
/-- For each signer set, in some run with no Respond at all, the flags alone release an attempt, and a signature on its
pick wins nothing. -/
def Flagged : Prop := Each fun _ _ Φ x => ∀ S, May Φ x fun l s g f y =>
  (∃ k, Opened l s g S f.ctx f.msg fun _ => Raised l k) ∧ (∀ m hd want r, ⟨.request m (.respond hd want), r⟩ ∉ l) ∧
  ¬ Unbound s g f y ∧ ¬ Unreleased s g f y
/-- Three runs can win: beside an answered session on some message (both wins), after Reveal with no Sign (the released
win alone), and beside an answered attempt at another input with the same μ (the released win alone). -/
def Wins : Prop := Each fun _ _ Φ x => ∀ S,
  (May Φ x fun l s g f y => (∃ ctx msg k z, Answered l s g S ctx msg k z) ∧ Unbound s g f y ∧ Unreleased s g f y) ∧
  (May Φ x fun l s g f y => Opened l s g S f.ctx f.msg (fun _ _ _ => True) ∧ (∀ m hd sds r, ⟨.request m (.sign hd sds), r⟩ ∉ l) ∧
    ¬ Unbound s g f y ∧ Unreleased s g f y) ∧
  May Φ x fun l s g f y => (∃ k z, Answered l s g S f.ctx f.msg k z) ∧ ¬ Unbound s g f y ∧ Unreleased s g f y ∧
    ∃ y', y'.take 64 = y.take 64 ∧ ¬ Unreleased s g f y'
/-- Some choice meets Choice.Ok, each row of liveRows has a setting that meets Tests.Ok, and noTests meets it at 2 of 3.
An adversary with at most one oracle call meets the hypotheses of the bounds and wins with a probability above 0. The
claim asks for no honest step before the win, and an adversary with no oracle call meets the caps, so it shows that
the premises agree and no more. -/
def Met : Prop := (∃ y : Choice, y.Ok) ∧ (∀ ρ ∈ liveRows, ∃ x : Tests, x.Ok ρ) ∧ noTests.Ok rows[1] ∧ Each fun ρ _ Φ x => ∀ least weak, ∃ (F : Flags.Foe Φ) (N : ℕ), F.Caps Sum.isLeft 1 1 1 0 ∧ Sends Sum.isLeft F.shadow N ∧
  (∀ i, Law.Calls Sum.isLeft (F.shadow i) 1) ∧ (Pos (Gains.counted 1) ∧ (Gains.counted 1).Bounds Sum.isLeft F.shadow) ∧
  0 < Flags.chance x Φ (counts ρ) least weak F.shadow ∧ 0 < Flags.printed x Φ (counts ρ) least weak F.shadow
/-- The witnesses together. -/
def Claims : Prop := Same ∧ Lives ∧ Flagged ∧ Wins ∧ Met
end Rime.Mldsa87.MaskedForm.Witness.Flags
