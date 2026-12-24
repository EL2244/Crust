import Rime.BoundSessions.Statement.Claims
import Rime.Witness.Statement
/-! # Bound sessions: witnesses for the forgery game

The claims show that the game can be played to a signature, that each win can be reached, and that the premises of the
bounds can be met. They stand at all 30 rows, each with its own K and with fewer attempts. The proofs use the toy
primitives of Rime.Witness.Statement, in whose world all tags, gates and locks are 0. Each proof follows one fixed
list of moves on one table of the oracles, so it shows a probability above 0 and no rate of success. -/
namespace Rime.BoundSessions.Encoding
export Rime.Encoding (Wire frame members reach)
end Rime.BoundSessions.Encoding
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Fit Pos alone)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Live
export Rime.Live (Play Scheme.Binds Sound script)
end Rime.BoundSessions.Live
namespace Rime.BoundSessions.Model
export Rime.Model (Counts Tests setting Output Released Sound Wired noTests counting)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Wit
export Rime.Witness (counts)
end Rime.BoundSessions.Model.Wit
namespace Rime.BoundSessions.Bound
export Rime.Bound (Choice Fit)
end Rime.BoundSessions.Bound
noncomputable section
namespace Rime.BoundSessions.Model.Wit
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Bound Rime.BoundSessions.Keygen
variable {ρ : Row} {W : World ρ.n}

/-- An event on the last state, the group that Check gives, the output and the challenge input of its signature. -/
abbrev Event (ρ : Row) (W : World ρ.n) := State ρ W → Group (setting ρ W) → Output ρ W → Bytes → Prop
/-- The last checks of the win, with the event E in place of its condition. -/
def tested (k : Counts) (least : Prop) (E : Event ρ W) (f : Output ρ W × ℕ) (s : State ρ W) : X (signer ρ W) Bool :=
  s.description.elim (pure false) fun p => do
    (← (check p f.1.recoveryData).run).elim (pure false) fun g => do
      let a ← pointOf (fun y => call (Ora.f y)) g.pk (format f.1.ctx f.1.msg) f.1.sig
      pure (decide (f.1.ctx.length < 256 ∧ (∃ y ∈ a, E s g f.1 y) ∧ Within k least s ∧ f.2 ≤ k.qH))
/-- The probability that a run passes all last checks and counts of the win, with the event E in place of the weak or the
released condition. -/
def eventChance (x : Tests) (Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)) (k : Counts) (least : Prop) (E : Event ρ W) (A : Player Φ (Output ρ W)) : ℝ :=
  (Game.on Φ.ν (setup.via Φ.text) (host x Φ) fun f s => (tested k least E f s).via Φ.text).chance (tallied A)
/-- The condition of the weak win: no honest party bound a session on the message under the group. -/
def Unbound : Event ρ W := fun s g f _ => ∀ j S con, (j, .bind S con (format f.ctx f.msg)) ∉ under (G := setting ρ W) s.log g.gid
/-- The condition of the released win: the challenge input is not that of a released attempt. -/
def Unreleased : Event ρ W := fun s g _ y => ¬ Released (under (G := setting ρ W) s.log g.gid) y
/-- With the event Unbound or Unreleased, this probability is that of the weak or the released win. -/
def WinIsEvent : Prop := ∀ (ρ : Row) (W : World ρ.n) x (Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)) k least weak A,
  printed x Φ k least weak A = eventChance x Φ k least (if weak then Unbound else Unreleased) A

abbrev Moves (ρ : Row) (W : World ρ.n) := Live.Play (Move.Reply (ρ := ρ) (W := W))
/-- The moves of the list, as calls of an adversary. -/
def sent (Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)) (l : Moves ρ W) : Live.Play (Replies Φ) := l.map fun c => ⟨.inr c.1, c.2⟩
/-- It sends the moves of l, and returns a if each reply is the listed one and b otherwise. -/
def sender {α : Type} (Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)) (l : Moves ρ W) (a b : α) : Player Φ α := fun _ =>
  (fun r => if r = sent Φ l then a else b) <$> Live.script (sent Φ l)
/-- It sends the moves of l, and hands in f if each reply is the listed one, and else an output whose context is too long. -/
def player (Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)) (l : Moves ρ W) (f : Output ρ W) : Player Φ (Output ρ W) :=
  sender Φ l f { f with ctx := .replicate 256 0 }
/-- The recovery data hold the certification that a run of each honest party sent, and each honest party recovers from
them. -/
def Keyed (l : Moves ρ W) (s : State ρ W) (r : RecoveryData (setting ρ W)) : Prop := ∀ i ∉ W.C,
  (∃ m rp, s.runs[m]? = some (i, none) ∧ ⟨.deliver m rp, some (.certification r.view r.publicValues (r.certifications i))⟩ ∈ l) ∧ ⟨.recover i r, true⟩ ∈ l
/-- Each honest signer j takes Offer, Commit on one set and one list of handles, and Reveal on one session, which lists
the digests that the signers sent and the sum of their padded values. Then P holds of the tags, j, its process and its
handle. -/
def Opened (l : Moves ρ W) (s : State ρ W) (g : Group (setting ρ W)) (S : SignerSet (setting ρ W)) (ctx msg : Bytes)
    (P : (Fin ρ.n → Fin ρ.n → B 80) → Fin ρ.n → ℕ → Dig → Prop) : Prop :=
  ∃ (hds cms : Fin ρ.n → Dig) (sw : Fin ρ.n → Masked.Wraps ρ) (tg : Fin ρ.n → Fin ρ.n → B 80), ∀ j ∈ S.1, j ∉ W.C →
  ∃ m a salt hd' sd, s.processes[m]? = some (g, a) ∧ a.i = j ∧ ⟨.request m .offer, some (hds j)⟩ ∈ l ∧
    ⟨.request m (.commit (hds j) salt S hds), some (cms j, sw j, hd')⟩ ∈ l ∧
    ⟨.request m (.reveal (hds j) S cms (∑ i ∈ S.1, sw i) ctx msg), some (sd, tg j)⟩ ∈ l ∧ P tg j m (hds j)
/-- Each honest signer j gets the tags of its honest co-signers and answers the attempt k with z j. The values of z at
corrupt signers are free. -/
def Answered (l : Moves ρ W) (s : State ρ W) (g : Group (setting ρ W)) (S : SignerSet (setting ρ W)) (ctx msg : Bytes) (k : Fin ρ.K)
    (z : Fin ρ.n → Vec 5 Fq) : Prop :=
  Opened l s g S ctx msg fun tg j m hd => ∃ sds t o, (∀ i ∈ S.1.erase j, i ∉ W.C → t i = (tg i j).take 32) ∧
    ⟨.request m (.sign hd sds t), some o⟩ ∈ l ∧ o k = some (z j)

export Rime.Witness (counts)
/-- The frame of the claims. At each row, and for each corrupt set of fewer than T parties and each honest party h, some
world meets the premises, and P holds in it on all faces and for all settings of the checks. -/
def InToyWorlds (P : ∀ (ρ : Row) (W : World ρ.n), _root_.Rime.BoundSessions.Model.Face (signer ρ W) → Tests → Prop) : Prop :=
  ∀ ρ ∈ liveRows, ∀ (C : Finset (Fin ρ.n)) (h : Fin ρ.n), #C < ρ.t → h ∉ C → ∃ W : World ρ.n, W.C = C ∧ W.h = h ∧
    Live.Scheme.Binds W.identity ∧ Live.Sound W ∧ (∃ C' ld, Bound.Fit (G := setting ρ W) C' ld) ∧ (counts ρ).Under W ∧
    (∃ w : Encoding.Wire (setting ρ W), Wired w) ∧ Faces fun Φ => ∀ x, P ρ W Φ x
/-- Some fixed list of moves, with its output, passes all checks with the event E with a probability above 0. -/
def May (Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)) (x : Tests) (E : Moves ρ W → Event ρ W) : Prop := ∀ least, ∃ l f,
  0 < eventChance x Φ (counts ρ) least (fun s g f y => Keyed l s f.recoveryData ∧ E l s g f y) (player Φ l f)
/-- For each signer set, key generation, Recover and a whole session can run to an answer from each honest signer, a
signature verifies, and this run is no win. The clause on the sum tests no algebra: in the proof the matrix and the
answers are 0, so any short z verifies, and the offset and the hint are free. -/
def Lives : Prop := InToyWorlds fun _ _ Φ x => ∀ S, May Φ x fun l s g f y => (∃ k z κ σ, Answered l s g S f.ctx f.msg k z ∧
  Strong.sigDecode f.sig = some σ ∧ σ.z = shiftOf κ + ∑ j ∈ S.1, z j) ∧ ¬ Unbound s g f y ∧ ¬ Unreleased s g f y
/-- Three branches of the two wins can be reached, by luck on FIPS 204's hash: both wins on another message after a whole
session, the released win alone before any Sign, and the released win alone at another challenge input with the same μ
(its first 64 bytes) as a released one. -/
def Wins : Prop := InToyWorlds fun _ _ Φ x => ∀ S,
  (May Φ x fun l s g f y => (∃ ctx msg k z, Answered l s g S ctx msg k z) ∧ Unbound s g f y ∧ Unreleased s g f y) ∧
  (May Φ x fun l s g f y => Opened l s g S f.ctx f.msg (fun _ _ _ _ => True) ∧ (∀ m hd sds t r, ⟨.request m (.sign hd sds t), r⟩ ∉ l) ∧
    ¬ Unbound s g f y ∧ Unreleased s g f y) ∧
  May Φ x fun l s g f y => (∃ k z, Answered l s g S f.ctx f.msg k z) ∧ ¬ Unbound s g f y ∧ Unreleased s g f y ∧
    ∃ y', y'.take 64 = y.take 64 ∧ ¬ Unreleased s g f y'
/-- For each setting of the checks, an adversary meets the premises of Bound, Counted, Quantum and Printed and wins with a
probability above 0. -/
def Met : Prop := (∃ y : Choice, y.Ok) ∧ (∀ ρ ∈ liveRows, ∃ x : Tests, x.Ok ρ) ∧ noTests.Ok rows[1] ∧
  InToyWorlds fun ρ _ Φ x => ∀ least weak, ∃ (F : QuantumAdversary Φ) (N : ℕ), F.Caps Sum.isLeft 1 1 1 0 ∧ Sends Sum.isLeft F.shadow N ∧
    (∀ i, Law.Calls Sum.isLeft (F.shadow i) 1) ∧ (Pos (Gains.counted 1) ∧ (Gains.counted 1).Bounds Sum.isLeft F.shadow) ∧
    0 < chance x Φ (counts ρ) least weak F.shadow ∧ 0 < printed x Φ (counts ρ) least weak F.shadow
/-- The witnesses together. -/
def Claims : Prop := WinIsEvent ∧ Lives ∧ Wins ∧ Met
end Rime.BoundSessions.Model.Wit
