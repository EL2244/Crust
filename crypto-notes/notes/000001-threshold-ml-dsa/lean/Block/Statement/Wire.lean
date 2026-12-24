import Block.Statement.Composed
import MoulinUnaided.Statement.Wire
/-! # Blocks on real messages

The scheme of `Scheme` is compiled by `Common/Channels`: padded messages, echoes with tags, and hash commitments to check shares, under
one key for each pair of parties. Preprocessing stays ideal, and so do the coin of each block and the keys of the pairs. The PRF
and the hash of digests are any functions. Corruption is static, and the claims cover `2^72` steps and `2^180` calls of the hash of
commitments. The encoding of check shares is that of `MoulinUnaided.Statement.Wire`.

*Differences from the specification.* The digest takes in the coordinator's replies and then the lists of commitments and
openings, where the specification takes them round by round. The name of a batch holds the coin itself, where the
specification's digest holds the replies of the toss. One stream pads all fields that any round may send, the packed
commitments of all attempts of a block among them. A session is named by a number that each party accepts once, in place of
round 0. The keys of a stored share are uniform and not derived. A party's own randomness is fresh and not keyed. In a resharing the
pairs inside `S` get fresh keys, where the specification keeps their stored keys. The two zero-shares that enter a party's nonce and
its share of `s₁` stay in the ideal preprocessing. The empty echo after the last check of a resharing stands for the echo of the
seed of the reference string.

*Left out:* what `Scheme` leaves out, the making of the pairs' keys, and the toss of the coin. `Tossed` states the toss over the
ideal board, and no claim joins the two steps. -/
noncomputable section
namespace Block.Wire
open Classical Common Common.Threshold Common.Channels Moulin
open MoulinUnaided (Octets Bits shareBits shareBits_injective)
open MoulinTracked.Signer (Kit Slot Loss Holds toLattices toForgery lines18)
variable [kit : Kit]

/-- The name of a run, and a common part of a reply. -/
abbrev Name := ℕ × Task × Option (Slot × Bytes) × Finset ℕ
abbrev Part := In ⊕ Listed (Octets 64) Bits (Octets 64)
/-- A view as a name and its common parts, newest first. -/
def readView (v : rounds.At × List (Listed (Octets 64) Bits (Octets 64))) : Name × List Part :=
  ((v.1.1.sid, v.1.1.task, v.1.1.attempt, v.1.2), v.2.reverse.map .inr ++ v.1.1.view.map .inl)
/-- The hash of digests on encoded inputs, and the PRF. -/
structure Functions where
  hash : Name ⊕ Octets 64 × Part → Octets 64
  prf : Octets 32 → Label (Octets 64) Bits (Octets 64) × ℕ × ℕ × Octets 64 → Val × F × Octets 32
/-- Key generation and resharing use the keys that they make, and a block with its attempts those of the stored share. -/
@[reducible] def suite (f : Functions) : Suite rounds where
  KN := ℕ × Bool
  W := Bits
  Dig := Octets 64
  K := Octets 32
  Tag := Octets 32
  Rnd := Octets 64
  Fp := Octets 64
  keyOf p := match p.task with | .batch old .. => (old, true) | _ => (p.sid, false)
  enc := shareBits
  dec := Function.partialInv shareBits
  dec_enc := Function.partialInv_left shareBits_injective
  digest v := chain f.hash (readView v).1 (readView v).2
  F := f.prf
variable (f : Functions) (Q : Caps) (C : Finset ℕ) (A : Adversary (Real (protocol Q) (suite f)) (Forgery τ))
/-- The chance of a forgery on real messages, in the notion of `forgery`. -/
def wireForgery : ℝ := (wired (model Q)).adv (.random IdealSigner.Oracle.law) C ((wired (model Q)).unanswered 4) A
/-- The real game with the streams of honest pairs left open, on which both solvers run. -/
def leftOpen := openGame (model Q) C (onLog ((model Q).unanswered 4) (fun _ => .init, (.empty, 0), .init _)) A
/-- Two inputs of the hash with one value, from two views with one digest. -/
def toHash : Prog IdealSigner.Oracle IdealSigner.Oracle.Answer ((Name ⊕ Octets 64 × Part) × (Name ⊕ Octets 64 × Part)) :=
  (fun p => parting f.hash (readView p.1).1 (readView p.2).1 (readView p.1).2 (readView p.2).2) <$>
    toCollision (τ := τ) (Γ := suite f) (leftOpen f Q C A) ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])
/-- What real messages cost, at up to `2^72` steps and `2^180` calls of the hash of commitments. -/
def wireCost : ℝ := prfMany (.random IdealSigner.Oracle.law) f.prf (toPrf (τ := τ) (Γ := suite f) (leftOpen f Q C A)) +
  collision (.random IdealSigner.Oracle.law) (fun x => pure (f.hash x)) (toHash f Q C A) + 1 / 2 ^ 149
def Capped : Prop := (∀ w, (A w).Calls (· matches .step ..) (2 ^ 72)) ∧ ∀ w, (A w).Calls (· matches .ideal _ (.inr (.G ..))) (2 ^ 180)
/-- An order up to `2^16`. The adversary makes `n` calls of the oracles and `M` steps and calls of the preprocessing. -/
def Within (α : ℝ) (n M : ℕ) : Prop := Q.names = 1 ∧ 1 < α ∧ α ≤ 2 ^ 16 ∧ Capped f Q A ∧
  (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => true) false fun _ => false) n) ∧
  (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => false) true fun _ => true) M) ∧ n + 2550 * M ≤ 2 ^ 256
/-- The two bounds of `Composed`, for the forger over the board that makes `5 M` moves, plus what real messages cost. -/
def Bounded (l : Loss) (α : ℝ) (n M : ℕ) : Prop :=
  let B := reduction Q C (simulator 2 A); let extra := Q.extra n (5 * M) + wireCost f Q C A
  wireForgery f Q C A ≤ MoulinTracked.Signer.bound l Q.resharings α (toLattices Q.signer B) + extra ∧
  wireForgery f Q C A ≤ MoulinTracked.Signer.bound l Q.resharings α (toForgery Q.signer B + hashed n (5 * M) / 2 ^ 512) + extra
/-- The claim when the drawn blocks hold at most `N` attempts in all, made or not, and at most `2^60` attempts are requested. -/
def Secure (N : ℕ) (l : Loss) : Prop :=
  ∀ f Q C A α n M, kit.m * Q.blocks ≤ N → Q.attempts ≤ 2 ^ 60 → Within f Q A α n M → Bounded f Q C A l α n M
/-- **A forger on real messages gives one over the board.** -/
def OnWire : Prop := ∀ [Kit] f Q C A, Capped f Q A → wireForgery f Q C A ≤ forgery Q C (simulator 2 A) + wireCost f Q C A
/-- **And so one against the ideal signer.** -/
def ToSigner : Prop := ∀ [Kit] f Q C A, Q.names = 1 → Capped f Q A → wireForgery f Q C A ≤
  (MoulinTracked.Signer.game Q.signer .message).chance (reduction Q C (simulator 2 A)) + Q.checks + wireCost f Q C A
/-- **And so solvers for ML-DSA-65's own problems**, at any kit, given a bound on its ideal signer under the caps `cap`. -/
def Composes : Prop := ∀ [Kit] cap (l : IdealSigner.Caps → Loss), Holds cap l →
  ∀ f Q C A α n M, cap Q.signer → Within f Q A α n M → Bounded f Q C A (l Q.signer) α n M
/-- **Blocks of 238 attempts on lines, on real messages**, at each of the two sets as the only set under the key. -/
def Lines : Prop := (@Secure lines18 (2 ^ 60) ⟨1680, 1.040, 1 / 2 ^ 130⟩ ∧ @Secure lines18 (2 ^ 64) ⟨672, 1.216, 1 / 2 ^ 131⟩) ∧
  @Secure wide18 (2 ^ 60) ⟨1424, 1.071, 1 / 2 ^ 128⟩ ∧ @Secure wide18 (2 ^ 64) ⟨480, 1.339, 1 / 2 ^ 130⟩
/-- The inputs of the hash have an injective encoding in bytes, so the term for collisions can be small. -/
def Encodes : Prop := ∀ [Kit], ∃ code : Name ⊕ Octets 64 × Part → Bytes, Function.Injective code
end Block.Wire
