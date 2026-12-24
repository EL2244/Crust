import MoulinUnaided.Statement.Composed
import Common.Channels.Statement.Goals
import Common.Channels.Statement.Digest
/-! # Unaided Moulin on real messages

The scheme of `Statement/Scheme` is compiled by `Common/Channels`: padded messages, echoes with tags, and hash
commitments to check shares, under one key for each pair of parties. Preprocessing stays ideal, and so do the keys
(`Statement/WireKeys` makes them from a KEM). The PRF and the hash of digests are any functions. Corruption is static, and the
claims cover `2^72` steps and `2^180` calls of the hash of commitments. The term for the PRF is one advantage under many keys.

*Differences from the specification.* The digest takes in the coordinator's replies and then the lists of commitments and
openings, where the specification takes them round by round. One stream pads all fields that any round may send. A
session is named by a number that each party accepts once, in place of round 0. The keys of a stored share are uniform
and not derived. Coins are fresh and not keyed. In a resharing the pairs inside `S` get fresh keys, where the specification
keeps their stored keys. The two zero-shares that enter a party's nonce and its share of `s₁` stay in the ideal preprocessing.
The empty echo after the last check of a resharing stands for the echo of the seed of the reference string. -/
noncomputable section
namespace MoulinUnaided
open Classical Common Common.Threshold Common.Channels Moulin

/-- A string of `n` bytes. -/
abbrev Octets (n : ℕ) := Fin n → Fin 256
/-- The 17 bytes of a check share, as bits under exclusive or. -/
abbrev Bits := Fin 136 → ZMod 2
/-- Three coordinates of 44 bits, and four zero bits. -/
def shareBits (x : F) (i : Fin 136) : ZMod 2 :=
  if h : i.val < 132 then ((coords x ⟨i / 44, by omega⟩).val.testBit (i % 44)).toNat else 0
theorem shareBits_injective : Function.Injective shareBits := fun x y e => coords.injective <| funext fun c =>
  ZMod.val_injective _ <| Nat.eq_of_testBit_eq fun b => by
    by_cases h : b < 44
    · have := congrFun e ⟨44 * c + b, by omega⟩
      simp only [shareBits, dif_pos (show 44 * c.val + b < 132 by omega), show (44 * c.val + b) / 44 = c by omega,
        show (44 * c.val + b) % 44 = b by omega, Fin.eta] at this
      revert this
      cases (coords x c).val.testBit b <;> cases (coords y c).val.testBit b <;> decide
    · have small (z : Fp) : z.val.testBit b = false :=
        Nat.testBit_lt_two_pow ((ZMod.val_lt z).trans_le (le_trans (by norm_num) (Nat.pow_le_pow_right two_pos (not_lt.1 h))))
      rw [small, small]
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
/-- Key generation and resharing use the keys that they make, and a batch with its attempts those of the stored share. -/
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
def Bounded : Prop := (∀ w, (A w).Calls (· matches .step ..) (2 ^ 72)) ∧ ∀ w, (A w).Calls (· matches .ideal _ (.inr (.G ..))) (2 ^ 180)
/-- **A forger on real messages gives one over the board.** -/
def OnWire : Prop := ∀ f Q C A, Bounded f Q A → wireForgery f Q C A ≤ forgery Q C (simulator 2 A) + wireCost f Q C A
/-- **And so one against the ideal signer.** -/
def WireToSigner : Prop := ∀ f Q C A, Q.names = 1 → Bounded f Q A → wireForgery f Q C A ≤
  (IdealSigner.game Q.signer .message).chance (Core.simulator Q (toCore Q C (simulator 2 A))) + Q.checks + wireCost f Q C A
/-- **And so solvers for ML-DSA-65's own problems.** The adversary makes `n` calls of the oracles and `M` steps and calls
of the preprocessing. -/
def WireSecure : Prop := ∀ f Q C A α n M, Q.names = 1 → IdealSigner.Range Q.signer α → Bounded f Q A →
  (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => true) false fun _ => false) n) →
  (∀ w, (A w).Calls (realMoves (τ := τ) (fun _ => false) true fun _ => true) M) → n + 2790 * M ≤ 2 ^ 256 →
  let B := reduction Q C (simulator 2 A); let extra := Q.extra n (5 * M) + wireCost f Q C A
  wireForgery f Q C A ≤ IdealSigner.bound Q.resharings Q.attempts α (IdealSigner.toLattices Q.signer B) + extra ∧
  wireForgery f Q C A ≤ IdealSigner.bound Q.resharings Q.attempts α
    (IdealSigner.toForgery Q.signer B + hashed n (5 * M) / 2 ^ 512) + extra
/-- The inputs of the hash have an injective encoding in bytes, so the term for collisions can be small. -/
def Encodes : Prop := ∃ code : Name ⊕ Octets 64 × Part → Bytes, Function.Injective code
end MoulinUnaided
