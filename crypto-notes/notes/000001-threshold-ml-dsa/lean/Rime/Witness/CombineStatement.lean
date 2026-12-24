import Rime.Witness.HonestStatement
/-! # Rime at ML-DSA-65: from honest responses to a signature

Signs gives an identity for the responses of an honest session, on each table of the typed oracles and in each world:
they sum to the nonces plus c s₁, at the scale of the key and with the masks cancelled. Its clause on the verifier
holds for each vector in place of this sum, since Combine runs the verifier's checks, and no clause ties w₁ to the
commitments. Varied meets the premises of Signs in a world where A s₁ and each A y are not 0. Combined runs a session
through the moves of the forgery game to a signature that Combine returns.

*Not claimed.* No claim says how often all signers flag an attempt or how often Combine returns a signature. No claim
of this file tests the cells, the opened sum or the choice of the offset: in both worlds the two columns of the matrix
that the offset meets are 0. Varied stands at one row with small values and toy primitives, and its group is given and
not made by key generation. There L is 1, and the masks, s₂, t₁, the opened sum, w₁ and the hint are 0, so Combine
returns a signature on each short vector. In Combined the matrix, the key and the responses are 0.
Rime.Correctness.Statement has these parts: Steers and Exactly on the opened sum and Combine, Valid on the encoding,
and Met and Changed in a world where none of these values is 0. -/
open Common Rime.Model
noncomputable section
namespace Rime.Witness.Combine
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Witness.Honest
variable {ρ : Row} {W : World ρ.n}

section
variable (g : Group (setting ρ W)) (S : SignerSet (setting ρ W)) (m : Honest.Signed ρ W) (k : Fin ρ.K)
/-- The nonce of signer i at attempt k. -/
def nonce (i : Fin ρ.n) : Pair := ((m.v i).nonce k).getD 0
/-- What Steer computes from the opened sum of the signers' cells at attempt k: the shift that gives the offset, and the
eight candidates for w₁. -/
def steered : Cells := cells g.A ρ.hidden (openSum ρ.t (∑ i ∈ S.1, (cellOf (Common.image g.A (nonce m k i))).wrap))
/-- The offset plus the sum of the responses, which the coordinator gives to Combine. -/
def total : Vec 5 Fq := shiftOf (steered g S m k).shift + ∑ i ∈ S.1, (m.z i k).getD 0
/-- Combine on the pick y, with candidate j of Steer as w₁. -/
def combined (y : Pick) (j : Fin 8) : Option Sig := combine g.A g.key ((steered g S m k).w1 j) y.ctilde y.c (total g S m k)
end
/-- On each table, from agreed shares and with a context of under 256 bytes, let an honest session end with attempt k
flagged by all signers. Then its pick y is released, and the high part of y is a candidate j of Steer. For z the
offset u plus the responses, A z - c t equals the sum of the signers' commitments A y + y', plus A u, less the noise
y' + c s₂. If Combine returns a signature σ, the verifier accepts σ, and each string that decodes to σ has the
challenge input of y. -/
def Signs : Prop := ∀ ρ ∈ allowed, ∀ (W : World ρ.n) (τ : (z : Ora (signer ρ W)) → z.Ans) g E a S ctx msg salt m, Agreed g E a →
  List.length ctx < 256 → .ok m ∈ (fixed τ (meeting g a S ctx msg salt).run).support → ∀ k, Flagged S m k →
  let f (y : Bytes) : X (signer ρ W) Out := call (Ora.f y)
  ∃ y ∈ m.pick k, ∃ j, y.point.drop 64 = w1Encode ((steered g S m k).w1 j) ∧ Released m.log y.point ∧
    g.A.app (total g S m k) - scale y.c g.key = ∑ i ∈ S.1, Common.image g.A (nonce m k i) + g.A.app (shiftOf (steered g S m k).shift) -
      (modq (∑ i ∈ S.1, (nonce m k i).2) + scale y.c (modq (∑ C, (E C).2))) ∧
    ∀ σ ∈ combined g S m k y j, fixed τ (verify f g.pk (format ctx msg) σ) = .pure True ∧
      ∀ b, Strong.sigDecode b = some σ → fixed τ (pointOf f g.pk (format ctx msg) b) = .pure (some y.point)
/-- At some row with stock pieces (the proof takes 2 of 2), with toy primitives that work, the premises of Signs hold.
Here A s₁ is not 0, and A y is not 0 for each signer's nonce. That Combine returns a signature tests nothing, since it
does so there on each short vector. -/
def Varied : Prop := ∃ ρ ∈ stockRows, ∃ (W : World ρ.n) (τ : (z : Ora (signer ρ W)) → z.Ans), Kind W ∧ (∀ z, τ z ∈ z.law.support) ∧
  ∃ g E a, Agreed g E a ∧ g.A = τ (.a g.rho) ∧ g.A.app (modq (∑ C, (E C).1)) ≠ 0 ∧ ∀ S, ∃ m k,
    .ok m ∈ (fixed τ (meeting g a S [] [] 0).run).support ∧ Flagged S m k ∧ (∀ i ∈ S.1, g.A.app (modq (nonce m k i).1) ≠ 0) ∧
    ∃ y ∈ m.pick k, ∃ j, y.point.drop 64 = w1Encode ((steered g S m k).w1 j) ∧ (combined g S m k y j).isSome

/-- Each honest signer j takes Offer, Commit, Reveal and Sign on one session and answers the attempt k with z j. The
answered Sign requests of these signers hold one list of openings, whose entries for honest signers are those that
Reveal returned. -/
def Relayed (l : Moves ρ W) (s : Model.State ρ W) (g : Group (setting ρ W)) (S : SignerSet (setting ρ W)) (ctx msg : Bytes) (k : Fin ρ.K)
    (z : Fin ρ.n → Vec 5 Fq) : Prop := ∃ (cms : Fin ρ.n → Dig) (sw : Fin ρ.n → Masked.Wraps ρ) (sd : Fin ρ.n → Seed),
  ∀ j ∈ S.1, j ∉ W.C → ∃ m a hd salt hd' o, s.processes[m]? = some (g, a) ∧ a.i = j ∧ ⟨.request m .offer, some hd⟩ ∈ l ∧
    ⟨.request m (.commit hd salt), some (cms j, sw j, hd')⟩ ∈ l ∧
    ⟨.request m (.reveal hd S cms (∑ i ∈ S.1, sw i) ctx msg), some (sd j)⟩ ∈ l ∧ ⟨.request m (.sign hd sd), some o⟩ ∈ l ∧
    o k = some (z j)
/-- For each signer set, key generation, Recover and a relayed session can run, and the output is the signature that
Combine returns on the offset plus the responses. The offset and w₁ come from Steer on one opened sum w, each honest
signer recorded the challenge input at the answered attempt, and the run is no win. The event cannot read the hash, so
w and the challenge c are only said to exist. -/
def Combined : Prop := InToyWorlds fun ρ W Φ x => ∀ S, May Φ x fun l s g f y => ∃ k z w j c σ,
  let C := cells g.A ρ.hidden (openSum ρ.t w)
  Relayed l s g S f.ctx f.msg k z ∧ y.drop 64 = w1Encode (C.w1 j) ∧
  (∀ i ∈ S.1, i ∉ W.C → ∃ con pts, (i, .answer con pts) ∈ under (G := setting ρ W) s.log g.gid ∧ (k.val, y) ∈ pts) ∧
  Strong.sigDecode f.sig = some σ ∧ combine g.A g.key (C.w1 j) σ.ct c (shiftOf C.shift + ∑ i ∈ S.1, z i) = some σ ∧
  ¬ Unbound s g f y ∧ ¬ Unreleased s g f y
/-- The three claims together. -/
def Claims : Prop := Signs ∧ Varied ∧ Combined
end Rime.Witness.Combine
