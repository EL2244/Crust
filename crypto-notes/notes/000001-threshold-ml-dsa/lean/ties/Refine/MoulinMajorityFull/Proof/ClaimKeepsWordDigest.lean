import Refine.MoulinMajorityFull.Proof.ClaimFollow
import Refine.MoulinMajorityFull.Proof.CodeAs
import Refine.MoulinMajorityFull.Proof.StreamHash
import MoulinMajority.Proof.Approvals.GateBase
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Proof.Simulation.ShapeDigest
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Common

theorem hash_apart {X : Tables} {hist asked : List Point} (hc : ¬ Collides X hist asked) {y y' : Bytes}
    (hy : (Sum.inr (Fun.hash y) : Point) ∈ asked) (hy' : (Sum.inr (Fun.hash y') : Point) ∈ hist ++ asked)
    (he : X.fn (.hash y) = X.fn (.hash y')) : y = y' := by
  by_contra hne
  refine hc ⟨_, hy, _, hy', fun e => hne ?_, rfl, ?_⟩
  · cases e; rfl
  · simp only [hashVal, he]

theorem encode3_inj {a b c a' b' c' : Bytes} (ha : a.length < 2 ^ 100) (hb : b.length < 2 ^ 100) (hc : c.length < 2 ^ 100)
    (ha' : a'.length < 2 ^ 100) (hb' : b'.length < 2 ^ 100) (hc' : c'.length < 2 ^ 100)
    (e : encode [a, b, c] = encode [a', b', c']) : a = a' ∧ b = b' ∧ c = c' := by
  obtain ⟨e1, e2⟩ := encode_head ha ha' e
  obtain ⟨e3, e4⟩ := encode_head hb hb' e2
  obtain ⟨e5, -⟩ := encode_head hc hc' e4
  exact ⟨e1, e3, e5⟩
end Refine.MoulinMajorityFull
