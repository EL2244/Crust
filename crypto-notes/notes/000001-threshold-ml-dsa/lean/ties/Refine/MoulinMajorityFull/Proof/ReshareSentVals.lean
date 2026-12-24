import Refine.MoulinMajorityFull.Proof.DealCalls
import Refine.MoulinMajorityFull.Proof.DealMath
import Refine.MoulinMajorityFull.Proof.ReshareDeal
import Refine.MoulinMajorityFull.Proof.ReshareSplit
import Refine.MoulinMajorityFull.Proof.StartPass
open MoulinMajority MoulinMajority.Check
open moulin_majority_full.field.Fp.Insts moulin_majority_full.field.Fq.Insts moulin_majority_full.resharing
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full MoulinMajority
open Refine.MoulinMajorityFull.Check (Tab IsP IsQ)
open MoulinMajority.Check (le_per_mul)
variable {G : Setup}

def reshareKeep (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) (w share : Vals) : OutputShares :=
  enterKeep t i (passOut (reshareKept t) i t o) w share
def resharePart (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) : Vals := t.plan.outputs t true [i] fun _ => o.curve t i true 0

variable {t : MoulinMajority.Task G} {i : Party G} {S : Finset (Party G)} {key : KeyInfo} {ρ : ℕ}
theorem reshareKeep_old (hk : t = .reshare S key ρ) (hi : i ∈ t.parties) (o : PartyState G) (w share : Vals) :
    reshareKeep t i o w share .key = share ∧ reshareKeep t i o w share .blind = skip (16, 32) (t.plan.points t i o false) ∧
    reshareKeep t i o w share .checkCoin = cut (16, 32) (t.plan.points t i o false) ∧
    reshareKeep t i o w share .pad = padOver i t.parties o.streams .online - resharePart t i o := by
  subst hk
  have hS : i ∈ S := hi
  simp [reshareKeep, enterKeep, passOut, reshareKept, resharePart, hS, hi]
theorem reshareHeld_new (hk : t = .reshare S key ρ) (hi : i ∉ t.parties) (o : PartyState G) (w share : Vals) :
    reshareKeep t i o w share .keyMask = t.plan.points t i o true ∧ reshareHeld t i (reshareKeep t i o w share) = t.plan.points t i o true := by
  subst hk
  have hS : i ∉ S := hi
  simp [reshareHeld, reshareKeep, enterKeep, passOut, reshareKept, hS, hi]

theorem reshare_tab_of_map {α β : Type} {good : α → Prop} {val : α → β} {l : List α} {n : ℕ} {f : ℕ → β}
    (hg : ∀ x ∈ l, good x) (he : l.map val = (List.range n).map f) : Tab (fun x v => good x ∧ val x = v) l n f := by
  have hl : l.length = n := by simpa using congrArg List.length he
  refine ⟨hl, fun k hk => ⟨hg _ (List.getElem_mem hk), ?_⟩⟩
  simpa [hk, hl ▸ hk] using congrArg (·[k]?) he

theorem reshare_held_p (hk : t = .reshare S key ρ) (hi : i ∈ t.parties) (o : PartyState G) (w share : Vals) {sh plain : Slice field.Fp}
    (hs : HoldsP sh.val 2944 share) (hp : Tab IsP plain.val 32 fun k => (t.plan.points t i o false k).1) :
    blinded field.Fp.Insts.Moulin_majority_fullFieldScalar sh plain 16#usize ⦃ r =>
      Tab IsP (show alloc.vec.Vec field.Fp from r).val (2944 + 16) fun k => (reshareHeld t i (reshareKeep t i o w share) k).1 ⦄ := by
  obtain ⟨e1, e2, -, -⟩ := reshareKeep_old hk hi o w share
  have h1 := Check.holdsP_tab.1 hs
  have hD : (16#usize).val = 16 := by simp
  refine spec_mono (reshare_blinded_spec (I := field.Fp.Insts.Moulin_majority_fullFieldScalar) 16#usize (fun _ => rfl) sh plain
    (by rw [hD, hp.1]; omega) (by rw [h1.1, hp.1]; scalar_tac)) fun r hr => ?_
  rw [hr, hD, reshareHeld, if_pos hi, e1, e2]
  exact (h1.congr fun k hk => by simp [cat, hk]).append ((hp.drop 16).congr fun k _ => by simp [cat, skip])
theorem reshare_held_q (hk : t = .reshare S key ρ) (hi : i ∈ t.parties) (o : PartyState G) (w share : Vals) {sh plain : Slice field.Fq}
    (hs : HoldsQ sh.val 1280 share) (hp : Tab IsQ plain.val 64 fun k => (t.plan.points t i o false k).2) :
    blinded field.Fq.Insts.Moulin_majority_fullFieldScalar sh plain 32#usize ⦃ r =>
      Tab IsQ (show alloc.vec.Vec field.Fq from r).val (1280 + 32) fun k => (reshareHeld t i (reshareKeep t i o w share) k).2 ⦄ := by
  obtain ⟨e1, e2, -, -⟩ := reshareKeep_old hk hi o w share
  have h1 := Check.holdsQ_tab.1 hs
  have hD : (32#usize).val = 32 := by simp
  refine spec_mono (reshare_blinded_spec (I := field.Fq.Insts.Moulin_majority_fullFieldScalar) 32#usize (fun _ => rfl) sh plain
    (by rw [hD, hp.1]; omega) (by rw [h1.1, hp.1]; scalar_tac)) fun r hr => ?_
  rw [hr, hD, reshareHeld, if_pos hi, e1, e2]
  exact (h1.congr fun k hk => by simp [cat, hk]).append ((hp.drop 32).congr fun k _ => by simp [cat, skip])

theorem totalsL_range {K : Type} [_root_.Field K] (x : K) {w : ℕ} (hw : 0 < w) (n : ℕ) (f : ℕ → K) :
    totalsL x w n ((List.range (ceilDiv n w)).map f) = (List.range n).map fun k => x ^ (k % w) * f (k / w) := by
  have c := le_per_mul n w hw
  rw [totalsL, List.length_map, List.length_range, min_eq_left (by rwa [Nat.mul_comm])]
  refine List.map_congr_left fun k hk => ?_
  have hk' : k / w < ceilDiv n w := Nat.div_lt_of_lt_mul ((List.mem_range.1 hk).trans_le c)
  rw [List.getD_eq_getElem _ _ (by simpa using hk')]
  simp

end Refine.MoulinMajorityFull
