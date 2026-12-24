import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import MoulinHelped.Proof.AlgSpread
import MoulinHelped.Witness.Runs.BatchNfLoad
open MoulinMajority MoulinMajority.Check MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Run
open Classical Finset Function MoulinHelped MoulinHelped.Packed Shared.Games Moulin.Proof Common

theorem le_mul_per (n c : ℕ) (hc : 0 < c) : n ≤ c * ceilDiv n c := by
  unfold ceilDiv
  have h1 := Nat.div_add_mod (n + c - 1) c
  have h2 := Nat.mod_lt (n + c - 1) hc
  omega

theorem cat_symbols (F : ℕ) (Y : Vals) (e : ℕ) :
    cat (ceilDiv 2816 (F + 1), ceilDiv 0 (F + 1)) (codeword F (cut (2816, 0) Y) e) 0 = codeword F (cut (2816, 0) Y) e := by
  have h0 : ceilDiv 0 (F + 1) = 0 := by unfold ceilDiv; simp
  have hper := le_mul_per 2816 (F + 1) (Nat.succ_pos F)
  funext i
  have hs2 : (codeword F (cut (2816, 0) Y) e i).2 = 0 := by
    simp [symbols_eq, curve, groups, cut, Finset.sum_apply, Prod.snd_sum]
  have hs1 : ceilDiv 2816 (F + 1) ≤ i → (codeword F (cut (2816, 0) Y) e i).1 = 0 := by
    intro hi
    have hle : (F + 1) * ceilDiv 2816 (F + 1) ≤ (F + 1) * i := Nat.mul_le_mul_left _ hi
    simp only [symbols_eq, curve, groups, cut, Finset.sum_apply, Prod.fst_sum, Pi.smul_apply, smul_eq_mul, Prod.fst_mul]
    refine sum_eq_zero fun k _ => ?_
    rw [if_neg (by omega), mul_zero]
  simp only [cat, h0]
  ext
  · dsimp only
    split_ifs with h
    · rfl
    · rw [hs1 (by omega)]; rfl
  · dsimp only
    rw [hs2]; simp

variable {G : Setup}

theorem loading_shape (u : Task G) (i : Party G) (key : KeyInfo) (word : Vals) (told : ℕ → Option (ℕ → Moulin.Fp)) :
    ∃ F k, openMaskedKey u i key word told = .send F k ∧ F.spread = true ∧ F.lists = true ∧ F.echo = u.parties ∧
      (∀ o, (F.body o).toCoordinator = cut (2816, 0) (o Output.key - o Output.keyMask)) ∧
      ∀ r l, k r l = (fitted u.parties u.f l >>= spreadRest u i (2816, 0) 0) >>= loadTail u key word told :=
  ⟨_, _, rfl, rfl, rfl, rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem formed_lateView (hC : G.corrupt = ∅) (u : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (q : Party G → PostCommit G (Option ReadyBatch))
    (w : Party G → Response G) (hfly : ∀ j ∈ S, ∃ f k, q j = .send f k ∧ w j = .sent (f.body (own j)))
    (hnS : ∀ j ∉ S, w j = .quiet ∧ ∀ f k, q j ≠ .send f k) (a : CorruptReply G) {sp : Bool} (hsp : sp = decide (lateSpread S q)) :
    (formReply u sp a (fun j => (w j).body) {}).broadcast = (lateView u S own q).broadcast ∧
      ∀ j, (formReply u sp a (fun j => (w j).body) {}).priv j = (lateView u S own q).priv j := by
  have e : lateView u S own q = honest u (decide (lateSpread S q)) (fun j => (w j).body) {} := by
    unfold lateView
    congr 1
    funext j
    split
    · rename_i m k hq
      by_cases hj : j ∈ S
      · obtain ⟨f, k', hq', hw⟩ := hfly j hj
        rw [hq] at hq'; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hq'
        rw [hw]; rfl
      · exact absurd hq ((hnS j hj).2 m k)
    · rename_i hq
      by_cases hj : j ∈ S
      · obtain ⟨f, k', hq', -⟩ := hfly j hj
        exact absurd hq' (hq f k')
      · rw [(hnS j hj).1]; rfl
  subst hsp
  rw [e]
  exact ⟨rfl, fun j => by simp [formReply, honest, hC]⟩
end MoulinHelped.Packed.CoordinatorWitness.Run
