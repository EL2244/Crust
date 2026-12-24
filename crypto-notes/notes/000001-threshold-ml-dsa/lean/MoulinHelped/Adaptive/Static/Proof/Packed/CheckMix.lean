-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.CheckMix`.
import MoulinHelped.Proof.Packed.CheckStack
import MoulinHelped.Adaptive.Static.Proof.Packed.Plan
open Moulin Moulin.Proof.Nonce MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Check
open MoulinHelped.Packed MoulinHelped.Packed.Check
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} (t : Task G)

theorem unmix_lt {α : Type} [AddCommGroup α] [Module Fp α] (x : ℕ → α) {p : ℕ} (hp : p < 256) :
    unmix x p = ∑ v ∈ range 256, ((256 : Fp)⁻¹ * (-1 : Fp) ^ pop (p &&& v) 8) • x v := by
  rw [unmix, if_pos hp, mix, if_pos hp, smul_sum]
  exact sum_congr rfl fun v _ => by rw [smul_smul]
theorem unmix_symm (M : ℕ → Fp) (Q : ℕ → Kp) {N : ℕ} (hN : 256 ≤ N) :
    ∑ p ∈ range N, unmix M p • Q p = ∑ p ∈ range N, M p • unmix Q p := by
  have h1 := sum_range_add_sum_Ico (fun p => unmix M p • Q p) hN
  have h2 := sum_range_add_sum_Ico (fun p => M p • unmix Q p) hN
  rw [← h1, ← h2]
  refine congrArg₂ (· + ·) ?_ ?_
  · have e (p v : ℕ) : pop (p &&& v) 8 = pop (v &&& p) 8 := by rw [Nat.land_comm]
    have hl : ∑ p ∈ range 256, unmix M p • Q p =
        ∑ p ∈ range 256, (∑ v ∈ range 256, ((256 : Fp)⁻¹ * (-1 : Fp) ^ pop (p &&& v) 8) • M v) • Q p :=
      sum_congr rfl fun p hp => by rw [unmix_lt M (mem_range.1 hp)]
    have hr : ∑ p ∈ range 256, M p • unmix Q p =
        ∑ p ∈ range 256, M p • ∑ v ∈ range 256, ((256 : Fp)⁻¹ * (-1 : Fp) ^ pop (p &&& v) 8) • Q v :=
      sum_congr rfl fun p hp => by rw [unmix_lt Q (mem_range.1 hp)]
    rw [hl, hr]
    simp only [smul_sum, sum_smul, smul_eq_mul, smul_smul]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [e a b, mul_comm (M a) (256⁻¹ * _), mul_assoc]
  · refine sum_congr rfl fun p hp => ?_
    have h := not_lt.2 (mem_Ico.1 hp).1
    rw [unmix, unmix, if_neg h, if_neg h]

theorem slot_injOn {k : ℕ} (hk : k ≤ 63) : Set.InjOn (fun j => (slotAt j : Fp)) (range k : Set ℕ) := by
  intro a ha b hb e
  have ha : a < k := mem_range.1 (mem_coe.1 ha)
  have hb : b < k := mem_range.1 (mem_coe.1 hb)
  have l (j : ℕ) (hj : j < k) : slotAt j < P := by
    have : slotAt j ≤ 191 := by unfold slotAt; split_ifs <;> omega
    exact lt_of_le_of_lt this (by norm_num)
  have h := (ZMod.natCast_eq_natCast_iff' (slotAt a) (slotAt b) P).1 e
  rw [Nat.mod_eq_of_lt (l a ha), Nat.mod_eq_of_lt (l b hb)] at h
  unfold slotAt at h
  split_ifs at h <;> omega
theorem weight_slot {k : ℕ} (hk : k ≤ 63) {a s : ℕ} (hs : s < k) :
    (weight slotAt (range k) a (slotAt s)).1 = if a = s then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [weight_fst]
    have e := Lagrange.eval_basis_self (v := fun j => (slotAt j : Fp)) (slot_injOn hk) (mem_range.2 hs)
    convert e
  · rw [weight_other h (mem_range.2 hs), Prod.fst_zero]
theorem omega_slot (hk : t.slots ≤ 63) (r σ : Kp) (e : ℕ) {s : ℕ} (hs : s < t.slots) :
    mixWeight t r σ e (slotAt s) = unmix (fun p => r ^ (p % polysPerUnit t) * σ ^ (p / polysPerUnit t + 1)) (polysPerUnit t * s + e) * (σ ^ (s + 1))⁻¹ := by
  rw [mixWeight, sum_eq_single s (fun b _ hb => by rw [weight_slot hk hs, if_neg hb, zero_smul])
    (fun h => absurd (mem_range.2 hs) h), weight_slot hk hs, if_pos rfl, one_smul]

theorem rightOf_zero (V : Dealt) {j s : ℕ} (h : ¬ (2 * roots t + zeroed t 4 ≤ j ∧ j - (2 * roots t + zeroed t 4) < polysPerVector t)) :
    rightOf t V j s = 0 := by
  unfold rightOf; exact if_neg h
theorem mix_sum (hs : Sized t) (V : Dealt) (r σ : Kp) {L : ℕ} (hL : 2 * roots t + zeroed t 4 + polysPerVector t ≤ L) :
    ∑ s ∈ range t.slots, ∑ i ∈ range (polysPerUnit t), (∑ u ∈ range (11 * t.attempts),
      (mixed t (polysPerUnit t * u + i)) (atSlot t V s) • r ^ (2 * roots t + zeroed t 4 + polysPerUnit t * u + 1)) *
      unmix (fun p => r ^ (p % polysPerUnit t) * σ ^ (p / polysPerUnit t + 1)) (polysPerUnit t * s + i) =
    ∑ j ∈ range L, ∑ s ∈ range t.slots, rightOf t V j s • (r ^ (j + 1) * σ ^ (s + 1)) := by
  have hCk : 256 ≤ polysPerUnit t * t.slots := hs.units.1
  have hC : 0 < polysPerUnit t := Nat.pos_of_ne_zero fun h => by rw [h, zero_mul] at hCk; omega
  have hB : polysPerVector t = polysPerUnit t * (11 * t.attempts) := by simp only [polysPerVector]; ring
  have dm (s i : ℕ) (hi : i < polysPerUnit t) : (s * polysPerUnit t + i) % polysPerUnit t = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  have dd (s i : ℕ) (hi : i < polysPerUnit t) : (s * polysPerUnit t + i) / polysPerUnit t = s := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hC, Nat.div_eq_of_lt hi, zero_add]
  let M (u e : ℕ) : Fp := (mixed t (u * polysPerUnit t + e % polysPerUnit t)) (atSlot t V (e / polysPerUnit t))
  let Q (p : ℕ) : Kp := r ^ (p % polysPerUnit t) * σ ^ (p / polysPerUnit t + 1)
  have hr (u i s : ℕ) (hu : u < 11 * t.attempts) (hi : i < polysPerUnit t) :
      rightOf t V (2 * roots t + zeroed t 4 + (u * polysPerUnit t + i)) s = unmix (M u) (polysPerUnit t * s + i) := by
    have hp : u * polysPerUnit t + i < polysPerVector t := by rw [hB]; nlinarith
    unfold rightOf
    rw [Nat.add_sub_cancel_left, if_pos ⟨Nat.le_add_right _ _, hp⟩, dm u i hi, Nat.add_sub_cancel]
  have eR : ∑ j ∈ range L, ∑ s ∈ range t.slots, rightOf t V j s • (r ^ (j + 1) * σ ^ (s + 1)) =
      ∑ u ∈ range (11 * t.attempts), ∑ i ∈ range (polysPerUnit t), ∑ s ∈ range t.slots,
        unmix (M u) (polysPerUnit t * s + i) • (r ^ (2 * roots t + zeroed t 4 + (u * polysPerUnit t + i) + 1) * σ ^ (s + 1)) := by
    rw [← sum_range_add_sum_Ico _ hL, sum_range_add]
    have z1 : ∑ j ∈ range (2 * roots t + zeroed t 4), ∑ s ∈ range t.slots, rightOf t V j s • (r ^ (j + 1) * σ ^ (s + 1)) = 0 :=
      sum_eq_zero fun j hj => sum_eq_zero fun s _ => by
        rw [rightOf_zero t V fun h => by have := mem_range.1 hj; omega, zero_smul]
    have z2 : ∑ j ∈ Ico (2 * roots t + zeroed t 4 + polysPerVector t) L, ∑ s ∈ range t.slots, rightOf t V j s • (r ^ (j + 1) * σ ^ (s + 1)) = 0 :=
      sum_eq_zero fun j hj => sum_eq_zero fun s _ => by
        rw [rightOf_zero t V fun h => by have := (mem_Ico.1 hj).1; omega, zero_smul]
    rw [z1, z2, zero_add, add_zero, hB, MoulinHelped.Packed.Check.sum_blocks]
    refine sum_congr rfl fun u hu => sum_congr rfl fun i hi => sum_congr rfl fun s _ => ?_
    rw [hr u i s (mem_range.1 hu) (mem_range.1 hi)]
  have eU (u : ℕ) : ∑ s ∈ range t.slots, ∑ i ∈ range (polysPerUnit t),
      ((mixed t (polysPerUnit t * u + i)) (atSlot t V s) • r ^ (2 * roots t + zeroed t 4 + polysPerUnit t * u + 1)) *
        unmix Q (polysPerUnit t * s + i) =
      ∑ i ∈ range (polysPerUnit t), ∑ s ∈ range t.slots,
        unmix (M u) (polysPerUnit t * s + i) • (r ^ (2 * roots t + zeroed t 4 + (u * polysPerUnit t + i) + 1) * σ ^ (s + 1)) := by
    have e1 : ∑ s ∈ range t.slots, ∑ i ∈ range (polysPerUnit t),
        ((mixed t (polysPerUnit t * u + i)) (atSlot t V s) • r ^ (2 * roots t + zeroed t 4 + polysPerUnit t * u + 1)) * unmix Q (polysPerUnit t * s + i) =
        r ^ (2 * roots t + zeroed t 4 + polysPerUnit t * u + 1) * ∑ p ∈ range (polysPerUnit t * t.slots), M u p • unmix Q p := by
      rw [MoulinHelped.Packed.Check.sum_blocks, mul_sum]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.1 hi
      simp only [M, dm s i hi', dd s i hi']
      rw [Nat.mul_comm s (polysPerUnit t), Nat.mul_comm u (polysPerUnit t), smul_mul_assoc, mul_smul_comm]
    have e2 : ∑ i ∈ range (polysPerUnit t), ∑ s ∈ range t.slots,
        unmix (M u) (polysPerUnit t * s + i) • (r ^ (2 * roots t + zeroed t 4 + (u * polysPerUnit t + i) + 1) * σ ^ (s + 1)) =
        r ^ (2 * roots t + zeroed t 4 + polysPerUnit t * u + 1) * ∑ p ∈ range (polysPerUnit t * t.slots), unmix (M u) p • Q p := by
      rw [MoulinHelped.Packed.Check.sum_blocks, mul_sum, sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hi' := mem_range.1 hi
      simp only [Q, dm s i hi', dd s i hi']
      rw [Nat.mul_comm s (polysPerUnit t), mul_smul_comm]
      congr 1
      ring
    rw [e1, e2, unmix_symm _ _ hCk]
  rw [eR]
  simp only [sum_mul]
  simp_rw [sum_comm (s := range (polysPerUnit t)) (t := range (11 * t.attempts))]
  rw [sum_comm]
  exact sum_congr rfl fun u _ => eU u
end MoulinHelped.Adaptive.Packed.Check
