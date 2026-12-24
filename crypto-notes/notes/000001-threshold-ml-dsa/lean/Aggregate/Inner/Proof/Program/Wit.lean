import Aggregate.Inner.Proof.RingCheckBase.Words
open Aggregate.Iop.Decode Aggregate.Iop.Inner.FrontProof

open Finset
open scoped Classical

namespace Aggregate.Iop.Inner.Prog

variable {K : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)

theorem chalF_zero (π : Fin 2) : chalF β π 0 = 0 := by simp [chalF, limb_zero]

noncomputable def items (n x : ℕ) : Items K := fun _ i w => if i = n ∧ w = 0 then wordOf β x else 0

theorem items_ne {n x i : ℕ} (π : Fin 2) (h : i ≠ n) : items β n x π i = 0 :=
  funext fun _ => if_neg fun c => h c.1

theorem valsA_items {n : ℕ} (hn : 0 < n) (x : ℕ) (π : Fin 2) : valsA β n π (items β n x) =
    ⟨0, 0, 0, fun k => if k = 0 then chalF β π (items β n x π n) else 0, 0, 0, 0, 0⟩ := by
  unfold valsA
  congr 1
  · rw [items_ne β π (by omega), chalF_zero]
  · rw [items_ne β π (by omega), chalF_zero]
  · rw [items_ne β π (by omega), chalF_zero]
  · funext k
    by_cases h : k = 0
    · simp [h, hn]
    · rw [if_neg h]
      split_ifs
      · rw [items_ne β π (by omega), chalF_zero]
      · rfl
  · funext k; rw [items_ne β π (by omega), readF_zero, ite_self]; rfl
  · funext k; rw [items_ne β π (by omega), chalF_zero, ite_self]; rfl
  · funext k; rw [items_ne β π (by omega), readF_zero, ite_self]; rfl
  · funext k j; rw [items_ne β π (by omega), readF_zero, ite_self]; rfl

theorem valsB_items (n nq x : ℕ) (π : Fin 2) :
    valsB β n nq π (items β n x) = ⟨0, 0, 0, 0, 0, 0⟩ := by
  unfold valsB
  congr 1
  · rw [items_ne β π (by omega), chalF_zero]
  · rw [items_ne β π (by omega), readF_zero]
  · rw [items_ne β π (by omega), readF_zero]
  · funext k; rw [items_ne β π (by omega), chalF_zero, ite_self]; rfl
  · funext q i; rw [items_ne β π (by omega)]; simp [limb_zero]
  · funext k j; rw [items_ne β π (by omega), readF_zero, ite_self]; rfl

theorem chal_items {n x : ℕ} (hx : x < 2 ^ 23) (π : Fin 2) : chalF β π (items β n x π n) = x := by
  have := limb_pair β hx (show 0 < 2 ^ 23 by norm_num)
  rw [mul_zero, add_zero] at this
  rw [chalF, sum_eq_single 0 (fun u _ hu => by simp [items, hu, limb_zero]) (by simp)]
  simp [items, this.1, this.2]

theorem rounds_zero {R : Type} (st : ℕ → R → R) (z : R) (h : ∀ k c, st k c = z) :
    ∀ k c, rounds st (k + 1) c = z
  | 0, c => h 0 c
  | k + 1, c => rounds_zero st z h k _

theorem eqZ_zero {R : Type} [CommRing R] {n j : ℕ} (hj : j < 2 ^ n) :
    eqZ n (0 : ℕ → R) j = if j = 0 then 1 else 0 := by
  unfold eqZ
  split_ifs with h
  · simp [h]
  · obtain ⟨k, hk⟩ := Nat.exists_testBit_of_ne_zero h
    have hkn : k < n := by
      by_contra c
      rw [Nat.testBit_lt_two_pow (hj.trans_le (Nat.pow_le_pow_right two_pos (not_lt.1 c)))] at hk
      exact absurd hk (by simp)
    exact prod_eq_zero (mem_range.2 hkn) (by simp [hk])

theorem seg_zero {n lr0 : ℕ} (j m u : ℕ) : seg (blk (slots β n lr0 0 j)) m u = 0 := by
  have : ∀ x v, plane (blk (slots β n lr0 0 j)) x v = 0 := fun x v => by
    simp [plane, blk, slots, slot, wordNat_zero]
  simp [seg, loD, hiD, hc, yv, bits, this]

end Aggregate.Iop.Inner.Prog
