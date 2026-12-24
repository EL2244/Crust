import MoulinHelped.Witness.NonzeroKey.Verify
open Common Moulin Moulin.Engine
noncomputable section
namespace MoulinHelped.Witness.Keyed
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Shared.Gauss.Live (fineOut fineBall)
open MoulinHelped.Correct (recomputed assemble low)
attribute [local irreducible] least
theorem verifies_odd : ∃ g : Oracles, (∀ rho, g (Ora.a rho) = A₁) ∧
    523776 < Common.size (centred (scale fineBall fun i => ((high (Common.image A₁ s₁) i).val * 2 ^ 13 : Fq))) ∧ ∀ rho,
    let pk : PK := ⟨rho, A₁, high (Common.image A₁ s₁)⟩
    let wt : Digits := enc' 14 (Common.image A₁ (μ₁ + ρ₁))
    let p : Pick := ⟨least Class.c32.row A₁ wt 0, take 48 fineOut, fineBall⟩
    let z : Vec 5 Fq := modq (μ₁ + ρ₁).1 + Correct.offset p.k + scale p.c (modq s₁.1)
    Up.Table.pick g Class.c32.row A₁ (Up.Table.mu g pk msg₁) wt = some p ∧
      Correct.Accepted g pk msg₁ (Correct.assemble pk wt p z) ∧ (∀ m ≠ msg₁, Correct.Refused g pk m p.ct z) ∧
      ∀ e : Vec 5 ℤ, (∀ i, |e i| ≤ 10) → (∃ i, Odd (e i)) → Correct.Refused g pk msg₁ p.ct (z - modq e) := by
  refine ⟨table (enc' 14 (Common.image A₁ (μ₁ + ρ₁))), fun _ => rfl, wide_key, fun rho => ?_⟩
  intro pk wt p z
  set y := μ₁ + ρ₁
  have h1 (i) : |y.1 i| ≤ 8 := by simp only [y, μ₁, ρ₁, Prod.fst_add, Pi.add_apply]; split_ifs <;> decide
  have h2 (i) : |y.2 i| ≤ 8 := by simp [y, μ₁, ρ₁]
  let u : Vec 5 ℤ := y.1 + offZ p.k
  have hu (i) : |u i| ≤ 9 := (abs_add_le ..).trans (by have := h1 i; have := off_le p.k i; push_cast at *; omega)
  have au : A₁.app (modq u) = A₁.app (modq y.1) + (rot (p.k.val : ZMod 512) (column A₁ 0) + rot (p.k.val / 512 : ℕ) (column A₁ 1)) := by
    rw [modq_add, modq_off, Correct.app_add, Correct.app_offset]
  have gp : Correct.gap A₁ s₁ p.c (modq y.2) = modq y.2 := by rw [Correct.gap, low_key, add_sub_cancel_right]
  have rz : recomputed pk p.c z = A₁.app (modq u) := by
    rw [show recomputed pk p.c z = _ from Correct.recomputed_eq rho A₁ s₁ (modq y.1, modq y.2) p, gp, au]
    dsimp only; abel
  have w1 (i) : bucket (Proof.moved A₁ wt p.k) i = ((8 * nth u i : ℤ) : ZMod 16) := by
    refine bucket_of (e := y.2 i) ((nth_le hu i).trans (by norm_num)) ((h2 i).trans (by norm_num)) ?_
    rw [Int.cast_add, ← app_eq, au]
    simp only [Common.image, Pi.add_apply, modq]; ring
  have zz : z = modq (u + scale fineBall s₁.1) := by rw [modq_add, modq_add, modq_off, modq_scale]
  have short (e : Vec 5 ℤ) (he : ∀ i, |e i| ≤ 10) : Common.size (centred (z - modq e)) ≤ 100 := by
    rw [zz, ← modq_sub]
    refine Correct.size_small fun i => ?_
    have := abs_le.1 (hu i); have := abs_le.1 (scale_le i); have := abs_le.1 (he i)
    rw [Pi.sub_apply, Pi.add_apply, abs_le]; omega
  have z0 : Common.size (centred z) ≤ 100 := by
    have := short 0 fun _ => by simp
    rwa [show modq (0 : Vec 5 ℤ) = 0 from funext fun _ => Int.cast_zero, sub_zero] at this
  have odd (e : Vec 5 ℤ) (he : ∀ i, |e i| ≤ 10) (ho : ∃ i, Odd (e i)) : Correct.Refused (table wt) pk msg₁ p.ct (z - modq e) := by
    obtain ⟨i, hi⟩ := ho
    have lt := i.2
    refine refused_of (short e he) fun h _ c => ?_
    have r : recomputed pk fineBall (z - modq e) = A₁.app (modq (u - e)) := by
      have s (v : Vec 5 Fq) : A₁.app (v - modq e) = A₁.app v - A₁.app (modq e) :=
        eq_sub_of_add_eq (by rw [← Correct.app_add, sub_add_cancel])
      rw [modq_sub, s, ← rz, recomputed, recomputed, show pk.A = A₁ from rfl, s]; abel
    have n (v : Vec 5 ℤ) : nth v ((⟨i.val, by omega⟩ : Fin (6 * 256)) : ℕ) = v i := dif_pos i.2
    have := (congrFun c ⟨i.val, by omega⟩).trans (w1 _)
    rw [r, app_eq, n, n, Pi.sub_apply] at this
    refine hint_ne ?_ hi _ this
    have := abs_le.1 (hu i); have := abs_le.1 (he i)
    rw [abs_le]; omega
  refine ⟨pick_first wt pk, Correct.honest _ Class.c32.row rho A₁ s₁ msg₁ (modq y.1, modq y.2) p
      (Correct.picked_iff.2 (pick_first wt pk)) ⟨z0.trans_lt (by norm_num), ?_, ?_⟩,
    fun m hm => refused_of z0 fun _ c => absurd c (mu_other wt pk hm),
    odd⟩
  · rw [gp]
    exact (Correct.size_small fun i => (h2 i).trans (by norm_num)).trans (by norm_num)
  · refine le_trans (le_of_eq (card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ => ?_))) (Nat.zero_le _)
    simp only [assemble, decide_eq_true_eq, not_not]
    exact (congrArg (useHint false) ((congrFun rz i).trans (app_eq u i))).trans
      ((high_of ((nth_le hu i).trans (by norm_num))).trans (w1 i).symm)
theorem val_pred (S : Fp) : (((S - 1).val : ℕ) : Fq) = (S.val : Fq) - ((if S = 0 then 0 else 1 : ℤ) : Fq) := by
  split_ifs with h
  · subst h; decide +kernel
  · have : (1 : Fp).val ≤ S.val := by rw [ZMod.val_one]; exact Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero S).1 h)
    rw [ZMod.val_sub this, Nat.cast_sub this, ZMod.val_one]; simp
end MoulinHelped.Witness.Keyed
