import Ml87.Common.Tools.Ring
-- A copy of `Common.Tools.RingRot` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The rotations X^g -/
noncomputable section
namespace Common
open Classical Finset Polynomial Function
variable {S : Type} [CommRing S] {n : ℕ}
namespace Negacyclic
/-- The coefficients of X^g. -/
def mono (g : ZMod 512) : Fin 256 → ℤ := fun k => if g.val = k then 1 else if g.val = k + 256 then -1 else 0

theorem rot_eq (g : ZMod 512) (v : Vec n S) : rot g v = scale (mono g) v := rfl

theorem ev_mono (g : ZMod 512) : ev (fun k => ((mono g k : ℤ) : S)) = (ρ : Rg S) ^ g.val := by
  have hg := ZMod.val_lt g
  simp only [ev, mono]
  by_cases h : g.val < 256
  · rw [sum_eq_single ⟨g.val, h⟩]
    · simp only [if_true, Int.cast_one, map_one, one_mul]
    · intro b _ hb
      have h1 : g.val ≠ b := fun e => hb (Fin.ext e.symm)
      have h2 : g.val ≠ (b : ℕ) + 256 := by omega
      simp only [h1, h2, if_false, Int.cast_zero, map_zero, zero_mul]
    · intro hn; exact absurd (mem_univ _) hn
  · rw [sum_eq_single ⟨g.val - 256, by omega⟩]
    · rw [if_neg (show g.val ≠ ((⟨g.val - 256, by omega⟩ : Fin 256) : ℕ) by simp only; omega),
        if_pos (show g.val = ((⟨g.val - 256, by omega⟩ : Fin 256) : ℕ) + 256 by simp only; omega)]
      obtain ⟨m, hm⟩ : ∃ m, g.val = m + 256 := ⟨g.val - 256, by omega⟩
      simp only [hm, Nat.add_sub_cancel, Int.cast_neg, Int.cast_one, map_neg, map_one, neg_one_mul,
        pow_add, ρ_pow]
      ring
    · intro b _ hb
      have h1 : g.val ≠ b := by omega
      have h2 : g.val ≠ (b : ℕ) + 256 := fun e => hb (Fin.ext (by simp only; omega))
      simp only [h1, h2, if_false, Int.cast_zero, map_zero, zero_mul]
    · intro hn; exact absurd (mem_univ _) hn

theorem ev_rot (g : ZMod 512) (v : Vec n S) (j : Fin n) : ev (elt (rot g v) j) = ρ ^ g.val * ev (elt v j) := by
  rw [rot_eq, ev_scale, ev_mono]

theorem ρ_pow_512 : (ρ : Rg S) ^ 512 = 1 := by
  rw [show 512 = 256 * 2 from rfl, pow_mul, ρ_pow]; norm_num

theorem val_add_neg (g : ZMod 512) : g.val + (-g).val = 0 ∨ g.val + (-g).val = 512 := by
  rcases eq_or_ne g 0 with h | h
  · left; simp [h]
  · right
    rw [ZMod.neg_val, if_neg h]
    have := ZMod.val_lt g
    omega

/-- The place from which rot g takes value (j, k): (j, k - h) for h = g mod 256. -/
def shiftE (g : ZMod 512) (n : ℕ) : Equiv.Perm (Fin (n * 256)) :=
  (finProdFinEquiv.symm.trans ((Equiv.refl (Fin n)).prodCongr (Equiv.subRight
    (⟨g.val % 256, Nat.mod_lt _ (by norm_num)⟩ : Fin 256)))).trans finProdFinEquiv

/-- The sign of value (j, k) of rot g v. -/
def flip (g : ZMod 512) (n : ℕ) (i : Fin (n * 256)) : Bool :=
  xor (decide (256 ≤ g.val)) (decide ¬ (i.modNat - (⟨g.val % 256, Nat.mod_lt _ (by norm_num)⟩ : Fin 256) ≤ i.modNat))

theorem shiftE_apply (g : ZMod 512) (i : Fin (n * 256)) :
    shiftE g n i = finProdFinEquiv (i.divNat, i.modNat - ⟨g.val % 256, Nat.mod_lt _ (by norm_num)⟩) := rfl

theorem rot_apply (g : ZMod 512) (v : Vec n S) (i : Fin (n * 256)) :
    rot g v i = if flip g n i then -v (shiftE g n i) else v (shiftE g n i) := by
  set h : Fin 256 := ⟨g.val % 256, Nat.mod_lt _ (by norm_num)⟩ with hh
  have hg := ZMod.val_lt g
  have hv : ((h : Fin 256) : ℕ) = g.val % 256 := rfl
  simp only [rot, scale, ringMul]
  rw [sum_eq_single (i.modNat - h)]
  · rw [shiftE_apply, ← hh]
    have hk : i.modNat - (i.modNat - h) = h := by simp
    rw [hk]
    simp only [flip, ← hh]
    by_cases h1 : g.val < 256
    · rw [if_pos (show g.val = (h : ℕ) by rw [hv]; omega)]
      have e2 : decide (256 ≤ g.val) = false := by simp only [decide_eq_false_iff_not]; omega
      rw [e2]
      by_cases hc : i.modNat - h ≤ i.modNat <;> simp [hc]
    · rw [if_neg (show g.val ≠ (h : ℕ) by rw [hv]; omega), if_pos (show g.val = (h : ℕ) + 256 by rw [hv]; omega)]
      have e2 : decide (256 ≤ g.val) = true := by simp only [decide_eq_true_eq]; omega
      rw [e2]
      by_cases hc : i.modNat - h ≤ i.modNat <;> simp [hc]
  · intro b _ hb
    have hne : i.modNat - b ≠ h := by
      intro e; apply hb; rw [← e]; simp
    have h1 : g.val ≠ ((i.modNat - b : Fin 256) : ℕ) := by
      intro e; apply hne; ext; rw [hv, ← e]; omega
    have h2 : g.val ≠ ((i.modNat - b : Fin 256) : ℕ) + 256 := by
      intro e; apply hne; ext; rw [hv, e]; omega
    simp only [h1, h2, if_false, Int.cast_zero, zero_mul, ite_self, neg_zero]
  · intro hn; exact absurd (mem_univ _) hn

end Negacyclic
open Negacyclic

theorem rot_rot_neg (g : ZMod 512) (v : Vec n S) : rot g (rot (-g) v) = v := by
  refine ext_ev fun j => ?_
  rw [ev_rot, ev_rot, ← mul_assoc, ← pow_add]
  rcases val_add_neg g with h | h <;> simp [h, ρ_pow_512]

theorem rot_neg_rot (g : ZMod 512) (v : Vec n S) : rot (-g) (rot g v) = v := by
  simpa using rot_rot_neg (-g) v

theorem rot_add (g : ZMod 512) (u v : Vec n S) : rot g (u + v) = rot g u + rot g v := scale_add ..
theorem rot_sub (g : ZMod 512) (u v : Vec n S) : rot g (u - v) = rot g u - rot g v := scale_sub ..
theorem modq_rot (g : ZMod 512) (v : Vec n ℤ) : modq (rot g v) = rot g (modq v) := modq_scale ..
theorem app_rot (A : Mat) (g : ZMod 512) (v : Vec 7 Fq) : A.app (rot g v) = rot g (A.app v) := app_scale ..
theorem image_rot (A : Mat) (g : ZMod 512) (s : Pair) : image A (rot g s.1, rot g s.2) = rot g (image A s) :=
  image_scale ..
end Common
