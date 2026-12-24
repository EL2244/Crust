import Common.Tools.Ring
/-! # The rotations X^g

`rot g` multiplies by the signed monomial `X^g`. In the quotient ring it is the power `ρ^g`, so `rot g` and `rot (-g)` undo each
other. Each value of `rot g v` is one value of `v`, with its sign flipped or kept, from the same element. -/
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

theorem shiftE_divNat (g : ZMod 512) (i : Fin (n * 256)) : (shiftE g n i).divNat = i.divNat := by
  rw [shiftE_apply, divNat_pair]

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

theorem rot_rot (g h : ZMod 512) (v : Vec n S) : rot g (rot h v) = rot (g + h) v := by
  refine ext_ev fun j => ?_
  rw [ev_rot, ev_rot, ev_rot, ← mul_assoc, ← pow_add, ZMod.val_add]
  conv_lhs => rw [← Nat.mod_add_div (g.val + h.val) 512, pow_add, pow_mul, ρ_pow_512, one_pow, mul_one]
theorem rot_zero (v : Vec n S) : rot 0 v = v := ext_ev fun j => by rw [ev_rot]; simp
theorem rot_add (g : ZMod 512) (u v : Vec n S) : rot g (u + v) = rot g u + rot g v := scale_add ..
theorem rot_sub (g : ZMod 512) (u v : Vec n S) : rot g (u - v) = rot g u - rot g v := scale_sub ..
theorem rot_sum {ι : Type} (s : Finset ι) (g : ZMod 512) (v : ι → Vec n S) :
    rot g (∑ j ∈ s, v j) = ∑ j ∈ s, rot g (v j) := scale_sum ..
theorem rot_scale (g : ZMod 512) (c : Fin 256 → ℤ) (v : Vec n S) : rot g (scale c v) = scale c (rot g v) := scale_comm ..
theorem modq_rot (g : ZMod 512) (v : Vec n ℤ) : modq (rot g v) = rot g (modq v) := modq_scale ..
theorem app_rot (A : Mat) (g : ZMod 512) (v : Vec 5 Fq) : A.app (rot g v) = rot g (A.app v) := app_scale ..
theorem image_rot (A : Mat) (g : ZMod 512) (s : Pair) : image A (rot g s.1, rot g s.2) = rot g (image A s) :=
  image_scale ..
theorem rot_bijective (g : ZMod 512) : Bijective (rot g : Vec n S → Vec n S) :=
  bijective_iff_has_inverse.2 ⟨rot (-g), rot_neg_rot g, rot_rot_neg g⟩
/-- A rotation keeps the infinity norm. -/
theorem size_rot (g : ZMod 512) (v : Vec n ℤ) : size (rot g v) = size v := by
  have habs : ∀ i, (rot g v i).natAbs = (v (shiftE g n i)).natAbs := fun i => by
    rw [rot_apply]; split_ifs <;> simp
  unfold size
  apply le_antisymm
  · exact Finset.sup_le fun i _ => (habs i).le.trans (Finset.le_sup (f := fun i => (v i).natAbs) (mem_univ _))
  · refine Finset.sup_le fun i _ => ?_
    have := Finset.le_sup (f := fun i => (rot g v i).natAbs) (mem_univ ((shiftE g n).symm i))
    simpa [habs] using this
end Common
