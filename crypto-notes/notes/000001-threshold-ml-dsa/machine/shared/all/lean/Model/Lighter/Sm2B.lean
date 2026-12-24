import Model.Lighter.Sm2A
/-! The mean of the Gaussian mass of the kernel over uniform matrices, for any k and l. -/
set_option linter.unusedSectionVars false
set_option maxRecDepth 4000
namespace Lighter.Sm2
open Lean.Grind Sig Sig.Exp Sm Sm.MeanAux
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo Noise.avgVec th G eps tsum

def shG (l : Nat) (y : Nat → Int) : Nat → Int := fun i => y (l * 256 + i)
variable {k l : Nat} {t : ℝ}

theorem rhoV_splitG (t₁ t₂ : ℝ) (y : Nat → Int) :
    rhoV (l * 256 + k * 256) (tvG l t₁ t₂) (fun _ => 0) y
      = prodTo l (fun j => r1 t₁ (blk 256 j (cut (l * 256) y))) * prodTo k (fun i => r1 t₂ (blk 256 i (shG l y))) := by
  rw [← rhoV_blocks, ← rhoV_blocks]
  unfold rhoV
  refine (prodTo_split (l * 256) (k * 256) _).trans ?_
  have a : prodTo (l * 256) (fun i => rho (tvG l t₁ t₂ i) ((y i : ℝ) - 0))
      = prodTo (l * 256) (fun i => rho t₁ (((cut (l * 256) y i : Int) : ℝ) - 0)) :=
    prodTo_congr (n := (l * 256)) (fun i hi => by rw [cut_lt y hi]; unfold tvG; rw [if_pos hi])
  have b : prodTo (k * 256) (fun i => rho (tvG l t₁ t₂ ((l * 256) + i)) ((y ((l * 256) + i) : ℝ) - 0))
      = prodTo (k * 256) (fun i => rho t₂ (((shG l y i : Int) : ℝ) - 0)) :=
    prodTo_congr (n := (k * 256)) (fun i _ => by unfold tvG shG; rw [if_neg (by omega)])
  rw [← a, ← b]

theorem GV_splitG (t₁ t₂ : ℝ) : GV (l * 256 + k * 256) (tvG l t₁ t₂) = (G t₁ ^ 256) ^ l * (G t₂ ^ 256) ^ k := by
  unfold GV
  refine (prodTo_split (l * 256) (k * 256) _).trans ?_
  have a : prodTo (l * 256) (fun i => G (tvG l t₁ t₂ i)) = G t₁ ^ (l * 256) :=
    (prodTo_congr (fun i hi => by unfold tvG; rw [if_pos hi])).trans (prodTo_const (l * 256) _)
  have b : prodTo (k * 256) (fun i => G (tvG l t₁ t₂ ((l * 256) + i))) = G t₂ ^ (k * 256) :=
    (prodTo_congr (fun i _ => by unfold tvG; rw [if_neg (by omega)])).trans (prodTo_const (k * 256) _)
  rw [a, b, pow_pow _ 256 l (l * 256) (Nat.mul_comm _ _), pow_pow _ 256 k (k * 256) (Nat.mul_comm _ _)]

theorem blk_cutG {j : Nat} (hj : j < l) (y : Nat → Int) : blk 256 j (cut (l * 256) y) = blk 256 j y :=
  (supp_blk _ _ _).ext (supp_blk _ _ _) (fun i hi => by rw [blk_lt _ _ hi, blk_lt _ _ hi, cut_lt _ (by omega)])

theorem blk_shG (i : Nat) (y : Nat → Int) : blk 256 i (shG l y) = blk 256 (l + i) y :=
  (supp_blk _ _ _).ext (supp_blk _ _ _) (fun a hk => by
    rw [blk_lt _ _ hk, blk_lt _ _ hk]; unfold shG; congr 1; omega)

theorem zs_cut (y : Nat → Int) : zs l (cut (l * 256) y) = zs l y := by
  refine (zs_sub _).1.ext (zs_sub _).1 (fun k hk => ?_)
  have a := (zs_sub (l := l) (cut (l * 256) y)).2 k hk
  have b := (zs_sub (l := l) y).2 k hk
  have c : zs l (cut (l * 256) y) k = 1 ↔ zs l y k = 1 := by
    rw [zs_iff _ hk, zs_iff _ hk]
    exact ⟨fun h c hl => by rw [← ev_blk, ← blk_cutG hl, ev_blk]; exact h c hl,
      fun h c hl => by rw [← ev_blk, blk_cutG hl, ev_blk]; exact h c hl⟩
  omega

open Classical in
theorem second_partG (ht : 0 < t) (T : Nat → Nat) {c : ℝ} (hc : 0 ≤ c) :
    SumLe (Supp (k * 256)) (fun z => prodTo k (fun i => c * (iv (InI T (blk 256 i z)) * r1 t (blk 256 i z))))
      ((c * pI T t) ^ k) := by
  have h1 : HasSum (fun x => Supp 256 x ∧ All x) (fun x => c * (iv (InI T x) * r1 t x)) (c * pI T t) :=
    ((hasSum_iv (MeanAux.pI_hasSum ht T)).mul_left hc).congr (fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩) (fun _ _ => rfl)
  have h2 := hasSum_blocks (α := Int) k 256 (S := fun _ => All)
    (F := fun _ x => c * (iv (InI T x) * r1 t x)) (fun _ _ => h1)
  rw [prodTo_const] at h2
  exact h2.ub.mono (fun _ h => ⟨h, fun _ _ => trivial⟩) (fun _ _ => Std.le_refl _)

theorem first_fibreG (ht : 0 < t) (T : Nat → Nat) :
    SumLe (fun y => Supp (l * 256) y ∧ zs l y = T) (fun y => prodTo l (fun j => r1 t (blk 256 j y))) (pI T t ^ l) := by
  have h2 := hasSum_blocks (α := Int) l 256 (S := fun _ => InI T) (F := fun _ => r1 t) (fun _ _ => MeanAux.pI_hasSum ht T)
  rw [prodTo_const] at h2
  refine h2.ub.mono (fun y h => ⟨h.1, fun j hj k hk hT => ?_⟩) (fun _ _ => Std.le_refl _)
  rw [← h.2] at hT
  rw [ev_blk]; exact (zs_iff y hk).1 hT j hj

theorem first_allG (ht : 0 < t) :
    SumLe (Supp (l * 256)) (fun y => prodTo l (fun j => r1 t (blk 256 j y))) ((th t 0 ^ 256) ^ l) := by
  have h2 := hasSum_blocks (α := Int) l 256 (S := fun _ => All) (F := fun _ => r1 t)
    (fun _ _ => (MeanAux.all_hasSum ht).congr (fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩) (fun _ _ => rfl))
  rw [prodTo_const] at h2
  exact h2.ub.mono (fun _ h => ⟨h, fun _ _ => trivial⟩) (fun _ _ => Std.le_refl _)

theorem mean_kapG (hl : 0 < l) {t₁ t₂ : ℝ} (h1 : 0 < t₁) (h2 : 0 < t₂) (π a : Nat → ℝ)
    (hπ : ∀ T, IsSub T → 0 < ones 256 T → pI T t₁ ≤ π (ones 256 T) * G t₁ ^ 256)
    (ha : ∀ T, IsSub T → 0 < ones 256 T → (𝐪ₙ : ℝ) ^ ones 256 T * pI T t₂ ≤ a (ones 256 T) * G t₂ ^ 256)
    (ha1 : ∀ m, 1 ≤ a m) (hπ0 : ∀ m, 0 ≤ π m) :
    Noise.avgVec 𝐪ₙ (k * (l * 256)) (fun v => kap (l * 256 + k * 256) (k * 256) (tvG l t₁ t₂) (phiG k l (matG l v)))
      ≤ (1 + eps t₁) ^ (l * 256) * (1 + eps t₂) ^ (k * 256)
        + sumTo 256 (fun i => (choose 256 (i + 1) : ℝ) * (π (i + 1) ^ l * (a (i + 1) ^ k - 1))) := by
  classical
  have g1 := G256_pos h1
  have g2 := G256_pos h2
  have j1 := Noise.inv_pos' g1
  have j2 := Noise.inv_pos' g2
  have i1 := Field.mul_inv_cancel (ne_of_pos g1)
  have i2 := Field.mul_inv_cancel (ne_of_pos g2)
  have hQ : (0 : ℝ) ≤ (𝐪ₙ : ℝ) := Noise.cast_nonneg _
  have hA : (1 : ℝ) ≤ (1 + eps t₂) ^ (k * 256) := Noise.one_le_pow' (one_le_add (eps_nonneg h2)) _
  have hΓ : (GV (l * 256 + k * 256) (tvG l t₁ t₂))⁻¹ = (G t₁ ^ 256)⁻¹ ^ l * (G t₂ ^ 256)⁻¹ ^ k := by
    refine (Field.eq_inv_of_mul_eq_one ?_).symm
    rw [GV_splitG]
    exact inv_prod (Noise.pow_mul_inv_pow (ne_of_pos g1) l) (Noise.pow_mul_inv_pow (ne_of_pos g2) k)
  rw [pow_pow _ 256 l (l * 256) (Nat.mul_comm _ _), ← th_ratio h1, CommSemiring.mul_pow]
  have hA6 : (1 + eps t₂) ^ (k * 256) = ((G t₂ ^ 256)⁻¹ * th t₂ 0 ^ 256) ^ k := by
    rw [th_ratio h2, pow_pow _ 256 k (k * 256) (Nat.mul_comm _ _)]
  generalize (1 + eps t₂) ^ (k * 256) = A at *
  generalize (G t₁ ^ 256)⁻¹ = J₁ at *
  generalize (G t₂ ^ 256)⁻¹ = J₂ at *
  have j5 : 0 ≤ J₁ ^ l := pow_nonneg' (Std.le_of_lt j1) l
  have w0 : ∀ y : Nat → Int, 0 ≤ prodTo l (fun j => r1 t₁ (blk 256 j y)) :=
    fun y => prodTo_nonneg (fun _ _ => r1_nonneg _ _)
  have a6 : ∀ m, 0 ≤ a m ^ k - 1 := fun m => sub_one_nonneg (Noise.one_le_pow' (ha1 m) k)
  have c0 : ∀ m : Nat, 0 ≤ (𝐪ₙ : ℝ) ^ m * J₂ := fun m => Noise.mul_nonneg' (pow_nonneg' hQ m) (Std.le_of_lt j2)
  have hα : ∀ T, IsSub T → ((𝐪ₙ : ℝ) ^ ones 256 T * J₂ * pI T t₂) ^ k
      ≤ A + (if ones 256 T = 0 then 0 else a (ones 256 T) ^ k - 1) := by
    intro T hT
    have p0 : 0 ≤ (𝐪ₙ : ℝ) ^ ones 256 T * J₂ * pI T t₂ := Noise.mul_nonneg' (c0 _) (MeanAux.pI_hasSum h2 T).nonneg
    by_cases hm : ones 256 T = 0
    · rw [if_pos hm, hA6, Semiring.add_zero]
      refine pow_le_pow_left' p0 ?_ k
      rw [hm, Semiring.pow_zero, Semiring.one_mul]
      exact Noise.mul_le_left (Std.le_of_lt j2) (pI_le_all h2 T)
    · rw [if_neg hm]
      refine le_add_sub (pow_le_pow_left' p0 ?_ k) hA
      rw [swap3]
      exact unscale i2 j2 (ha T hT (by omega))
  have s1 := (first_allG (l := l) h1).mul_left (c := A * J₁ ^ l) (Noise.mul_nonneg' (nonneg_of_one_le hA) j5)
  have sub := hasSum_subsets 256 (g := fun m => if m = 0 then 0 else π m ^ l * (a m ^ k - 1)) (fun m _ => by
    split
    · exact Std.le_refl _
    · exact Noise.mul_nonneg' (pow_nonneg' (hπ0 m) l) (a6 m))
  rw [sumTo_succ', if_pos rfl, Semiring.mul_zero,
    sumTo_congr (g := fun i => (choose 256 (i + 1) : ℝ) * (π (i + 1) ^ l * (a (i + 1) ^ k - 1)))
      (fun i _ => by rw [if_neg (by omega)])] at sub
  have s2 : SumLe (Supp (l * 256)) (fun y => (if ones 256 (zs l y) = 0 then 0 else a (ones 256 (zs l y)) ^ k - 1)
      * J₁ ^ l * prodTo l (fun j => r1 t₁ (blk 256 j y))) _ :=
    SumLe.fibre (C := IsSub) (zs l) (fun y _ => zs_sub y) (fun T hT => by
      have h0 : 0 ≤ (if ones 256 T = 0 then 0 else a (ones 256 T) ^ k - 1) * J₁ ^ l :=
        Noise.mul_nonneg' (by split; exact Std.le_refl _; exact a6 _) j5
      refine (((first_fibreG (l := l) h1 T).mul_left h0).mono (fun _ h => h) (fun y h => by rw [h.2]; exact Std.le_refl _)).trans ?_
      by_cases hm : ones 256 T = 0
      · rw [if_pos hm, if_pos hm]; exact zero3 _ _
      · rw [if_neg hm, if_neg hm]
        have b5 := pow_le_pow_left' (Noise.mul_nonneg' (Std.le_of_lt j1) (MeanAux.pI_hasSum h1 T).nonneg)
          (unscale i1 j1 (hπ T hT (by omega))) l
        rw [CommSemiring.mul_pow] at b5
        exact scale4 (a6 _) b5) sub.ub
  have s3 : SumLe (Supp (l * 256)) (fun y => J₁ ^ l * prodTo l (fun j => r1 t₁ (blk 256 j y))
      * ((𝐪ₙ : ℝ) ^ ones 256 (zs l y) * J₂ * pI (zs l y) t₂) ^ k) _ :=
    (s1.add s2).mono (fun _ h => h) (fun y _ => scale5 (Noise.mul_nonneg' j5 (w0 y)) (hα _ (zs_sub y)))
  have s4 := SumLe.sigma (S := Supp (l * 256)) (T := fun _ => Supp (k * 256))
    (F := fun y z => J₁ ^ l * prodTo l (fun j => r1 t₁ (blk 256 j y)) * prodTo k (fun i =>
      (𝐪ₙ : ℝ) ^ ones 256 (zs l y) * J₂ * (iv (InI (zs l y) (blk 256 i z)) * r1 t₂ (blk 256 i z))))
    (fun y _ => (second_partG (k := k) h2 (zs l y) (c0 _)).mul_left (Noise.mul_nonneg' j5 (w0 y))) s3
  have s5 := s4.inj (T := Supp (l * 256 + k * 256)) (fun y => (cut (l * 256) y, shG l y))
    (fun y hy => ⟨supp_cut _ _, fun i hi => hy (l * 256 + i) (by omega)⟩)
    (fun y y' hy hy' e => hy.ext hy' (fun i hi => by
      by_cases h : i < (l * 256)
      · have : cut (l * 256) y i = cut (l * 256) y' i := congrFun (congrArg Prod.fst e) i
        rwa [cut_lt _ h, cut_lt _ h] at this
      · have : y ((l * 256) + (i - (l * 256))) = y' ((l * 256) + (i - (l * 256))) := congrFun (congrArg Prod.snd e) (i - (l * 256))
        rwa [show (l * 256) + (i - (l * 256)) = i by omega] at this))
  have ht : ∀ i, i < (l * 256 + k * 256) → 0 < tvG l t₁ t₂ i := fun i _ => by unfold tvG; split <;> assumption
  have K0 : 0 ≤ (𝐪ₙ : ℝ) ^ (k * 256) * (J₁ ^ l * J₂ ^ k) :=
    Noise.mul_nonneg' (pow_nonneg' hQ _) (Noise.mul_nonneg' j5 (pow_nonneg' (Std.le_of_lt j2) k))
  have top := hasSum_avgVec' (S := Supp (l * 256 + k * 256)) 𝐪ₙ (k * (l * 256))
    (F := fun v y => (𝐪ₙ : ℝ) ^ (k * 256) * (J₁ ^ l * J₂ ^ k)
      * (iv (phiG k l (matG l v) y = fun _ => 0) * rhoV (l * 256 + k * 256) (tvG l t₁ t₂) (fun _ => 0) y))
    (g := fun v => kap (l * 256 + k * 256) (k * 256) (tvG l t₁ t₂) (phiG k l (matG l v))) (fun v => by
      have e : kap (l * 256 + k * 256) (k * 256) (tvG l t₁ t₂) (phiG k l (matG l v)) = (𝐪ₙ : ℝ) ^ (k * 256) * (J₁ ^ l * J₂ ^ k)
          * mass (l * 256 + k * 256) (tvG l t₁ t₂) (fun _ => 0) (fun y => phiG k l (matG l v) y = fun _ => 0) := by
        unfold kap
        rw [Field.div_eq_mul_inv, hΓ, Semiring.mul_assoc, Semiring.mul_assoc, CommSemiring.mul_comm (mass _ _ _ _)]
      rw [e]
      exact (hasSum_iv (mass_hasSum ht (fun _ => 0) (fun y => phiG k l (matG l v) y = fun _ => 0))).mul_left K0)
  refine Std.le_trans (top.least _ (s5.mono (fun _ h => h) (fun y _ => ?_))) ?_
  · have e1 : Noise.avgVec 𝐪ₙ (k * (l * 256)) (fun v => (𝐪ₙ : ℝ) ^ (k * 256) * (J₁ ^ l * J₂ ^ k)
        * (iv (phiG k l (matG l v) y = fun _ => 0) * rhoV (l * 256 + k * 256) (tvG l t₁ t₂) (fun _ => 0) y))
        = (𝐪ₙ : ℝ) ^ (k * 256) * (J₁ ^ l * J₂ ^ k) * rhoV (l * 256 + k * 256) (tvG l t₁ t₂) (fun _ => 0) y
          * Noise.avgVec 𝐪ₙ (k * (l * 256)) (fun v => (iv (phiG k l (matG l v) y = fun _ => 0) : ℝ)) := by
      rw [← Noise.avgVec_mul_left]
      exact Noise.avgVec_congr _ (fun v _ => regroup2 _ _ _)
    have e2 := share_kernelG (k := k) hl y
    have e3 : prodTo k (fun i => (𝐪ₙ : ℝ) ^ ones 256 (zs l y) * J₂
          * (iv (InI (zs l y) (blk 256 i (shG l y))) * r1 t₂ (blk 256 i (shG l y))))
        = prodTo k (fun i => (𝐪ₙ : ℝ) ^ ones 256 (zs l y) * iv (InI (zs l y) (blk 256 (l + i) y)))
          * (J₂ ^ k * prodTo k (fun i => r1 t₂ (blk 256 i (shG l y)))) := by
      rw [← prodTo_const k J₂, ← prodTo_mul, ← prodTo_mul]
      exact prodTo_congr (fun i _ => by
        rw [← blk_shG]; exact regroup3 _ _ _ _)
    have key : (𝐪ₙ : ℝ) ^ (k * 256) * (J₁ ^ l * J₂ ^ k) * rhoV (l * 256 + k * 256) (tvG l t₁ t₂) (fun _ => 0) y
          * Noise.avgVec 𝐪ₙ (k * (l * 256)) (fun v => (iv (phiG k l (matG l v) y = fun _ => 0) : ℝ))
        ≤ J₁ ^ l * prodTo l (fun j => r1 t₁ (blk 256 j (cut (l * 256) y))) * prodTo k (fun i =>
          (𝐪ₙ : ℝ) ^ ones 256 (zs l (cut (l * 256) y)) * J₂
            * (iv (InI (zs l (cut (l * 256) y)) (blk 256 i (shG l y))) * r1 t₂ (blk 256 i (shG l y)))) := by
      rw [zs_cut, e3, ← e2, rhoV_splitG]
      exact regroup _ _ _ _ _ _
    rw [← e1] at key
    exact key
  · exact regroup' _ _ _ _

end Lighter.Sm2
