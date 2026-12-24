import Model.Smooth.Mean2
set_option linter.unusedSectionVars false
namespace Sm
open Lean.Grind Sig Sig.Exp Sm.MeanAux
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo Noise.avgVec th G eps tsum

namespace MeanAux

noncomputable def r1 (t : ℝ) (x : Nat → Int) : ℝ := rhoV 256 (fun _ => t) (fun _ => 0) x
def sh (y : Nat → Int) : Nat → Int := fun i => y (1792 + i)

theorem r1_nonneg (t : ℝ) (x : Nat → Int) : 0 ≤ r1 t x := by
  have := rhoV_pos 256 (fun _ => t) (fun _ => 0) x; unfold r1; grind

theorem rhoV_blocks (m : Nat) (t : ℝ) (y : Nat → Int) :
    rhoV (m * 256) (fun _ => t) (fun _ => 0) y = prodTo m (fun j => r1 t (blk 256 j y)) := by
  unfold r1 rhoV
  rw [prodTo_mul_index]
  exact prodTo_congr (fun j _ => prodTo_congr (fun i hi => by rw [blk_lt j y hi]))

theorem rhoV_split (t₁ t₂ : ℝ) (y : Nat → Int) :
    rhoV 3840 (tv t₁ t₂) (fun _ => 0) y
      = prodTo 7 (fun j => r1 t₁ (blk 256 j (cut 1792 y))) * prodTo 8 (fun i => r1 t₂ (blk 256 i (sh y))) := by
  rw [← rhoV_blocks, ← rhoV_blocks]
  unfold rhoV
  refine (prodTo_split 1792 2048 _).trans ?_
  have a : prodTo 1792 (fun i => rho (tv t₁ t₂ i) ((y i : ℝ) - 0))
      = prodTo (7 * 256) (fun i => rho t₁ (((cut 1792 y i : Int) : ℝ) - 0)) :=
    prodTo_congr (n := 1792) (fun i hi => by rw [cut_lt y hi]; unfold tv; rw [if_pos hi])
  have b : prodTo 2048 (fun i => rho (tv t₁ t₂ (1792 + i)) ((y (1792 + i) : ℝ) - 0))
      = prodTo (8 * 256) (fun i => rho t₂ (((sh y i : Int) : ℝ) - 0)) :=
    prodTo_congr (n := 2048) (fun i _ => by unfold tv sh; rw [if_neg (by omega)])
  rw [← a, ← b]

theorem GV_split (t₁ t₂ : ℝ) : GV 3840 (tv t₁ t₂) = (G t₁ ^ 256) ^ 7 * (G t₂ ^ 256) ^ 8 := by
  unfold GV
  refine (prodTo_split 1792 2048 _).trans ?_
  have a : prodTo 1792 (fun i => G (tv t₁ t₂ i)) = G t₁ ^ 1792 :=
    (prodTo_congr (fun i hi => by unfold tv; rw [if_pos hi])).trans (prodTo_const 1792 _)
  have b : prodTo 2048 (fun i => G (tv t₁ t₂ (1792 + i))) = G t₂ ^ 2048 :=
    (prodTo_congr (fun i _ => by unfold tv; rw [if_neg (by omega)])).trans (prodTo_const 2048 _)
  rw [a, b, pow_pow _ 256 7 1792 rfl, pow_pow _ 256 8 2048 rfl]

theorem blk_cut {j : Nat} (hj : j < 7) (y : Nat → Int) : blk 256 j (cut 1792 y) = blk 256 j y :=
  (supp_blk _ _ _).ext (supp_blk _ _ _) (fun i hi => by rw [blk_lt _ _ hi, blk_lt _ _ hi, cut_lt _ (by omega)])

theorem blk_sh (i : Nat) (y : Nat → Int) : blk 256 i (sh y) = blk 256 (7 + i) y :=
  (supp_blk _ _ _).ext (supp_blk _ _ _) (fun k hk => by
    rw [blk_lt _ _ hk, blk_lt _ _ hk]; unfold sh; congr 1; omega)

theorem zeroSet_cut (y : Nat → Int) : zeroSet (cut 1792 y) = zeroSet y := by
  refine (zeroSet_sub _).1.ext (zeroSet_sub _).1 (fun k hk => ?_)
  have a := (zeroSet_sub (cut 1792 y)).2 k hk
  have b := (zeroSet_sub y).2 k hk
  have c : zeroSet (cut 1792 y) k = 1 ↔ zeroSet y k = 1 := by
    rw [zeroSet_iff _ hk, zeroSet_iff _ hk]
    exact ⟨fun h l hl => by rw [← ev_blk, ← blk_cut hl, ev_blk]; exact h l hl,
      fun h l hl => by rw [← ev_blk, blk_cut hl, ev_blk]; exact h l hl⟩
  omega

variable {t : ℝ}

theorem pI_hasSum (ht : 0 < t) (T : Nat → Nat) : HasSum (fun x => Supp 256 x ∧ InI T x) (r1 t) (pI T t) :=
  mass_hasSum (d := 256) (t := fun _ => t) (fun _ _ => ht) (fun _ => 0) (InI T)

theorem all_hasSum (ht : 0 < t) : HasSum (Supp 256) (r1 t) (th t 0 ^ 256) := by
  have := total_hasSum (d := 256) (t := fun _ => t) (fun _ _ => ht) (fun _ => 0)
  rw [prodTo_const] at this
  exact this

theorem pI_le_all (ht : 0 < t) (T : Nat → Nat) : pI T t ≤ th t 0 ^ 256 :=
  (pI_hasSum ht T).le (all_hasSum ht).ub (fun _ h => h.1) (fun _ _ => Std.le_refl _)

open Classical in
theorem second_part (ht : 0 < t) (T : Nat → Nat) {c : ℝ} (hc : 0 ≤ c) :
    SumLe (Supp 2048) (fun z => prodTo 8 (fun i => c * (iv (InI T (blk 256 i z)) * r1 t (blk 256 i z))))
      ((c * pI T t) ^ 8) := by
  have h1 : HasSum (fun x => Supp 256 x ∧ All x) (fun x => c * (iv (InI T x) * r1 t x)) (c * pI T t) :=
    ((hasSum_iv (pI_hasSum ht T)).mul_left hc).congr (fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩) (fun _ _ => rfl)
  have h2 := hasSum_blocks (α := Int) 8 256 (S := fun _ => All)
    (F := fun _ x => c * (iv (InI T x) * r1 t x)) (fun _ _ => h1)
  rw [prodTo_const] at h2
  exact h2.ub.mono (fun _ h => ⟨h, fun _ _ => trivial⟩) (fun _ _ => Std.le_refl _)

theorem first_fibre (ht : 0 < t) (T : Nat → Nat) :
    SumLe (fun y => Supp 1792 y ∧ zeroSet y = T) (fun y => prodTo 7 (fun j => r1 t (blk 256 j y))) (pI T t ^ 7) := by
  have h2 := hasSum_blocks (α := Int) 7 256 (S := fun _ => InI T) (F := fun _ => r1 t) (fun _ _ => pI_hasSum ht T)
  rw [prodTo_const] at h2
  refine h2.ub.mono (fun y h => ⟨h.1, fun j hj k hk hT => ?_⟩) (fun _ _ => Std.le_refl _)
  rw [← h.2] at hT
  rw [ev_blk]; exact (zeroSet_iff y hk).1 hT j hj

theorem first_all (ht : 0 < t) :
    SumLe (Supp 1792) (fun y => prodTo 7 (fun j => r1 t (blk 256 j y))) ((th t 0 ^ 256) ^ 7) := by
  have h2 := hasSum_blocks (α := Int) 7 256 (S := fun _ => All) (F := fun _ => r1 t)
    (fun _ _ => (all_hasSum ht).congr (fun _ => ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩) (fun _ _ => rfl))
  rw [prodTo_const] at h2
  exact h2.ub.mono (fun _ h => ⟨h, fun _ _ => trivial⟩) (fun _ _ => Std.le_refl _)

theorem G256_pos (ht : 0 < t) : 0 < G t ^ 256 := Noise.pow_pos' (G_pos ht) _

theorem th_ratio (ht : 0 < t) : (G t ^ 256)⁻¹ * th t 0 ^ 256 = (1 + eps t) ^ 256 := by
  have h := G256_pos ht
  have i := Field.mul_inv_cancel (a := G t ^ 256) (by grind)
  rw [th_zero ht, CommSemiring.mul_pow]
  generalize G t ^ 256 = g at *
  generalize (1 + eps t) ^ 256 = e at *
  grind

theorem regroup (x c d u w z : ℝ) : x * (c * d) * (u * w) * z ≤ c * u * (x * z * (d * w)) := by grind
theorem ne_of_pos {x : ℝ} (h : 0 < x) : x ≠ 0 := by grind
theorem one_le_add {e : ℝ} (h : 0 ≤ e) : 1 ≤ 1 + e := by grind
theorem nonneg_of_one_le {x : ℝ} (h : 1 ≤ x) : 0 ≤ x := by grind
theorem sub_one_nonneg {x : ℝ} (h : 1 ≤ x) : 0 ≤ x - 1 := by grind
theorem inv_prod {x y u w : ℝ} (h : x * u = 1) (k : y * w = 1) : u * w * (x * y) = 1 := by grind
theorem unscale {J p a g : ℝ} (i : g * J = 1) (hJ : 0 < J) (h : p ≤ a * g) : J * p ≤ a := by
  have b := Noise.mul_le_left (Std.le_of_lt hJ) h
  have e : J * (a * g) = a := by grind
  rwa [e] at b
theorem swap3 (x J p : ℝ) : x * J * p = J * (x * p) := by grind
theorem le_add_sub {x z A : ℝ} (h : x ≤ z) (hA : 1 ≤ A) : x ≤ A + (z - 1) := by grind
theorem zero3 (u y : ℝ) : 0 * u * y ≤ 0 := by grind
theorem scale4 {x u y z : ℝ} (hx : 0 ≤ x) (h : u * y ≤ z) : x * u * y ≤ z * x := by
  have := Noise.mul_le_left hx h; grind
theorem scale5 {u w x A z : ℝ} (h0 : 0 ≤ u * w) (h : x ≤ A + z) : u * w * x ≤ A * u * w + z * u * w := by
  have := Noise.mul_le_left h0 h; grind
theorem regroup2 (k i r : ℝ) : k * (i * r) = k * r * i := by grind
theorem regroup3 (x j i r : ℝ) : x * j * (i * r) = x * i * (j * r) := by grind
theorem regroup' (A c z x : ℝ) : A * c * z + (0 + x) ≤ c * z * A + x := by grind

end MeanAux

theorem mean_kap {t₁ t₂ : ℝ} (h1 : 0 < t₁) (h2 : 0 < t₂) (π a : Nat → ℝ)
    (hπ : ∀ T, IsSub T → 0 < ones 256 T → pI T t₁ ≤ π (ones 256 T) * G t₁ ^ 256)
    (ha : ∀ T, IsSub T → 0 < ones 256 T → (𝐪ₙ : ℝ) ^ ones 256 T * pI T t₂ ≤ a (ones 256 T) * G t₂ ^ 256)
    (ha1 : ∀ m, 1 ≤ a m) (hπ0 : ∀ m, 0 ≤ π m) :
    Noise.avgVec 𝐪ₙ 14336 (fun v => kap 3840 2048 (tv t₁ t₂) (phi (matOf v)))
      ≤ (1 + eps t₁) ^ 1792 * (1 + eps t₂) ^ 2048
        + sumTo 256 (fun i => (choose 256 (i + 1) : ℝ) * (π (i + 1) ^ 7 * (a (i + 1) ^ 8 - 1))) := by
  classical
  have g1 := G256_pos h1
  have g2 := G256_pos h2
  have j1 := Noise.inv_pos' g1
  have j2 := Noise.inv_pos' g2
  have i1 := Field.mul_inv_cancel (ne_of_pos g1)
  have i2 := Field.mul_inv_cancel (ne_of_pos g2)
  have hQ : (0 : ℝ) ≤ (𝐪ₙ : ℝ) := Noise.cast_nonneg _
  have hA : (1 : ℝ) ≤ (1 + eps t₂) ^ 2048 := Noise.one_le_pow' (one_le_add (eps_nonneg h2)) _
  have hΓ : (GV 3840 (tv t₁ t₂))⁻¹ = (G t₁ ^ 256)⁻¹ ^ 7 * (G t₂ ^ 256)⁻¹ ^ 8 := by
    refine (Field.eq_inv_of_mul_eq_one ?_).symm
    rw [GV_split]
    exact inv_prod (Noise.pow_mul_inv_pow (ne_of_pos g1) 7) (Noise.pow_mul_inv_pow (ne_of_pos g2) 8)
  rw [pow_pow _ 256 7 1792 rfl, ← th_ratio h1, CommSemiring.mul_pow]
  have hA6 : (1 + eps t₂) ^ 2048 = ((G t₂ ^ 256)⁻¹ * th t₂ 0 ^ 256) ^ 8 := by
    rw [th_ratio h2, pow_pow _ 256 8 2048 rfl]
  generalize (1 + eps t₂) ^ 2048 = A at *
  generalize (G t₁ ^ 256)⁻¹ = J₁ at *
  generalize (G t₂ ^ 256)⁻¹ = J₂ at *
  have j5 : 0 ≤ J₁ ^ 7 := pow_nonneg' (Std.le_of_lt j1) 7
  have w0 : ∀ y : Nat → Int, 0 ≤ prodTo 7 (fun j => r1 t₁ (blk 256 j y)) :=
    fun y => prodTo_nonneg (fun _ _ => r1_nonneg _ _)
  have a6 : ∀ m, 0 ≤ a m ^ 8 - 1 := fun m => sub_one_nonneg (Noise.one_le_pow' (ha1 m) 8)
  have c0 : ∀ m : Nat, 0 ≤ (𝐪ₙ : ℝ) ^ m * J₂ := fun m => Noise.mul_nonneg' (pow_nonneg' hQ m) (Std.le_of_lt j2)
  have hα : ∀ T, IsSub T → ((𝐪ₙ : ℝ) ^ ones 256 T * J₂ * pI T t₂) ^ 8
      ≤ A + (if ones 256 T = 0 then 0 else a (ones 256 T) ^ 8 - 1) := by
    intro T hT
    have p0 : 0 ≤ (𝐪ₙ : ℝ) ^ ones 256 T * J₂ * pI T t₂ := Noise.mul_nonneg' (c0 _) (pI_hasSum h2 T).nonneg
    by_cases hm : ones 256 T = 0
    · rw [if_pos hm, hA6, Semiring.add_zero]
      refine pow_le_pow_left' p0 ?_ 8
      rw [hm, Semiring.pow_zero, Semiring.one_mul]
      exact Noise.mul_le_left (Std.le_of_lt j2) (pI_le_all h2 T)
    · rw [if_neg hm]
      refine le_add_sub (pow_le_pow_left' p0 ?_ 8) hA
      rw [swap3]
      exact unscale i2 j2 (ha T hT (by omega))
  have s1 := (first_all h1).mul_left (c := A * J₁ ^ 7) (Noise.mul_nonneg' (nonneg_of_one_le hA) j5)
  have sub := hasSum_subsets 256 (g := fun m => if m = 0 then 0 else π m ^ 7 * (a m ^ 8 - 1)) (fun m _ => by
    split
    · exact Std.le_refl _
    · exact Noise.mul_nonneg' (pow_nonneg' (hπ0 m) 7) (a6 m))
  rw [sumTo_succ', if_pos rfl, Semiring.mul_zero,
    sumTo_congr (g := fun i => (choose 256 (i + 1) : ℝ) * (π (i + 1) ^ 7 * (a (i + 1) ^ 8 - 1)))
      (fun i _ => by rw [if_neg (by omega)])] at sub
  have s2 : SumLe (Supp 1792) (fun y => (if ones 256 (zeroSet y) = 0 then 0 else a (ones 256 (zeroSet y)) ^ 8 - 1)
      * J₁ ^ 7 * prodTo 7 (fun j => r1 t₁ (blk 256 j y))) _ :=
    SumLe.fibre (C := IsSub) zeroSet (fun y _ => zeroSet_sub y) (fun T hT => by
      have h0 : 0 ≤ (if ones 256 T = 0 then 0 else a (ones 256 T) ^ 8 - 1) * J₁ ^ 7 :=
        Noise.mul_nonneg' (by split; exact Std.le_refl _; exact a6 _) j5
      refine (((first_fibre h1 T).mul_left h0).mono (fun _ h => h) (fun y h => by rw [h.2]; exact Std.le_refl _)).trans ?_
      by_cases hm : ones 256 T = 0
      · rw [if_pos hm, if_pos hm]; exact zero3 _ _
      · rw [if_neg hm, if_neg hm]
        have b5 := pow_le_pow_left' (Noise.mul_nonneg' (Std.le_of_lt j1) (pI_hasSum h1 T).nonneg)
          (unscale i1 j1 (hπ T hT (by omega))) 7
        rw [CommSemiring.mul_pow] at b5
        exact scale4 (a6 _) b5) sub.ub
  have s3 : SumLe (Supp 1792) (fun y => J₁ ^ 7 * prodTo 7 (fun j => r1 t₁ (blk 256 j y))
      * ((𝐪ₙ : ℝ) ^ ones 256 (zeroSet y) * J₂ * pI (zeroSet y) t₂) ^ 8) _ :=
    (s1.add s2).mono (fun _ h => h) (fun y _ => scale5 (Noise.mul_nonneg' j5 (w0 y)) (hα _ (zeroSet_sub y)))
  have s4 := SumLe.sigma (S := Supp 1792) (T := fun _ => Supp 2048)
    (F := fun y z => J₁ ^ 7 * prodTo 7 (fun j => r1 t₁ (blk 256 j y)) * prodTo 8 (fun i =>
      (𝐪ₙ : ℝ) ^ ones 256 (zeroSet y) * J₂ * (iv (InI (zeroSet y) (blk 256 i z)) * r1 t₂ (blk 256 i z))))
    (fun y _ => (second_part h2 (zeroSet y) (c0 _)).mul_left (Noise.mul_nonneg' j5 (w0 y))) s3
  have s5 := s4.inj (T := Supp 3840) (fun y => (cut 1792 y, sh y))
    (fun y hy => ⟨supp_cut _ _, fun i hi => hy _ (by omega)⟩)
    (fun y y' hy hy' e => hy.ext hy' (fun i hi => by
      by_cases h : i < 1792
      · have : cut 1792 y i = cut 1792 y' i := congrFun (congrArg Prod.fst e) i
        rwa [cut_lt _ h, cut_lt _ h] at this
      · have : y (1792 + (i - 1792)) = y' (1792 + (i - 1792)) := congrFun (congrArg Prod.snd e) (i - 1792)
        rwa [show 1792 + (i - 1792) = i by omega] at this))
  have ht : ∀ i, i < 3840 → 0 < tv t₁ t₂ i := fun i _ => by unfold tv; split <;> assumption
  have K0 : 0 ≤ (𝐪ₙ : ℝ) ^ 2048 * (J₁ ^ 7 * J₂ ^ 8) :=
    Noise.mul_nonneg' (pow_nonneg' hQ _) (Noise.mul_nonneg' j5 (pow_nonneg' (Std.le_of_lt j2) 8))
  have top := hasSum_avgVec' (S := Supp 3840) 𝐪ₙ 14336
    (F := fun v y => (𝐪ₙ : ℝ) ^ 2048 * (J₁ ^ 7 * J₂ ^ 8)
      * (iv (phi (matOf v) y = fun _ => 0) * rhoV 3840 (tv t₁ t₂) (fun _ => 0) y))
    (g := fun v => kap 3840 2048 (tv t₁ t₂) (phi (matOf v))) (fun v => by
      have e : kap 3840 2048 (tv t₁ t₂) (phi (matOf v)) = (𝐪ₙ : ℝ) ^ 2048 * (J₁ ^ 7 * J₂ ^ 8)
          * mass 3840 (tv t₁ t₂) (fun _ => 0) (fun y => phi (matOf v) y = fun _ => 0) := by
        unfold kap
        rw [Field.div_eq_mul_inv, hΓ, Semiring.mul_assoc, Semiring.mul_assoc, CommSemiring.mul_comm (mass _ _ _ _)]
      rw [e]
      exact (hasSum_iv (mass_hasSum ht (fun _ => 0) (fun y => phi (matOf v) y = fun _ => 0))).mul_left K0)
  refine Std.le_trans (top.least _ (s5.mono (fun _ h => h) (fun y _ => ?_))) ?_
  · have e1 : Noise.avgVec 𝐪ₙ 14336 (fun v => (𝐪ₙ : ℝ) ^ 2048 * (J₁ ^ 7 * J₂ ^ 8)
        * (iv (phi (matOf v) y = fun _ => 0) * rhoV 3840 (tv t₁ t₂) (fun _ => 0) y))
        = (𝐪ₙ : ℝ) ^ 2048 * (J₁ ^ 7 * J₂ ^ 8) * rhoV 3840 (tv t₁ t₂) (fun _ => 0) y
          * Noise.avgVec 𝐪ₙ 14336 (fun v => (iv (phi (matOf v) y = fun _ => 0) : ℝ)) := by
      rw [← Noise.avgVec_mul_left]
      exact Noise.avgVec_congr _ (fun v _ => regroup2 _ _ _)
    have e2 := share_kernel y
    have e3 : prodTo 8 (fun i => (𝐪ₙ : ℝ) ^ ones 256 (zeroSet y) * J₂
          * (iv (InI (zeroSet y) (blk 256 i (sh y))) * r1 t₂ (blk 256 i (sh y))))
        = prodTo 8 (fun i => (𝐪ₙ : ℝ) ^ ones 256 (zeroSet y) * iv (InI (zeroSet y) (blk 256 (7 + i) y)))
          * (J₂ ^ 8 * prodTo 8 (fun i => r1 t₂ (blk 256 i (sh y)))) := by
      rw [← prodTo_const 8 J₂, ← prodTo_mul, ← prodTo_mul]
      exact prodTo_congr (fun i _ => by
        rw [← blk_sh]; exact regroup3 _ _ _ _)
    have key : (𝐪ₙ : ℝ) ^ 2048 * (J₁ ^ 7 * J₂ ^ 8) * rhoV 3840 (tv t₁ t₂) (fun _ => 0) y
          * Noise.avgVec 𝐪ₙ 14336 (fun v => (iv (phi (matOf v) y = fun _ => 0) : ℝ))
        ≤ J₁ ^ 7 * prodTo 7 (fun j => r1 t₁ (blk 256 j (cut 1792 y))) * prodTo 8 (fun i =>
          (𝐪ₙ : ℝ) ^ ones 256 (zeroSet (cut 1792 y)) * J₂
            * (iv (InI (zeroSet (cut 1792 y)) (blk 256 i (sh y))) * r1 t₂ (blk 256 i (sh y)))) := by
      rw [zeroSet_cut, e3, ← e2, rhoV_split]
      exact regroup _ _ _ _ _ _
    rw [← e1] at key
    exact key
  · exact regroup' _ _ _ _

end Sm
