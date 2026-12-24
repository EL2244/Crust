import MoulinMajority.Model.Bytes.Game
import MoulinMajority.Model.Bytes.MixedQueries
import MoulinMajority.Proof.TopJoinNum
open Common Shared.Gauss Moulin.Proof.Box MoulinMajority.Reduction
noncomputable section
namespace MoulinMajority.Byte
open Classical Finset Shared.Games Moulin.Proof MoulinMajority _root_.Real
open Common (Gains Sends)
open Moulin.Proof.Box (Ora X)
open Moulin.Proof.Chain (eTable_le moves_le)
set_option exponentiation.threshold 6000
variable {G : Setup} {α : Type}

theorem near_final {c x kems X E Z B₁ B₂ x₀ : ℝ} (h : Near c (x + kems) X E) (c0 : 0 ≤ c) (hX : X ≤ x₀)
    (hE : x + E ≤ B₁ + B₂) (hk : kems ≤ Z) : c ≤ (x₀ + √(Z + B₁ + B₂)) ^ 2 := by
  unfold Near at h
  have s : √(x + kems + E) ≤ √(Z + B₁ + B₂) := Real.sqrt_le_sqrt (by linarith)
  have : √c ≤ x₀ + √(Z + B₁ + B₂) := by linarith
  calc c = √c ^ 2 := (Real.sq_sqrt c0).symm
    _ ≤ (x₀ + √(Z + B₁ + B₂)) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) this 2

theorem staged_fresh (v : Gains) (n0 n1 K : ℕ) :
    ((((v.under (2 * ·) n0).under id 0).under (max · 1) 0).under id n1).freshE 1 K = v.freshE 2 (K + n1 + n0) ∧
    ((((v.under (2 * ·) n0).under id 0).under (max · 1) 0).under id n1).freshX 1 K = v.freshX 2 (K + n1 + n0) := by
  constructor <;> funext m μ <;> simp only [Gains.under, id, max_self, one_mul, mul_one, mul_zero, add_zero]

theorem staged_collide (v : Gains) (n0 x : ℕ) (μ : ℝ) :
    (((v.under (2 * ·) n0).under id 0).under (max · 1) 0).collide 1 x μ = v.collide 2 (x + n0) μ := by
  simp only [Gains.under, id, max_self, one_mul, mul_one, mul_zero, add_zero]

theorem price_small {Q D H N : ℝ} (q0 : 0 ≤ Q) (hq : Q ≤ 2 ^ 180) (_d0 : 0 ≤ D) (hd : D ≤ 2 ^ 32) (h0 : 0 ≤ H)
    (hh : H ≤ 2 ^ 180) (n0 : 0 ≤ N) (hn : N ≤ 2 ^ 113) :
    Mix.price (3 * Q) (3 * D) (N + 2 * H) (1 / 2 ^ 512) ≤ 1 / 2 ^ 100 := by
  unfold Mix.price
  have a : 2 * (3 * D) * (3 * Q) ≤ (2 ^ 109) ^ 2 := by
    calc 2 * (3 * D) * (3 * Q) ≤ 2 * (3 * 2 ^ 32) * (3 * 2 ^ 180) := by gcongr
      _ ≤ (2 ^ 109) ^ 2 := by norm_num
  have b : 6 * (N + 2 * H) ≤ (2 ^ 93) ^ 2 := by
    calc 6 * (N + 2 * H) ≤ 6 * (2 ^ 113 + 2 * 2 ^ 180) := by gcongr
      _ ≤ (2 ^ 93) ^ 2 := by norm_num
  have sa : √(2 * (3 * D) * (3 * Q)) ≤ 2 ^ 109 := (Real.sqrt_le_sqrt a).trans_eq (Real.sqrt_sq (by norm_num))
  have sb : √(6 * (N + 2 * H)) ≤ 2 ^ 93 := (Real.sqrt_le_sqrt b).trans_eq (Real.sqrt_sq (by norm_num))
  have s : 8 * √(2 * (3 * D) * (3 * Q)) + √(6 * (N + 2 * H)) ≤ 2 ^ 113 := by
    linarith [show (8 : ℝ) * 2 ^ 109 + 2 ^ 93 ≤ 2 ^ 113 by norm_num]
  have c : (3 * Q + (N + 2 * H)) * (1 / 2 ^ 512) ≤ 2 ^ 183 * (1 / 2 ^ 512) := by
    gcongr
    linarith [show (3 : ℝ) * 2 ^ 180 + 2 ^ 113 + 2 * 2 ^ 180 ≤ 2 ^ 183 by norm_num]
  calc (8 * √(2 * (3 * D) * (3 * Q)) + √(6 * (N + 2 * H))) ^ 2 * ((3 * Q + (N + 2 * H)) * (1 / 2 ^ 512))
      ≤ (2 ^ 113) ^ 2 * (2 ^ 183 * (1 / 2 ^ 512)) := by gcongr
    _ ≤ 1 / 2 ^ 100 := by norm_num

theorem calls_le {M : ℕ} (hM : M ≤ 2 ^ 70) : (calls M : ℝ) ≤ 2 ^ 111 := by
  have : calls M ≤ 2 ^ 111 := by unfold calls; omega
  exact_mod_cast this

theorem u_collide_mixed {n d h M : ℕ} (hn : n ≤ 2 ^ 180) (hd : d ≤ 2 ^ 32) (hh : h ≤ 2 ^ 180) (hM : M ≤ 2 ^ 70) :
    ((((Mix.mixed n d h).under (2 * ·) (2 ^ 3 * (M + 2))).under id 0).under (max · 1) 0).collide 1
      (1024 * (2 ^ 30 * (M + 2) + 2)) (1 / 2 ^ 512) ≤ 1 / 2 ^ 100 := by
  have hc : ((1024 * (2 ^ 30 * (M + 2) + 2) + 2 ^ 3 * (M + 2) : ℕ) : ℝ) ≤ 2 ^ 113 := by
    have : 1024 * (2 ^ 30 * (M + 2) + 2) + 2 ^ 3 * (M + 2) ≤ 2 ^ 113 := by omega
    exact_mod_cast this
  rw [staged_collide]
  simp only [Mix.mixed, Nat.cast_ofNat, show max (2 * 2 - 1 : ℝ) 0 = 3 by norm_num]
  exact price_small (Q := n) (D := d) (H := h) (N := ((1024 * (2 ^ 30 * (M + 2) + 2) + 2 ^ 3 * (M + 2) : ℕ) : ℝ))
    (Nat.cast_nonneg _) (by exact_mod_cast hn) (Nat.cast_nonneg _) (by exact_mod_cast hd) (Nat.cast_nonneg _)
    (by exact_mod_cast hh) (Nat.cast_nonneg _) hc

theorem core_mixed (C : Caps) (q d h n0 n1 K : ℕ) (D : Reduction.Inner) :
    coreBound C Chain.law21 (((((Mix.mixed q d h).under (2 * ·) n0).under id 0).under (max · 1) 0).under id n1) K D =
      coreBound C Chain.law21 (Gains.quantum (2 * q) d (2 * h)) (K + n1 + n0) D := by
  have e1 : (Mix.mixed q d h).freshE 2 (K + n1 + n0) = (Gains.quantum (2 * q) d (2 * h)).freshE 1 (K + n1 + n0) := by
    funext m μ; simp only [Mix.mixed, Gains.quantum]; push_cast; ring_nf
  have e2 : (Mix.mixed q d h).freshX 2 (K + n1 + n0) = (Gains.quantum (2 * q) d (2 * h)).freshX 1 (K + n1 + n0) := by
    funext m μ; simp only [Mix.mixed, Gains.quantum]; push_cast; ring_nf
  unfold coreBound
  rw [(staged_fresh _ n0 n1 K).1, (staged_fresh _ n0 n1 K).2, e1, e2]

open MoulinMajority.Reduction in
theorem bound_mixed {k : Kit G} (A : ByteAdversary G Win) {n d h M : ℕ} {Y : ℝ} (hn : n ≤ 2 ^ 180) (hh : h ≤ 2 ^ 180)
    (hnb : G.maxRuns ≤ 2 ^ 64) (hR : G.maxKeys ≤ 2 ^ 23) (hB : G.maxBatches ≤ 2 ^ 64) (hN : G.maxAttempts ≤ 2 ^ 60) (hM : M ≤ 2 ^ 70)
    (hY : ∀ κ < G.maxKeys, let D := (keyFree G.caps).run ((oneKey G.caps κ).run ((simulator G).run (reduced (k := k) A)))
      Chain.mlwe ((toMLWE G.caps).run D) + selfTarget ((toSelfTarget G.caps).run D) ≤ Y) :
    checkError G + samplerFactor G * bound G.caps Chain.law21 4096
      (((((Mix.mixed n d h).under (2 * ·) (2 ^ 3 * (M + 2))).under id 0).under (max · 1) 0).under id (1024 * (2 ^ 30 * (M + 2) + 2))) (32 * (2 ^ 30 * (M + 2) + 2))
      ((simulator G).run (reduced (k := k) A)) ≤ 1 / 2 ^ 89 + 1.001 * G.maxKeys *
        (1 / 2 ^ 1000 + 1.02 * (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ)) := by
  set T : ℝ := 1 / 2 ^ 1000 + 1.02 * (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ) with hT
  have sum : bound G.caps Chain.law21 4096
      (((((Mix.mixed n d h).under (2 * ·) (2 ^ 3 * (M + 2))).under id 0).under (max · 1) 0).under id (1024 * (2 ^ 30 * (M + 2) + 2))) (32 * (2 ^ 30 * (M + 2) + 2))
      ((simulator G).run (reduced (k := k) A)) ≤ G.maxKeys * T := by
    refine (sum_le_card_nsmul _ _ _ fun κ hκ => ?_).trans (by rw [card_range, nsmul_eq_mul]; rfl)
    rw [core_mixed]
    have c := core_figure (C := G.caps) (show 8 * G.maxBatches ≤ 2 ^ 67 by omega) (show G.maxAttempts ≤ 2 ^ 64 by omega)
      (n := 2 * n) (d := d) (h := 2 * h)
      (k := 34 * (G.maxAttempts + 32 * (2 ^ 30 * (M + 2) + 2)) + 74 + 1024 * (2 ^ 30 * (M + 2) + 2) + 2 ^ 3 * (M + 2)) (by
        have e1 : 2 * n ≤ 2 ^ 181 := by omega
        have e2 : 2 * h ≤ 2 ^ 181 := by omega
        have e3 : 34 * (G.maxAttempts + 32 * (2 ^ 30 * (M + 2) + 2)) + 74 + 1024 * (2 ^ 30 * (M + 2) + 2) + 2 ^ 3 * (M + 2) ≤ 2 ^ 120 := by omega
        calc 2 * n + (34 * (G.maxAttempts + 32 * (2 ^ 30 * (M + 2) + 2)) + 74 + 1024 * (2 ^ 30 * (M + 2) + 2) + 2 ^ 3 * (M + 2) + 2 * h)
            ≤ 2 ^ 181 + (2 ^ 120 + 2 ^ 181) := Nat.add_le_add e1 (Nat.add_le_add e3 e2)
          _ ≤ 2 ^ 300 := by norm_num) _
      (hY κ (mem_range.1 hκ))
    refine add_le_add eTable_le (mul_le_mul (moves_le (Nat.zero_le _)) ?_ (rpow_nonneg (core_nonneg ..) _)
      (by norm_num))
    rw [show (1 - 1 / 4096 : ℝ) = 4095 / 4096 by norm_num]
    exact rpow_le_rpow (core_nonneg ..) c (by norm_num)
  have S0 : 0 ≤ (G.maxKeys : ℝ) * T := by
    rcases Nat.eq_zero_or_pos G.maxKeys with h0 | hp
    · rw [h0, Nat.cast_zero, zero_mul]
    · have Y0 : 0 ≤ Y := (add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg).trans (hY 0 hp)
      have a : 0 ≤ (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) := rpow_nonneg (by positivity) _
      have b : 0 ≤ (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ) :=
        rpow_nonneg (by positivity) _
      exact mul_nonneg (Nat.cast_nonneg _) (by rw [hT]; positivity)
  have r0 : 0 ≤ samplerFactor G := (exp_pos _).le
  refine add_le_add (floor_le hnb) ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left sum r0).trans (mul_le_mul_of_nonneg_right (ratio_le hR (by omega)) S0)

theorem core_counted (C : Caps) (q n0 n1 K : ℕ) (D : Reduction.Inner) :
    coreBound C Chain.law21 (((((Gains.counted q).under (2 * ·) n0).under id 0).under (max · 1) 0).under id n1) K D ≤
      coreBound C Chain.law21 (Gains.quantum (2 * q) 0 0) (K + n1 + n0) D := by
  have e : (Gains.counted q).freshE 2 (K + n1 + n0) = (Gains.quantum (2 * q) 0 0).freshE 1 (K + n1 + n0) := by
    funext m μ; simp only [Gains.counted, Gains.quantum]; push_cast; ring_nf
  have x0 : (Gains.counted q).freshX 2 (K + n1 + n0) C.opens Chain.eCell = 0 := rfl
  have x1 : 0 ≤ (Gains.quantum (2 * q) 0 0).freshX 1 (K + n1 + n0) C.opens Chain.eCell := Real.sqrt_nonneg _
  unfold coreBound
  rw [(staged_fresh _ n0 n1 K).1, (staged_fresh _ n0 n1 K).2, e, x0]
  have := Chain.dithered_nonneg
  dsimp only
  gcongr
  exact Real.rpow_nonneg (by unfold Chain.law21; positivity) _

open MoulinMajority.Reduction in
theorem bound_counted {k : Kit G} (A : ByteAdversary G Win) {n M : ℕ} {Y : ℝ} (hn : n ≤ 2 ^ 180)
    (hnb : G.maxRuns ≤ 2 ^ 64) (hR : G.maxKeys ≤ 2 ^ 23) (hB : G.maxBatches ≤ 2 ^ 64) (hN : G.maxAttempts ≤ 2 ^ 60) (hM : M ≤ 2 ^ 70)
    (hY : ∀ κ < G.maxKeys, let D := (keyFree G.caps).run ((oneKey G.caps κ).run ((simulator G).run (reduced (k := k) A)))
      Chain.mlwe ((toMLWE G.caps).run D) + selfTarget ((toSelfTarget G.caps).run D) ≤ Y) :
    checkError G + samplerFactor G * bound G.caps Chain.law21 4096
      (((((Gains.counted n).under (2 * ·) (2 ^ 3 * (M + 2))).under id 0).under (max · 1) 0).under id (1024 * (2 ^ 30 * (M + 2) + 2))) (32 * (2 ^ 30 * (M + 2) + 2))
      ((simulator G).run (reduced (k := k) A)) ≤ 1 / 2 ^ 89 + 1.001 * G.maxKeys *
        (1 / 2 ^ 1000 + 1.02 * (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ)) := by
  set T : ℝ := 1 / 2 ^ 1000 + 1.02 * (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ) with hT
  have sum : bound G.caps Chain.law21 4096
      (((((Gains.counted n).under (2 * ·) (2 ^ 3 * (M + 2))).under id 0).under (max · 1) 0).under id (1024 * (2 ^ 30 * (M + 2) + 2))) (32 * (2 ^ 30 * (M + 2) + 2))
      ((simulator G).run (reduced (k := k) A)) ≤ G.maxKeys * T := by
    refine (sum_le_card_nsmul _ _ _ fun κ hκ => ?_).trans (by rw [card_range, nsmul_eq_mul]; rfl)
    have c := core_figure (C := G.caps) (show 8 * G.maxBatches ≤ 2 ^ 67 by omega) (show G.maxAttempts ≤ 2 ^ 64 by omega)
      (n := 2 * n) (d := 0) (h := 0)
      (k := 34 * (G.maxAttempts + 32 * (2 ^ 30 * (M + 2) + 2)) + 74 + 1024 * (2 ^ 30 * (M + 2) + 2) + 2 ^ 3 * (M + 2)) (by
        have e1 : 2 * n ≤ 2 ^ 181 := by omega
        have e2 : 2 * 0 ≤ 2 ^ 41 := by omega
        have e3 : 34 * (G.maxAttempts + 32 * (2 ^ 30 * (M + 2) + 2)) + 74 + 1024 * (2 ^ 30 * (M + 2) + 2) + 2 ^ 3 * (M + 2) ≤ 2 ^ 120 := by omega
        calc 2 * n + (34 * (G.maxAttempts + 32 * (2 ^ 30 * (M + 2) + 2)) + 74 + 1024 * (2 ^ 30 * (M + 2) + 2) + 2 ^ 3 * (M + 2) + 2 * 0)
            ≤ 2 ^ 181 + (2 ^ 120 + 2 ^ 41) := Nat.add_le_add e1 (Nat.add_le_add e3 e2)
          _ ≤ 2 ^ 300 := by norm_num) _
      (hY κ (mem_range.1 hκ))
    refine add_le_add eTable_le (mul_le_mul (moves_le (Nat.zero_le _)) ?_ (rpow_nonneg (core_nonneg ..) _)
      (by norm_num))
    rw [show (1 - 1 / 4096 : ℝ) = 4095 / 4096 by norm_num]
    exact (rpow_le_rpow (core_nonneg ..) (core_counted _ _ _ _ _ _) (by norm_num)).trans
      (rpow_le_rpow (core_nonneg ..) c (by norm_num))
  have S0 : 0 ≤ (G.maxKeys : ℝ) * T := by
    rcases Nat.eq_zero_or_pos G.maxKeys with h0 | hp
    · rw [h0, Nat.cast_zero, zero_mul]
    · have Y0 : 0 ≤ Y := (add_nonneg (abs_nonneg _) ENNReal.toReal_nonneg).trans (hY 0 hp)
      have a : 0 ≤ (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) := rpow_nonneg (by positivity) _
      have b : 0 ≤ (1.04 * (Y + 1 / 2 ^ 4900) ^ (511 / 512 : ℝ) + 1 / 2 ^ 134) ^ (4095 / 4096 : ℝ) :=
        rpow_nonneg (by positivity) _
      exact mul_nonneg (Nat.cast_nonneg _) (by rw [hT]; positivity)
  have r0 : 0 ≤ samplerFactor G := (exp_pos _).le
  refine add_le_add (floor_le hnb) ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left sum r0).trans (mul_le_mul_of_nonneg_right (ratio_le hR (by omega)) S0)

theorem pair_small {X : ℝ} (x0 : 0 ≤ X) (hx : X ≤ 2 ^ 182) : X * (X - 1) / 2 * (1 / 2 ^ 512) ≤ 1 / 2 ^ 140 := by
  have : X * (X - 1) ≤ (2 ^ 182) ^ 2 := by nlinarith
  calc X * (X - 1) / 2 * (1 / 2 ^ 512) ≤ (2 ^ 182) ^ 2 / 2 * (1 / 2 ^ 512) := by gcongr
    _ ≤ 1 / 2 ^ 140 := by norm_num

theorem uc_counted {M : ℕ} (hM : M ≤ 2 ^ 70) :
    ((((Gains.counted (2 ^ 180)).under (2 * ·) (2 ^ 3 * (M + 2))).under id 0).under (max · 1) 0).collide 1
      (1024 * (2 ^ 30 * (M + 2) + 2)) (1 / 2 ^ 512) ≤ 1 / 2 ^ 140 := by
  have hc : ((1024 * (2 ^ 30 * (M + 2) + 2) + 2 ^ 3 * (M + 2) : ℕ) : ℝ) ≤ 2 ^ 113 := by
    have : 1024 * (2 ^ 30 * (M + 2) + 2) + 2 ^ 3 * (M + 2) ≤ 2 ^ 113 := by omega
    exact_mod_cast this
  rw [staged_collide]
  simp only [Gains.counted, Nat.cast_ofNat, Nat.cast_pow]
  exact pair_small (add_nonneg (by positivity) (Nat.cast_nonneg _))
    (by linarith [show (2 : ℝ) * 2 ^ 180 + 2 ^ 113 ≤ 2 ^ 182 by norm_num])

theorem chance_nonneg (Γ : Game (Party G → Bytes) (ByteMove.Reply (G := G)) α) (A : ByteAdversary G α) : 0 ≤ Γ.chance A :=
  ENNReal.toReal_nonneg

end MoulinMajority.Byte
