import ExactTest.EndToEnd
import ExactTest.SharedPools
import ExactTest.Rounding

/-! Instances of every premise, and sanity values of the definitions. -/
open Finset
open scoped Classical
namespace ExactLinearTest

instance : Fact (Nat.Prime 101) := ⟨by norm_num⟩
instance : Fact (1 < 2 ^ 27) := ⟨by norm_num⟩

theorem par_101_32 : Par 101 32 16 := ⟨rfl, 4, rfl, rfl⟩

/-- The events conditioned on are not empty, for all parameters. -/
theorem inner_pos {p q : ℕ} [NeZero p] [NeZero q] (h5 : 5 * p < q) :
    0 < #{w : ZMod q | Inner p q w} := by
  rw [card_inner h5]; exact Nat.mul_pos (NeZero.pos p) (rng_pos (NeZero.pos p) h5)

theorem zero_mem_rngs {p q : ℕ} (hp : 0 < p) (h5 : 5 * p < q) (k : ℕ) : 0 ∈ rngs p q k := by
  obtain ⟨l, hl⟩ := card_pos.mp (rng_pos hp h5)
  refine Fintype.mem_piFinset.mpr fun i => mem_rng.mpr ?_
  simpa using (abs_nonneg _).trans (mem_rng.mp hl)

theorem view_pos {p q k m : ℕ} [Fact p.Prime] [NeZero q] (P : Par p k m) (h5 : 5 * p < q)
    (β : Pair ℤ k) (b1 : β.1 ∈ rngs p q k) (b2 : β.2 ∈ rngs p q k) (h : Pair (ZMod p) m) :
    0 < #{ω : Om q k | View β h ω} := by
  rw [card_view_all h5 β b1 b2 h]
  exact Nat.mul_pos (by exact_mod_cast regs_pos P) (pow_pos (rng_pos (Fact.out : p.Prime).pos h5) k)

theorem ok_exists {p q k m : ℕ} [Fact p.Prime] [NeZero q] (P : Par p k m) (h5 : 5 * p < q) :
    ∃ ω : Om q k, Ok p m ω := by
  have z := zero_mem_rngs (Fact.out : p.Prime).pos h5 k
  obtain ⟨ω, hω⟩ := card_pos.mp (view_pos P h5 0 z z (0 : Pair (ZMod p) m))
  exact ⟨ω, (mem_filter.mp hω).2.1⟩

/-- For every h some h' in H differs from it. -/
theorem other_exists {p k m : ℕ} [Fact p.Prime] (P : Par p k m) (h : Pair (ZMod p) m) :
    ∃ h' : Pair ℤ m, InH p h' ∧ red (ZMod p) h' ≠ h := by
  have : Nonempty (Fin m) := ⟨⟨0, P.m_pos⟩⟩
  obtain ⟨η, hη⟩ := exists_ne h
  obtain ⟨h', a, b⟩ := red_surj (by have := P.h8; omega) η
  exact ⟨h', a, b ▸ hη⟩

/-- The volume term at the page's instance: p = 101, q = 2^27, k = 32, the least cube, R_1 = 1066556, and
R_M = 924166 in form (a) or 2639421 in form (b). Points are counted in the enclosing box. -/
theorem ring_instance :
    (∃ N : ℕ, (∀ c0 : Fin 32 → ℝ, (pts (CubeBall c0 (1854868 + 2 * theta 101 32) (1066556 + 924166))).ncard ≤ N) ∧
      N * mass 101 (2 ^ 27) 32 < 1 / 2 ^ 144) ∧
    (∃ N : ℕ, (∀ c0 : Fin 32 → ℝ, (pts (CubeBall c0 (1854868 + 2 * theta 101 32) (1066556 + 2639421))).ncard ≤ N) ∧
      N * mass 101 (2 ^ 27) 32 < 1 / 2 ^ 123) := by
  constructor
  · refine ⟨(2 * ⌈((1854868 : ℝ) + 2 * theta 101 32) / 2 + (1066556 + 924166)⌉ + 1).toNat ^ 32,
      fun c => pts_le c _ _, ?_⟩
    have : ((1854868 : ℝ) + 2 * theta 101 32) / 2 + (1066556 + 924166) = ((2918957 : ℤ) : ℝ) := by
      norm_num [theta]
    rw [this, Int.ceil_intCast]
    norm_num [mass]
  · refine ⟨(2 * ⌈((1854868 : ℝ) + 2 * theta 101 32) / 2 + (1066556 + 2639421)⌉ + 1).toNat ^ 32,
      fun c => pts_le c _ _, ?_⟩
    have : ((1854868 : ℝ) + 2 * theta 101 32) / 2 + (1066556 + 2639421) = ((4634212 : ℤ) : ℝ) := by
      norm_num [theta]
    rw [this, Int.ceil_intCast]
    norm_num [mass]

/-- The page's bounds fit that set: it is admitted, with ρ_0, ρ_1, ρ_e, ρ_s, ρ_b, B_r, B_u and B_v entering as the numbers written in the statement. -/
theorem admitted_instance :
    (62.2 + 219.5 * (√(32 : ℕ) * ((101 : ℕ) - 1) / 2) + 312.7 * √1634 + 71.6 * 11761 + 3702.9 * √1634 : ℝ) ≤ 1066556 ∧
    ∀ z : Fin 32 → ℝ, (∀ i, |z i| ≤ (2 ^ 27 : ℕ) / (2 * (101 : ℕ)) + 262188 + theta 101 32) →
      ∀ i, |z i - (0 : Fin 32 → ℝ) i| ≤ 1854868 / 2 := by
  refine ⟨?_, fun z h i => ?_⟩
  · have a : √((32 : ℕ) : ℝ) ≤ 5.65686 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    have b : √(1634 : ℝ) ≤ 40.42278 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
    push_cast at a ⊢; linarith
  · rw [Pi.zero_apply, sub_zero]; refine (h i).trans ?_; norm_num [theta]

/-- The group R_q^κ has q^(κν) elements, so pools_number applies to it. -/
theorem card_module {q ν κ : ℕ} [Fact (1 < q)] (hν : 0 < ν) [Fintype (Rk (ZMod q) ν)] :
    Fintype.card (Fin κ → Rk (ZMod q) ν) = q ^ (κ * ν) := by
  rw [Fintype.card_fun, card_Rk hν, Fintype.card_fin, ← pow_mul, mul_comm]

theorem vN_unit {k : ℕ} (s : ℕ) (hk : 0 < k) (x : Rk ℤ (k * (s + 1))) :
    vN s hk (fun _ : Unit => x) = √(sq2 (coef (Nat.mul_pos hk s.succ_pos) (rd ℝ _ x))) := by
  obtain ⟨v, rfl⟩ := (vec_bij (Nat.mul_pos hk s.succ_pos)).2 x
  simp only [vN, Fintype.sum_unique, rd_vec, coef_vec]

theorem opLe_one {k : ℕ} (s : ℕ) (hk : 0 < k) : OpLe s hk (fun _ : Unit => 1) 1 := by
  refine ⟨zero_le_one, fun y => ?_⟩
  have hn := Nat.mul_pos hk s.succ_pos
  simp only [brN, vN, nrm, dotProduct, sq2, one_mul, mul_one, Fintype.sum_unique]
  refine Real.sqrt_le_sqrt ?_
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => sq_nonneg _)
    (mem_univ (0 : Fin (s + 1))))
  rw [← coef_parts s hk hn]; rfl

open Matrix in
/-- The hypotheses of aimed_complete hold together, for all parameters, at rank 1 with the secret and every
short value equal to 1. The remaining hypotheses define w, w', y, U and Lv, or bound R_1 and the side from below. -/
theorem joint {p q k m : ℕ} [Fact p.Prime] [Fact (1 < q)] (P : Par p k m) (h5 : 5 * p < q) (s : ℕ) (hs : 0 < s) :
    ∃ (a0 a1 : Unit → Rk (ZMod q) (k * (s + 1))) (h' : Pair ℤ m) (ω : Om q k),
      ω = om s P.k_pos (a1 ⬝ᵥ (rd _ _ ∘ fun _ => 1) + rd _ _ 1, a0 ⬝ᵥ (rd _ _ ∘ fun _ => 1) + rd _ _ 1)
      ∧ Ok p m ω ∧ InH p h' ∧ red (ZMod p) h' = hOf m (gam p ω) (zed p ω)
      ∧ brN s P.k_pos 1 ≤ 1 ∧ OpLe' s P.k_pos m 1 1 ∧ OpLe s P.k_pos (fun _ : Unit => 1) 1
      ∧ vN s P.k_pos (fun _ : Unit => 1) ≤ 1 := by
  obtain ⟨ω, ok⟩ := ok_exists (q := q) P h5
  obtain ⟨h', a, b⟩ := red_surj (by have := P.h8; omega) (hOf m (gam p ω) (zed p ω))
  obtain ⟨⟨w', y⟩, e⟩ := om_surj (A := ZMod q) s hs P.k_pos ω
  have o := opLe_one s P.k_pos
  have v : vN s P.k_pos (fun _ : Unit => 1) = 1 := by rw [vN_unit, map_one, sq2_one, Real.sqrt_one]
  refine ⟨fun _ => y - 1, fun _ => w' - 1, h', ω, by simp [dotProduct, e], ok, a, b, ?_, ⟨zero_le_one, fun h => ?_⟩, o, v.le⟩
  · simpa [dotProduct, v] using o.2 fun _ => 1
  · have := o.2 fun _ => hR s k h
    rwa [vN_unit, rd_hR, sq2_hR s hs P.k_pos _ P.two_mul, dotProduct, Fintype.sum_unique] at this

-- Values of the definitions at p = 5, q = 64, k = 2.
example : up 5 64 3 = 38 ∧ top 5 64 40 = 3 ∧ low 5 64 40 = 2 ∧ top 5 64 63 = 0 ∧ low 5 64 63 = -1 := by
  decide +kernel
example : rng 5 64 = {-4, -3, -2, -1, 0, 1, 2, 3, 4} := by decide +kernel
example : Mv (A := ℤ) (![1, 2], ![3, 4]) (![5], ![7]) = ![5 - 28, 10 + 21] := by decide +kernel

end ExactLinearTest
