import LowerBounds.Copies.Proof.FilteredRecode
import LowerBounds.Leak.Proof.Standard
/-! # A test that respects the ring, and one that does not -/
noncomputable section
namespace LowerBounds.Copies.FilteredWitness
open Classical Finset Common LowerBounds.Leak Function
open scoped ENNReal NNReal
attribute [local irreducible] LowerBounds.Leak.Ball Common.Ball

/-- The test refuses a challenge whose places are all multiples of 4. -/
def mixed : Set Poly := {c | ∃ k : Fin 256, c k ≠ 0 ∧ k.val % 4 ≠ 0}

theorem mixed_respects : Respects mixed := fun a u ⟨n, ha⟩ hu c ⟨k, h1, h2⟩ => by
  obtain ⟨j, rfl⟩ := (spot_bij (a := a) hu).2 k
  refine ⟨j, by rcases turn_eq (a := a) (u := u) c j with e | e <;> simpa [e] using h1, fun h => h2 ?_⟩
  have : u * j % 4 = u * 0 % 4 := Nat.ModEq.mul_left u h
  simp only [spot]; omega

/-- A challenge on 49 multiples of 4. -/
def fours : Poly := fun k => if k.val % 4 = 0 ∧ k.val < 196 then 1 else 0

theorem fours_mem : fours ∈ Ball 49 ∧ fours ∉ mixed := by
  refine ⟨mem_ball.2 ⟨fun e => by unfold fours; split_ifs <;> simp, ?_⟩, fun ⟨k, h1, h2⟩ => h2 ?_⟩
  · have : #{k : Fin 256 | k.val % 4 = 0 ∧ k.val < 196} = 49 := by decide +kernel
    exact (congrArg card (by ext k; simp [fours])).trans this
  · simp only [fours, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h1
    omega

theorem signs (n : ℕ) : ∃ D : Finset (Fin n → ℤ), #D = 3 ^ n ∧ ∀ g : Fin n → ℤ, (∀ j, g j ∈ ({-1, 0, 1} : Finset ℤ)) → g ∈ D :=
  ⟨Fintype.piFinset fun _ => {-1, 0, 1}, by rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin]; rfl,
    fun g hg => Fintype.mem_piFinset.2 hg⟩

theorem few_refused : #{c ∈ Ball 49 | ¬ c ∈ mixed} ≤ 3 ^ 64 := by
  obtain ⟨D, hD, mem⟩ := signs 64
  have small : ∀ c ∈ Ball 49, ∀ k, c k ∈ ({-1, 0, 1} : Finset ℤ) := fun c hc k => by
    rcases (mem_ball.1 hc).1 k with x | x | x <;> simp [x]
  generalize Ball 49 = S at small
  rw [← hD]
  refine card_le_card_of_injOn (fun c (j : Fin 64) => c ⟨4 * j, by omega⟩) (fun c hc => mem _ fun j => ?_)
    fun c hc c' hc' e => funext fun k => ?_
  · exact small c (mem_filter.1 (mem_coe.1 hc)).1 _
  · by_cases hk : k.val % 4 = 0
    · have := congrFun e ⟨k / 4, by omega⟩
      simp only at this
      rwa [show (⟨4 * (k.val / 4), by omega⟩ : Fin 256) = k from Fin.ext (by simp only; omega)] at this
    · have z : ∀ c : Poly, c ∉ mixed → c k = 0 := fun c h => by_contra fun x => h ⟨k, x, hk⟩
      rw [z c (mem_filter.1 (mem_coe.1 hc)).2, z c' (mem_filter.1 (mem_coe.1 hc')).2]

theorem most_of {D : Finset Poly} (h : D.Nonempty) (h1 : 100 * #{c ∈ D | ¬ c ∈ mixed} ≤ #D) :
    0.99 ≤ ((PMF.uniformOfFinset D h).toOuterMeasure mixed).toReal := by
  have h2 := card_filter_add_card_filter_not (s := D) (· ∈ mixed)
  have h0 : (0 : ℝ) < #D := by exact_mod_cast card_pos.2 h
  rw [PMF.toOuterMeasure_uniformOfFinset_apply, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    le_div_iff₀ h0]
  have : 99 * #D ≤ 100 * #{c ∈ D | c ∈ mixed} := by omega
  have : (99 * #D : ℝ) ≤ 100 * #{c ∈ D | c ∈ mixed} := by exact_mod_cast this
  linarith

theorem most (h : (Ball 49).Nonempty) : 0.99 ≤ ((PMF.uniformOfFinset (Ball 49) h).toOuterMeasure mixed).toReal :=
  most_of h ((Nat.mul_le_mul_left _ few_refused).trans ((show 100 * 3 ^ 64 ≤ 2 ^ 225 by norm_num).trans
    (le_card_Ball.trans_eq (congrArg card ball_49.symm))))

/-- **Witness.** On uniform challenges of weight 49 this test respects the ring, refuses some challenge and accepts at least
99% of them. So it meets the premises on the test at 17 of 25, and gives filtered challenges with `κ = 100/99`. -/
theorem mixed_meets (h : (Ball 49).Nonempty) : Even (PMF.uniformOfFinset (Ball 49) h) 49 ∧ Respects mixed ∧
    (∃ c ∈ Ball 49, c ∉ mixed) ∧ 0.99 ≤ ((PMF.uniformOfFinset (Ball 49) h).toOuterMeasure mixed).toReal ∧
    ∃ h', Filtered (PMF.uniformOfFinset (Ball 49) h) ((PMF.uniformOfFinset (Ball 49) h).filter mixed h') 49 (100 / 99) := by
  have h3 := most h
  have h4 : turn 1 1 fours ∈ mixed := ⟨3, by decide +kernel, by decide +kernel⟩
  exact ⟨even_uniform h, mixed_respects, ⟨fours, fours_mem⟩, h3,
    ⟨_, h4, (PMF.mem_support_uniformOfFinset_iff h _).2 (turn_mem_ball odd_one fours_mem.1)⟩,
    filtered_of_respects _ (even_uniform h) mixed_respects (by linarith)⟩

/-- The challenge 1, which is all that the test `c₀ = 1` leaves of the challenges of weight 1. -/
def one : Poly := fun k => if k = 0 then 1 else 0

/-- **Control.** If the test keeps one sign, the rounded mean misses the key 0 under the nonce 1, for any number of responses. -/
theorem one_sign_fails (Q : ℕ) (hQ : 0 < Q) (ε : ℝ≥0∞) (hε : ε < 1) :
    ¬ Ceiling (PMF.pure one) 1 0 1 (average (ℓ := 1) 1) Q ε := fun h => by
  let P : Signer Unit Unit Poly := ⟨fun _ => PMF.pure ((), ()), fun _ _ => ()⟩
  have h1 := h Unit Unit P () (fun _ _ => 1) 0 (by simp [size]) fun _ _ => by simp [P]
  rw [(PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun L hL => ?_] at h1
  · exact absurd h1 (not_le.2 hε)
  refine ⟨fun e => ?_, fun _ _ => by simp [size]⟩
  have hn := length_of_mem_run P _ Q () L hL
  have z : scale one (0 : Vec 1 ℤ) = 0 := funext fun i => by simp [scale_eq, coef]
  have t : ∀ p ∈ Leak.shown (fun _ _ => 1) (0 : Vec 1 ℤ) L, scale (conj p.1) p.2 0 = 1 := fun p hp => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hp
    have : x.2 = one := by simpa using (mem_of_mem_run P _ Q () L hL x hx).1
    simp only [this, z, add_zero, scale_conj]
    rw [sum_eq_single 0 (fun e _ he => by simp [one, he]) (by simp)]
    simp [one, coef, ix]
  have := congrFun e 0
  rw [average, List.map_congr_left t, List.map_const', List.sum_replicate] at this
  have hQ' : (Q : ℝ) ≠ 0 := by exact_mod_cast hQ.ne'
  simp [Leak.shown, hn, hQ'] at this
end LowerBounds.Copies.FilteredWitness
