import Ml87.Glaze.Moulin.Proof.Engine.All
import Ml87.Glaze.MoulinUnaided.Proof.Shared.All
import Ml87.Glaze.MoulinUnaided.Statement.Engine
-- A copy of `MoulinUnaided.Proof.Engine`, cut to what is used here, with no constant changed.
/-! # The explicit functionality meets the rules on which the engine's proof rests -/
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine
open Classical Finset _root_.Common
variable {G : Setup} {α β : Type} (K : Rest G α) (lay : Moulin.Engine.Task G → Layout G)

abbrev Rest.St := K.σ × Tossed G
def Rest.law (p : Prog K.Z K.V (β × K.St)) (T : Tab K.V) : PMF (β × K.St × Tab K.V) :=
  (lazyT K.ν p T).map fun r => (r.1.1, r.1.2, r.2)
theorem Rest.law_step (p : Prog K.Z K.V (β × K.St)) (T) : distM 0 ((K.after lay).step p T) = K.law p T :=
  Bridge.lawM_ofLaw _ _
theorem Rest.law_call (x : K.Call) (z : K.St) (T : Tab K.V) :
    distM 0 ((Coin.Prog.ask x .ret).serve (K.after lay).upper.answer (z, T)) = K.law (K.functionality lay x z) T :=
  (congrArg _ (bind_pure ((K.after lay).upper.answer x (z, T)))).trans (K.law_step lay _ _)
theorem Rest.law_pure (b : β × K.St) (T) : K.law (pure b) T = .pure (b.1, b.2, T) := PMF.pure_map _ _
theorem Rest.law_coins {p p' : Prog K.Z K.V (β × K.St)} {c : Tossed G}
    (h : p' = (fun o => (o.1, o.2.1, c)) <$> p) (T) :
    K.law p' T = (K.law p T).map fun r => (r.1, (r.2.1.1, c), r.2.2) := by
  rw [h, Rest.law, Rest.law, lazyT_map, PMF.map_comp, PMF.map_comp]; rfl
theorem Rest.handOver_coins (v e) (w : K.St) (c) :
    K.handOver v e (w.1, c) = (fun o => (o.1, o.2.1, c)) <$> K.handOver v e w := by
  unfold Rest.handOver
  split_ifs
  · rw [Functor.map_map]
  · rfl
theorem honestPart_congr {e e' : Outputs G} (h1 : e.t = e'.t) (h2 : e.told = e'.told)
    (h3 : ∀ j ∈ e.t.old \ G.C, e.shares j = e'.shares j ∧ e.wide j = e'.wide j) (h4 : e.t.to.isSome → e.given = e'.given) :
    honestPart e = honestPart e' := by
  obtain ⟨t, a, b, c, d⟩ := e; obtain ⟨t', a', b', c', d'⟩ := e'
  cases h1; cases h2
  simp only [honestPart, Outputs.mk.injEq, true_and]
  refine ⟨funext fun j => ?_, ?_, funext fun j => ?_⟩ <;> split_ifs with h
  exacts [(h3 j h).1, rfl, h4 h, rfl, (h3 j h).2, rfl]

section
variable (z : K.St) (T : Tab K.V) (v : K.W)
theorem Rest.law_init : ∀ r ∈ (K.law ((fun r => (r.1, r.2, [])) <$> K.init) T).support, r.2.1.2 = [] := fun r hr => by
  rw [Rest.law, lazyT_map, PMF.map_comp] at hr
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  rfl
theorem Rest.law_no (e : Outputs G) (h : ¬ K.takes e.t z.1) : K.law (K.handOver v e z) T = .pure (none, z, T) := by
  rw [Rest.handOver, if_neg h]; exact K.law_pure _ _
theorem Rest.law_some (e : Outputs G) (h : K.takes e.t z.1) : ∀ r ∈ (K.law (K.handOver v e z) T).support, r.1.isSome :=
  fun r hr => by
  rw [Rest.handOver, if_pos h, Rest.law, lazyT_map, PMF.map_comp] at hr
  obtain ⟨y, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  rfl
theorem Rest.law_coin (ρ x) : K.law (K.functionality lay (.inr (none, .toss ρ x)) z) T = if z.2.length < G.R then
    (unif Coin).map fun g => (some g, (z.1, (ρ, x, g) :: z.2), T) else .pure (none, z, T) := by
  simp only [Rest.functionality]
  split_ifs with h
  · rw [Rest.law, lazyT_map, PMF.map_comp]
    show (PMF.bind _ fun g => lazyT K.ν (.ret g) T).map _ = _
    rw [PMF.map_bind]
    exact congrArg _ (funext fun g => PMF.pure_map _ _)
  · exact K.law_pure _ _
theorem Rest.law_refused (a u out) (h : ¬ K.takes a.t z.1) :
    K.law (K.functionality lay (.inr (some v, .final a u out)) z) T = .pure (none, z, T) := by
  simp only [Rest.functionality]
  rw [if_neg fun h' => h h'.1]; exact K.law_pure _ _
theorem Rest.law_gate (a u out) (h : Consistent lay z.2 a u out) :
    K.law (K.functionality lay (.inr (some v, .final a u out)) z) T =
      (given prior (a.Agrees u)).bind fun u' => K.law (K.handOver v (a.entry u' out) z) T := by
  by_cases ht : K.takes a.t z.1
  · simp only [Rest.functionality]
    rw [if_pos ⟨ht, h⟩, Rest.law]
    show (PMF.bind _ fun u' => lazyT K.ν (K.handOver v (a.entry u' out) z) T).map _ = _
    rw [PMF.map_bind]; rfl
  · exact (K.law_refused lay z T v a u out ht).trans
      ((congrArg _ (funext fun u' => K.law_no z T v (a.entry u' out) ht)).trans (PMF.bind_const _ _)).symm
theorem Rest.outer_coins (x : K.Q) (c) : K.functionality lay (.inl x) (z.1, c) =
    (fun o => (o.1, o.2.1, c)) <$> K.functionality lay (.inl x) z := by
  simp only [Rest.functionality, Functor.map_map]
theorem Rest.handOver_congr {e e' : Outputs G} (h1 : e.t = e'.t) (h : honestPart e = honestPart e') :
    K.handOver v e z = K.handOver v e' z := by
  rw [Rest.handOver, Rest.handOver, h, h1]
end

theorem Rest.lawful : (K.after lay).IdealRules lay := by
  have st {β : Type} := K.law_step (β := β) lay
  refine ⟨(·.2), fun w c => (w.1, c), fun t w => K.takes t w.1, ⟨fun w c => ⟨rfl, fun _ => rfl, rfl, fun _ => .rfl⟩,
    fun r hr => K.law_init _ r (st _ _ ▸ hr), ?_,
    fun v e w c => (st _ _).trans ((K.law_coins (K.handOver_coins v e w.1 c) _).trans (congrArg _ (st _ _)).symm),
    fun v e w => ⟨fun h => (st _ _).trans (K.law_no w.1 w.2 v e h), fun h r hr => K.law_some w.1 w.2 v e h r (st _ _ ▸ hr)⟩,
    fun ρ v w => (K.law_call lay (.inr (none, .toss ρ v)) w.1 w.2).trans (K.law_coin lay w.1 w.2 ρ v),
    fun v a u out w h1 h2 h3 h4 h5 h6 => (K.law_call lay (.inr (some v, .final a u out)) w.1 w.2).trans
      ((K.law_gate lay w.1 w.2 v a u out ⟨h1, h2, h3, h4, h5, h6⟩).trans
        (congrArg _ (funext fun u' => (st (K.handOver v (a.entry u' out) w.1) w.2).symm))),
    fun v a u out w h => (K.law_call lay (.inr (some v, .final a u out)) w.1 w.2).trans (K.law_refused lay w.1 w.2 v a u out h),
    fun v w e e' h1 h2 h3 h4 => congrArg ((K.after lay).step · w.2)
      (K.handOver_congr w.1 v h1 (honestPart_congr h1 h2 h3 h4))⟩, fun _ _ _ => rfl⟩
  rintro (x | x) w c h
  · exact (st _ _).trans ((K.law_coins (K.outer_coins lay w.1 x c) _).trans (congrArg _ (st _ _)).symm)
  · exact absurd h (by simp)

/-- At `2^64` runs the soundness term is at most `2^-66`, the factor at most 1.0003, and the tails inside the hiding terms
at most `2^-71`. -/
def Numbers : Prop := ∀ n ≤ 2 ^ 64, soundnessError n ≤ 1 / 2 ^ 66 ∧ factor n ≤ 1.0003 ∧ (n : ℝ) * 2 ^ (-135 : ℝ) ≤ 1 / 2 ^ 71
theorem numbers : Numbers := fun n hn => by
  have h : (n : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hn
  have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have p (e : ℝ) (k : ℕ) (he : e ≤ -k) : (2 : ℝ) ^ e ≤ 1 / 2 ^ k := by
    rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg (by norm_num)]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he
  have half : (2 : ℝ) ^ (-0.7 : ℝ) ≤ 0.62 := by
    have : (2 : ℝ) ^ (-0.7 : ℝ) = ((1 / 128 : ℝ)) ^ ((10 : ℕ)⁻¹ : ℝ) := by
      rw [show (1 / 128 : ℝ) = 2 ^ (-7 : ℝ) by rw [Real.rpow_neg (by norm_num)]; norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [this, Real.rpow_inv_le_iff_of_pos (by norm_num) (by norm_num) (by norm_num), Real.rpow_natCast]; norm_num
  have three : (2 : ℝ) ^ (-0.77 : ℝ) ≤ 0.6 := by
    have : (2 : ℝ) ^ (-0.77 : ℝ) ≤ 2 ^ (-0.75 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    refine this.trans ?_
    have : (2 : ℝ) ^ (-0.75 : ℝ) = ((1 / 8 : ℝ)) ^ ((4 : ℕ)⁻¹ : ℝ) := by
      rw [show (1 / 8 : ℝ) = 2 ^ (-3 : ℝ) by rw [Real.rpow_neg (by norm_num)]; norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    rw [this, Real.rpow_inv_le_iff_of_pos (by norm_num) (by norm_num) (by norm_num), Real.rpow_natCast]; norm_num
  refine ⟨?_, ?_, (mul_le_mul h (p _ 135 (by norm_num)) (by positivity) (by positivity)).trans (by norm_num)⟩
  · have e : (2 : ℝ) ^ (-130.7 : ℝ) ≤ 1 / 2 ^ 130 * 0.62 := by
      rw [show (-130.7 : ℝ) = -130 + -0.7 by norm_num, Real.rpow_add (by norm_num)]
      exact mul_le_mul (p _ 130 (by norm_num)) half (by positivity) (by positivity)
    have small : (1 : ℝ) / 2 ^ 93000 ≤ 1 / 2 ^ 70 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    unfold soundnessError
    refine (add_le_add small (mul_le_mul h e (by positivity) (by positivity))).trans (by norm_num)
  · have e : (2 : ℝ) ^ (-75.77 : ℝ) ≤ 1 / 2 ^ 75 * 0.6 := by
      rw [show (-75.77 : ℝ) = -75 + -0.77 by norm_num, Real.rpow_add (by norm_num)]
      exact mul_le_mul (p _ 75 (by norm_num)) three (by positivity) (by positivity)
    have x : (n : ℝ) * 2 ^ (-75.77 : ℝ) ≤ 0.000293 := (mul_le_mul h e (by positivity) (by positivity)).trans (by norm_num)
    unfold factor
    refine (Real.exp_le_exp.2 x).trans ((Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans (by norm_num))
end MoulinUnaided.Engine
