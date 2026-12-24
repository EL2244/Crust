import Ml87.Glaze.Centred.Game.Proof.Heavy.Plan
import Ml87.Glaze.Common.Tools.Product
-- A copy of `Glaze.Centred.Game.Proof.Heavy.Calculus` at the constants of ML-DSA-87.
/-! # Draws that lie under their weights -/
noncomputable section
namespace Glaze.Game.Heavy
open Common hiding Vec
open MeasureTheory ProbabilityTheory Real Classical JointTest Pingo.Scores
open Finset hiding image
open scoped ENNReal RealInnerProductSpace
variable {α β ι : Type}

theorem some_le_one (s : PMF (Option α)) : ∑' a, s (some a) ≤ 1 :=
  (ENNReal.tsum_comp_le_tsum_of_injective (Option.some_injective α) s).trans_eq s.tsum_coe
theorem tsum_option (f : Option α → ℝ≥0∞) : ∑' o, f o = f none + ∑' a, f (some a) := by
  rw [ENNReal.tsum_eq_add_tsum_ite none]
  congr 1
  refine (tsum_eq_tsum_of_ne_zero_bij (fun a : Function.support (fun a => f (some a)) => some a.1)
    (fun a b h => Subtype.ext (Option.some_injective _ h)) (fun o ho => ?_) fun a => if_neg (Option.some_ne_none _))
  cases o with
  | none => exact absurd (if_pos rfl) ho
  | some a => exact ⟨⟨a, fun z => ho ((if_neg (Option.some_ne_none _)).trans z)⟩, rfl⟩

/-- The first draw, and then the second if the first did not fail. -/
def andThen (s : PMF (Option α)) (k : α → PMF (Option β)) : PMF (Option β) := s.bind fun o => o.elim (pure none) k
theorem andThen_apply (s : PMF (Option α)) (k : α → PMF (Option β)) (b : β) : andThen s k (some b) = ∑' a, s (some a) * k a (some b) := by
  rw [andThen, PMF.bind_apply, tsum_option]
  have : (pure none : PMF (Option β)) (some b) = 0 := PMF.pure_apply_of_ne _ _ (Option.some_ne_none _)
  simp only [Option.elim, this, mul_zero, zero_add]
theorem run_bind (s : OptionT PMF α) (k : α → OptionT PMF β) : (s >>= k).run = andThen s.run fun a => (k a).run :=
  congrArg (PMF.bind _) (funext fun o => by cases o <;> rfl)
theorem map_eq (s : PMF (Option α)) (f : α → β) : s.map (Option.map f) = andThen s fun a => pure (some (f a)) :=
  congrArg (PMF.bind _) (funext fun o => by cases o <;> rfl)
theorem map_some_apply (p : PMF α) (a : α) : (some <$> p) (some a) = p a := by
  rw [← mean_ind_eq, mean_map', ← mean_ind_eq]
  simp only [Option.some.injEq]
theorem keep_apply (y : ℝ) (x x' : α) : keep y x (some x') = ind (x = x') * min (.ofReal (exp (-y))) 1 := by
  rw [← mean_ind_eq, keep, mean_bind', mean, tsum_bool, PMF.bernoulli_apply, PMF.bernoulli_apply]
  simp only [mean_pure', Bool.false_eq_true, if_false, if_true, cond_true, ind_neg (Option.some_ne_none x').symm, mul_zero, zero_add,
    Option.some.injEq, ENNReal.coe_min, ENNReal.coe_one]
  exact mul_comm ..
theorem every_apply [Fintype ι] (p : ι → PMF (Option α)) (x : ι → α) : every p (some x) = ∏ i, p i (some (x i)) := by
  rw [← indep_apply, ← mean_ind_eq, ← mean_ind_eq, every, mean_map]
  refine congrArg _ (funext fun y => ind_congr ⟨fun h => ?_, fun h => ?_⟩)
  · split_ifs at h with c
    obtain rfl := Option.some_injective _ h
    exact funext fun i => (Option.some_get _).symm
  · subst h
    exact dif_pos fun _ => rfl
theorem weighted_apply [Inhabited α] {w : α → ℝ≥0∞} (top : ∑' a, w a ≠ ⊤) (a : α) : (∑' a, w a) * weighted w a = w a := by
  by_cases z : ∑' a, w a = 0
  · rw [z, zero_mul, ENNReal.tsum_eq_zero.1 z]
  · rw [weighted, dif_pos ⟨z, top⟩, PMF.normalize_apply, mul_left_comm, ENNReal.mul_inv_cancel z top, mul_one]

namespace Under
variable {s : PMF (Option α)} {m η : ℝ≥0∞} {p : α → ℝ≥0∞}
theorem self (s : PMF (Option α)) : Under s 1 (fun a => s (some a)) 0 := ⟨fun _ => (one_mul _).le, by rw [one_mul, add_zero]⟩
theorem mono (h : Under s m p η) {η' : ℝ≥0∞} (l : η ≤ η') : Under s m p η' := ⟨h.1, h.2.trans (by gcongr)⟩
theorem congr (h : Under s m p η) {m' : ℝ≥0∞} {p' : α → ℝ≥0∞} (e : m = m') (e' : ∀ a, p a = p' a) : Under s m' p' η := by
  obtain rfl := funext e'
  exact e ▸ h
theorem scale (h : Under s m p η) (c : ℝ≥0∞) : Under s (m * c) (fun a => p a * c) η :=
  ⟨fun a => (mul_right_comm ..).trans_le (mul_le_mul_left (h.1 a) _), by
    rw [ENNReal.tsum_mul_right, mul_right_comm]; exact mul_le_mul_left h.2 _⟩
theorem whole [Inhabited α] {w : α → ℝ≥0∞} (top : ∑' a, w a ≠ ⊤) : Under (some <$> weighted w) (∑' a, w a) w 0 :=
  ⟨fun a => by rw [map_some_apply, weighted_apply top], by simp only [map_some_apply, PMF.tsum_coe, add_zero, mul_one, le_refl]⟩
theorem plain (p : PMF α) : Under (some <$> p) 1 p 0 := (self _).congr rfl (map_some_apply p)
/-- What the draw misses. -/
theorem rest (h : Under s m p η) (top : m ≠ ⊤) : ∑' a, (p a - m * s (some a)) ≤ m * η := by
  have t : m * ∑' a, s (some a) ≠ ⊤ := ENNReal.mul_ne_top top (ne_top_of_le_ne_top ENNReal.one_ne_top (some_le_one s))
  rw [← ENNReal.add_le_add_iff_left t, ← mul_add, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  simpa only [add_tsub_cancel_of_le (h.1 _)] using h.2
theorem test (h : Under s m p η) (top : m ≠ ⊤) {g : α → ℝ≥0∞} (one : ∀ a, g a ≤ 1) :
    ∑' a, p a * g a ≤ m * (∑' a, s (some a) * g a + η) := by
  rw [mul_add, ← ENNReal.tsum_mul_left]
  refine le_trans ?_ (add_le_add_right (h.rest top) _)
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun a => ?_
  conv_lhs => rw [← add_tsub_cancel_of_le (h.1 a), add_mul, mul_assoc]
  exact add_le_add_right (mul_le_of_le_one_right' (one a)) _
theorem next (h : Under s m p η) (top : m ≠ ⊤) {k : α → PMF (Option β)} {m' η' : ℝ≥0∞} {q : α → β → ℝ≥0∞}
    (h' : ∀ a, Under (k a) m' (q a) η') : Under (andThen s k) (m * m') (fun b => ∑' a, p a * q a b) (η + η' + η * η') := by
  refine ⟨fun b => ?_, ?_⟩
  · rw [andThen_apply, ← ENNReal.tsum_mul_left]
    exact ENNReal.tsum_le_tsum fun a => (mul_mul_mul_comm ..).trans_le (mul_le_mul' (h.1 a) ((h' a).1 b))
  · simp only [andThen_apply]
    rw [ENNReal.tsum_comm, ENNReal.tsum_comm (f := fun b a => s (some a) * k a (some b))]
    simp only [ENNReal.tsum_mul_left]
    calc _ ≤ ∑' a, p a * (m' * (∑' b, k a (some b) + η')) := ENNReal.tsum_le_tsum fun a => mul_le_mul_right (h' a).2 _
      _ = m' * (∑' a, p a * ∑' b, k a (some b) + (∑' a, p a) * η') := by
        simp only [mul_left_comm _ m', mul_add (p _), ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_right]
      _ ≤ m' * (m * (∑' a, s (some a) * ∑' b, k a (some b) + η) + m * (1 + η) * η') := by
        gcongr
        · exact h.test top fun a => some_le_one _
        · exact h.2.trans (by gcongr; exact some_le_one s)
      _ = _ := by ring
theorem last (h : Under s m p η) (top : m ≠ ⊤) (k : α → PMF (Option β)) :
    Under (andThen s k) m (fun b => ∑' a, p a * k a (some b)) η := by
  simpa only [mul_one, add_zero, mul_zero] using h.next top fun a => self (k a)
theorem prod_add {a e : ι → ℝ≥0∞} (one : ∀ i, a i ≤ 1) (S : Finset ι) : ∏ i ∈ S, (a i + e i) + 1 ≤ ∏ i ∈ S, a i + ∏ i ∈ S, (1 + e i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    have l : ∏ i ∈ S, (a i + e i) ≤ ∏ i ∈ S, (1 + e i) := prod_le_prod' fun i _ => add_le_add_left (one i) _
    have o : 1 ≤ ∏ i ∈ S, (1 + e i) := one_le_prod' fun i _ => le_self_add
    obtain ⟨b, hb⟩ := exists_add_of_le (one i)
    rw [prod_insert hi, prod_insert hi, prod_insert hi]
    generalize ∏ i ∈ S, (a i + e i) = P at *
    generalize ∏ i ∈ S, (1 + e i) = Q at *
    calc (a i + e i) * P + 1 = a i * (P + 1) + e i * P + b * 1 := by
          conv_lhs => rw [hb]
          ring
      _ ≤ a i * (∏ i ∈ S, a i + Q) + e i * Q + b * Q := by gcongr
      _ = a i * ∏ i ∈ S, a i + ((a i + b) + e i) * Q := by ring
      _ = _ := by rw [← hb]
theorem all [Fintype ι] {s : ι → PMF (Option α)} {m η : ι → ℝ≥0∞} {p : ι → α → ℝ≥0∞} (h : ∀ i, Under (s i) (m i) (p i) (η i))
    {δ : ℝ≥0∞} (hδ : ∏ i, (1 + η i) ≤ 1 + δ) : Under (every s) (∏ i, m i) (fun x => ∏ i, p i (x i)) δ := by
  refine ⟨fun x => ?_, ?_⟩
  · rw [every_apply, ← prod_mul_distrib]
    exact prod_le_prod' fun i _ => (h i).1 _
  · simp only [every_apply]
    rw [Subgaussian.tsum_pi (B := fun _ => α), Subgaussian.tsum_pi (B := fun _ => α) fun i a => s i (some a)]
    refine (prod_le_prod' fun i _ => (h i).2).trans (prod_mul_distrib.trans_le (mul_le_mul_right ?_ _))
    rw [← ENNReal.add_le_add_iff_right ENNReal.one_ne_top, add_assoc, add_comm δ]
    exact (prod_add (fun i => some_le_one _) _).trans (add_le_add_right hδ _)
theorem pick [Fintype ι] [Inhabited ι] {s : ι → PMF (Option α)} {w : ι → ℝ≥0∞} {c : ℝ≥0∞} {p : ι → α → ℝ≥0∞}
    (h : ∀ i, Under (s i) (w i * c) (p i) η) (top : ∑ i, w i ≠ ⊤) :
    Under ((weighted w).bind s) ((∑ i, w i) * c) (fun a => ∑ i, p i a) η := by
  have e (i) : (∑ i, w i) * weighted w i = w i := by simpa only [tsum_fintype] using weighted_apply (by rwa [tsum_fintype]) i
  have a (x : α) : (∑ i, w i) * c * (weighted w).bind s (some x) = ∑ i, w i * c * s i (some x) := by
    rw [PMF.bind_apply, tsum_fintype, mul_sum]
    exact sum_congr rfl fun i _ => by rw [← mul_assoc, mul_right_comm _ c, e]
  refine ⟨fun x => (a x).trans_le (sum_le_sum fun i _ => (h i).1 x), ?_⟩
  rw [mul_add, ← ENNReal.tsum_mul_left, Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
  simp only [a]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable, sum_mul, sum_mul, ← sum_add_distrib]
  exact sum_le_sum fun i _ => (h i).2.trans_eq (by rw [ENNReal.tsum_mul_left, mul_add])
end Under

/-! ## The loop -/
theorem le_loop (s : PMF (Option α)) (last : PMF α) (x : α) : ∀ L, s (some x) * ∑ i ∈ range L, s none ^ i ≤ loop s last L x
  | 0 => by simp
  | L + 1 => by
    have e : loop s last (L + 1) x = s none * loop s last L x + ∑' a, s (some a) * (pure a : PMF α) x :=
      (PMF.bind_apply ..).trans (tsum_option _)
    rw [e, sum_range_succ', mul_add, pow_zero, mul_one]
    refine add_le_add ?_ (le_trans ?_ (ENNReal.le_tsum x))
    · simp only [pow_succ', ← mul_sum]
      rw [mul_left_comm]
      exact mul_le_mul_right (le_loop s last x L) _
    · exact (mul_one _).ge.trans_eq (congrArg _ (PMF.pure_apply_self x).symm)
theorem geom {a b : ℝ≥0∞} (h : a + b = 1) : ∀ L, a * ∑ i ∈ range L, b ^ i + b ^ L = 1
  | 0 => by simp
  | L + 1 => by
    rw [sum_range_succ, mul_add, add_assoc, pow_succ', ← add_mul, h, one_mul]
    exact geom h L
/-- **The cap on the rounds.** No bound from below on the chance of a round is needed. -/
theorem covers_of {s : PMF (Option α)} {m δ W a b : ℝ≥0∞} {p : α → ℝ≥0∞} (rest : ∑' x, (p x - m * s (some x)) ≤ δ)
    (w : m * ∑' x, s (some x) ≤ W) (ab : a + b = 1) (small : m * a ≤ W) (last : PMF α) (L : ℕ) :
    ∃ spill : α → ℝ≥0∞, (∀ x, p x ≤ W * loop s last L x + spill x) ∧ ∑' x, spill x ≤ W * b ^ L + δ := by
  have o : ∑' x, s (some x) + s none = 1 := by rw [add_comm, ← tsum_option, s.tsum_coe]
  have key : m ≤ W * ∑ i ∈ range L, s none ^ i + m * b ^ L := by
    rcases le_total b (s none) with c | c
    · calc m = m * a * ∑ i ∈ range L, b ^ i + m * b ^ L := by rw [mul_assoc, ← mul_add, geom ab, mul_one]
        _ ≤ _ := by gcongr
    · calc m = (m * ∑' x, s (some x)) * ∑ i ∈ range L, s none ^ i + m * s none ^ L := by rw [mul_assoc, ← mul_add, geom o, mul_one]
        _ ≤ _ := by gcongr
  refine ⟨fun x => m * s (some x) * b ^ L + (p x - m * s (some x)), fun x => (le_add_tsub (b := m * s (some x))).trans ?_, ?_⟩
  · rw [← add_assoc]
    refine add_le_add_left ((mul_le_mul_left key _).trans ?_) _
    rw [add_mul, mul_assoc W, mul_comm _ (s (some x)), mul_right_comm m]
    exact add_le_add_left (mul_le_mul_right (le_loop s last x L) _) _
  · rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    exact add_le_add (mul_le_mul_left w _) rest
theorem Under.accepted {s : PMF (Option α)} {m η : ℝ≥0∞} {p : α → ℝ≥0∞} (h : Under s m p η) : m * ∑' x, s (some x) ≤ ∑' x, p x := by
  rw [← ENNReal.tsum_mul_left]; exact ENNReal.tsum_le_tsum h.1
theorem Under.covers {s : PMF (Option α)} {m η W a b : ℝ≥0∞} {p : α → ℝ≥0∞} (h : Under s m p η) (top : m ≠ ⊤) (sum : ∑' x, p x ≤ W)
    (ab : a + b = 1) (small : m * a ≤ W) (last : PMF α) (L : ℕ) :
    ∃ spill : α → ℝ≥0∞, (∀ x, p x ≤ W * loop s last L x + spill x) ∧ ∑' x, spill x ≤ W * b ^ L + m * η :=
  covers_of (h.rest top) (h.accepted.trans sum) ab small last L
/-- What a draw with errors misses. -/
theorem Under.rest_of {s s' : PMF (Option α)} {m η k ε : ℝ≥0∞} {p : α → ℝ≥0∞} (h : Under s m p η) (top : m ≠ ⊤)
    (near : ∑' x, (s (some x) - k * s' (some x)) ≤ ε) : ∑' x, (p x - m * k * s' (some x)) ≤ m * η + m * ε := by
  refine le_trans ?_ (add_le_add (h.rest top) (mul_le_mul_right near m))
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rw [ENNReal.mul_sub fun _ _ => top, mul_assoc]
  exact tsub_le_tsub_add_tsub

end Glaze.Game.Heavy
