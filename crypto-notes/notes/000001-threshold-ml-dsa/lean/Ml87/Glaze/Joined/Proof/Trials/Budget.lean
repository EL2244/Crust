import Ml87.Glaze.Joined.Proof.Tools
import Ml87.Glaze.Common.Tools.Law
import Ml87.Glaze.Common.Tools.Calls
import Ml87.Glaze.Common.Tools.Mean
import Ml87.Glaze.Joined.Statement.Trials
-- A copy of `Glaze.Joined.Proof.Trials.Budget` at the constants of ML-DSA-87.
/-! # A budget of dropped trials along a run -/
noncomputable section
namespace Glaze.Game.Joined.Trials
open Common hiding Vec
open Classical
open scoped ENNReal
variable {K u : ℝ≥0∞} {α β σ Q : Type} {R : Q → Type}

/-- The real value `x` against the ideal value `x'`, with at most `m` tests to come, for each budget `D` of drops. -/
def Good (K u : ℝ≥0∞) (m : ℕ) (x x' : ℝ≥0∞) : Prop := x ≤ 1 ∧ ∀ D : ℕ, x ≤ K ^ D * x' + 2 ^ m * u ^ D
theorem Good.mono {m m' : ℕ} {x x' : ℝ≥0∞} (h : Good K u m x x') (l : m ≤ m') : Good K u m' x x' :=
  ⟨h.1, fun D => (h.2 D).trans (by gcongr; exact one_le_two)⟩
theorem Good.refl (hK : 1 ≤ K) {x : ℝ≥0∞} (h : x ≤ 1) (m : ℕ) : Good K u m x x :=
  ⟨h, fun D => le_add_right (le_mul_of_one_le_left' (one_le_pow₀ hK))⟩
theorem Good.same {m : ℕ} (p : PMF α) {f f' : α → ℝ≥0∞} (h : ∀ a ∈ p.support, Good K u m (f a) (f' a)) : Good K u m (mean p f) (mean p f') :=
  ⟨mean_le p fun a ha => (h a ha).1, fun D => (mean_mono p fun a ha => (h a ha).2 D).trans_eq (by rw [mean_add_const, mean_mul])⟩
/-- One test: each outcome costs a factor for each drop, and the count of drops has a small moment. -/
def Tested (K u : ℝ≥0∞) (p p' : PMF α) : Prop := ∃ n : α → ℕ, (∀ a, p a ≤ K ^ n a * p' a) ∧ mean p' (fun a => (K * u⁻¹) ^ n a) ≤ 2
theorem Tested.map {p p' : PMF α} (h : Tested K u p p') {g : α → β} (inj : Function.Injective g) : Tested K u (p.map g) (p'.map g) := by
  obtain ⟨n, a, b⟩ := h
  refine ⟨fun y => if h : ∃ x, g x = y then n h.choose else 0, fun y => ?_, ?_⟩
  · dsimp only
    split
    · next h =>
      have e (q : PMF α) : q.map g y = q h.choose := by
        rw [PMF.map_apply, tsum_eq_single h.choose fun x hx => if_neg fun e => hx (inj (e.symm.trans h.choose_spec.symm)), if_pos h.choose_spec.symm]
      rw [e, e]; exact a _
    · next h => rw [PMF.map_apply, ENNReal.tsum_eq_zero.2 fun x => if_neg fun e => h ⟨x, e.symm⟩]; exact zero_le
  · rw [mean_map]
    refine le_trans (mean_mono _ fun x _ => ?_) b
    have h : ∃ x', g x' = g x := ⟨x, rfl⟩
    dsimp only
    rw [dif_pos h, inj h.choose_spec]
theorem Good.test (hK : 1 ≤ K) (u0 : u ≠ 0) (u1 : u ≤ 1) {m : ℕ} {p p' : PMF α} (t : Tested K u p p') {f f' : α → ℝ≥0∞}
    (h : ∀ a ∈ p.support, Good K u m (f a) (f' a)) : Good K u (m + 1) (mean p f) (mean p' f') := by
  obtain ⟨n, ratio, moment⟩ := t
  have ut : u ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top u1
  refine ⟨mean_le p fun a ha => (h a ha).1, fun D => ?_⟩
  have one (a : α) : p a * f a ≤ K ^ D * (p' a * f' a) + 2 ^ m * u ^ D * (p' a * (K * u⁻¹) ^ n a) := by
    by_cases ha : a ∈ p.support
    swap; · rw [(p.apply_eq_zero_iff a).2 ha, zero_mul]; exact zero_le
    have tail : p a * (2 ^ m * (u ^ D * u⁻¹ ^ n a)) ≤ 2 ^ m * u ^ D * (p' a * (K * u⁻¹) ^ n a) :=
      (mul_le_mul_left (ratio a) _).trans_eq (by rw [mul_pow]; ring)
    by_cases l : n a ≤ D
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le l
      have e : u ^ (n a + d) * u⁻¹ ^ n a = u ^ d := by
        rw [pow_add, mul_right_comm, ← mul_pow, ENNReal.mul_inv_cancel u0 ut, one_pow, one_mul]
      rw [e] at tail
      refine (mul_le_mul_right ((h a ha).2 d) _).trans ?_
      rw [mul_add]
      exact add_le_add ((mul_le_mul_left (ratio a) _).trans_eq (by ring)) tail
    · obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le (not_le.1 l).le
      refine le_add_left (le_trans (mul_le_mul_right ((h a ha).1.trans ?_) _) tail)
      rw [e, pow_add, ← mul_assoc (u ^ D), ← mul_pow, ENNReal.mul_inv_cancel u0 ut, one_pow, one_mul]
      exact one_le_mul (one_le_pow₀ one_le_two) (one_le_pow₀ (ENNReal.one_le_inv.2 u1))
  refine (ENNReal.tsum_le_tsum one).trans ?_
  rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, pow_succ]
  exact add_le_add le_rfl ((mul_le_mul_right moment _).trans_eq (by ring))

/-- A program with at most `k` marked calls, under two hosts that differ by one test at a marked call. -/
theorem Good.run (hK : 1 ≤ K) (u0 : u ≠ 0) (u1 : u ≤ 1) {h h' : (x : Q) → σ → PMF (R x × σ)} {o : Q → Bool} {Inv : σ → Prop}
    (keep : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2) (near : ∀ x s, Inv s → h x s = h' x s ∨ o x ∧ Tested K u (h x s) (h' x s))
    {p : Prog Q R α} {k m : ℕ} (c : p.Calls o k) {s : σ} (hs : Inv s) {f f' : α × σ → ℝ≥0∞}
    (hf : ∀ r ∈ (lawWith h p s).support, Good K u m (f r) (f' r)) : Good K u (m + k) (mean (lawWith h p s) f) (mean (lawWith h' p s) f') := by
  induction p generalizing s k with
  | ret a => simpa [lawWith] using (hf (a, s) (by simp [lawWith])).mono (Nat.le_add_right ..)
  | draw l g ih =>
    simp only [lawWith, mean_bind] at hf ⊢
    exact Good.same l fun b hb => ih b (c b) hs fun r hr => hf r ((PMF.mem_support_bind_iff ..).2 ⟨b, hb, hr⟩)
  | ask x g ih =>
    simp only [lawWith, mean_bind] at hf ⊢
    have next (r) (hr : r ∈ (h x s).support) := ih r.1 (c.2 r.1) (keep x s hs r hr) fun y hy => hf y ((PMF.mem_support_bind_iff ..).2 ⟨r, hr, hy⟩)
    obtain e | ⟨mark, t⟩ := near x s hs
    · rw [← e]; exact (Good.same _ next).mono (by omega)
    · have := c.1
      simp only [mark, Bool.toNat_true] at next this
      exact (Good.test hK u0 u1 t next).mono (by omega)

/-- The loop of trials is one test. -/
theorem tested_trials (hK : 1 ≤ K) (u1 : u ≤ 1) {p p' : PMF (Option β)} (kept : ∀ x, p (some x) ≤ p' (some x)) (drop : p none ≤ K * p' none)
    (room : 1 + p' none * (K * u⁻¹ * 2) ≤ 2 + p' none) (left count : ℕ) : Tested K u (trials p left count) (trials p' left count) := by
  refine ⟨fun o => o.elim left fun x => x.1 - count, ?_, ?_⟩
  · induction left generalizing count with
    | zero => intro o; cases o <;> simp [trials, pure]
    | succ left ih =>
      intro o
      have low (q : PMF (Option β)) : ∀ left c, ∀ x, some x ∈ (trials q left c).support → c ≤ x.1 := by
        intro left
        induction left with
        | zero => intro c x hx; simp [trials, pure] at hx
        | succ left ih =>
          intro c x hx
          obtain ⟨y, -, hy⟩ := (PMF.mem_support_bind_iff ..).1 hx
          cases y with
          | none => exact (Nat.le_succ c).trans (ih _ x hy)
          | some y => obtain rfl := Option.some_inj.1 ((PMF.mem_support_pure_iff ..).1 hy); exact le_rfl
      simp only [trials, bind, PMF.bind_apply, ← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun y => ?_
      cases y with
      | some y => exact (mul_le_mul_left (kept y) _).trans (le_mul_of_one_le_left' (one_le_pow₀ hK))
      | none =>
        by_cases z : o ∈ (trials p left (count + 1)).support
        swap; · simp only [Option.elim_none, (PMF.apply_eq_zero_iff _ o).2 z, mul_zero]; exact zero_le
        refine (mul_le_mul' drop (ih (count + 1) o)).trans_eq ?_
        have e : o.elim (left + 1) (fun x => x.1 - count) = o.elim left (fun x => x.1 - (count + 1)) + 1 := by
          cases o with
          | none => rfl
          | some x => have := low p left _ x z; simp only [Option.elim_some]; omega
        rw [e, pow_succ, Option.elim_none]; ring
  · induction left generalizing count with
    | zero => simp [trials, pure]
    | succ left ih =>
      have big : 1 ≤ K * u⁻¹ := one_le_mul hK (ENNReal.one_le_inv.2 u1)
      have step : mean (trials p' left (count + 1)) (fun o => (K * u⁻¹) ^ o.elim (left + 1) fun x => x.1 - count) ≤ K * u⁻¹ * 2 := by
        refine le_trans (mean_mono _ fun o _ => ?_) ((mean_mul _ _ _).le.trans (mul_le_mul_right (ih (count + 1)) _))
        rw [← pow_succ']
        refine pow_le_pow_right₀ big ?_
        cases o with
        | none => exact le_rfl
        | some x => simp only [Option.elim_some]; omega
      have total : p' none + ∑' x, p' (some x) = 1 := (tsum_option p').symm.trans p'.tsum_coe
      simp only [trials, bind, mean_bind]
      rw [mean, tsum_option]
      simp only [Option.elim_none, Option.elim_some, pure, mean_pure, Nat.sub_self, pow_zero, mul_one]
      refine (ENNReal.add_le_add_iff_right (p'.apply_ne_top none)).1 (le_trans ?_ room)
      rw [add_assoc, add_comm (∑' x, _), total, add_comm]
      exact add_le_add le_rfl (mul_le_mul_right step _)

end Glaze.Game.Joined.Trials
