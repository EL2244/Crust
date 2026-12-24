import Sylvanite.Spec.Lemmas.Math.Sampler.BasicMore
import Sylvanite.Spec.Lemmas.Eqns.Spec.Oracle
/-!
For q ≤ 2^bits and bits ≤ 64, `uniform q bits` puts equal mass on each value below `q` and fails with chance (1 -
q/2^bits)^256; `many` fails at most n times as often.
-/
open PMF ENNReal
namespace Sylvanite

theorem Pr_eq_apply {α} (p : PMF α) (a : α) : Pr p (· = a) = p a := by
  have : {x | x = a} = {a} := rfl
  rw [Pr, this, toOuterMeasure_apply_singleton]

/-- If `p` puts at most the mass of `q` on every point but `none`, they are within `p none`. -/
theorem close_of_le {α} (p q : PMF (Option α)) (h : ∀ a, p (some a) ≤ q (some a)) :
    Close (p none) p q := by
  classical
  have key : ∀ E : Option α → Prop, Pr p E ≤ Pr q E + p none := by
    intro E
    simp only [Pr, toOuterMeasure_apply]
    rw [← tsum_ite_eq none (fun _ => p none), ← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun o => ?_
    cases o with
    | none => simp only [if_true]; exact (Set.indicator_le_self _ _ _).trans le_add_self
    | some a =>
      by_cases hE : E (some a)
      · simp [Set.indicator, hE, h]
      · simp [Set.indicator, hE]
  have split : ∀ (r : PMF (Option α)) (E : Option α → Prop), Pr r E + Pr r (fun o => ¬ E o) = 1 := by
    intro r E
    simp only [Pr, toOuterMeasure_apply]
    rw [← ENNReal.tsum_add, ← r.tsum_coe]
    congr 1; funext o
    by_cases hE : E o <;> simp [Set.indicator, hE]
  intro E
  refine ⟨key E, ?_⟩
  have h1 := key fun o => ¬ E o
  have h2 : Pr q (fun o => ¬ E o) ≠ ∞ := ne_top_of_le_ne_top one_ne_top (le_add_self.trans (split q E).le)
  rw [← ENNReal.add_le_add_iff_right h2, split, ← split p E, add_assoc, add_comm (p none)]
  gcongr

namespace Sampler
variable {α : Type}

/-- One try. -/
noncomputable def once (f : Word → Option α) : PMF (Option α) := (uniformOfFintype Word).map f

theorem dist_tries_succ (f : Word → Option α) (t) :
    (tries f (t + 1)).dist = (once f).bind fun o => match o with
      | some a => PMF.pure (some a)
      | none => (tries f t).dist := by
  rw [tries, dist, once, bind_map]
  congr 1; funext w
  simp only [Function.comp]
  cases f w <;> rfl

/-- All `t` tries fail. -/
theorem tries_none (f : Word → Option α) (t) : (tries f t).dist none = once f none ^ t := by
  induction t with
  | zero => simp [tries]
  | succ t ih =>
    rw [dist_tries_succ, bind_apply, tsum_eq_single none]
    · simp only [ih]; ring
    · rintro (_ | a) h
      · exact absurd rfl h
      · simp

/-- Some try gives `a` after `i < t` failures. -/
theorem tries_some (f : Word → Option α) (t) (a : α) :
    (tries f t).dist (some a) = once f (some a) * ∑ i ∈ Finset.range t, once f none ^ i := by
  classical
  induction t with
  | zero => simp [tries]
  | succ t ih =>
    rw [dist_tries_succ, bind_apply, ENNReal.tsum_eq_add_tsum_ite none, tsum_eq_single (some a)]
    · simp only [ih, Finset.sum_range_succ', pow_succ, ← Finset.sum_mul]
      simp; ring
    · rintro (_ | b) h
      · simp
      · have : a ≠ b := by rintro rfl; exact h rfl
        simp [this]

/-- A filter on the low bits: the mass of an accepted value. -/
theorem once_filter_some {bits} (hb : bits ≤ 64) (P : ℕ → Prop) [DecidablePred P] (v : ℕ) :
    once (fun w => if P (low bits w) then some (low bits w) else none) (some v) =
      if P v ∧ v < 2 ^ bits then ((2 : ℝ≥0∞) ^ bits)⁻¹ else 0 := by
  classical
  have : once (fun w => if P (low bits w) then some (low bits w) else none) =
      ((uniformOfFintype Word).map (low bits)).map fun x => if P x then some x else none := by
    rw [map_comp, once]; rfl
  rw [this, map_apply, tsum_eq_single v]
  · rw [map_low_apply hb]; by_cases P v <;> simp [*]
  · intro x hx; rw [if_neg]; split <;> simp [Ne.symm hx]

/-- A filter on the low bits: the mass of a rejection. -/
theorem once_filter_none {bits} (hb : bits ≤ 64) (P : ℕ → Prop) [DecidablePred P] :
    once (fun w => if P (low bits w) then some (low bits w) else none) none =
      (((Finset.range (2 ^ bits)).filter fun x => ¬ P x).card : ℝ≥0∞) / 2 ^ bits := by
  classical
  have : once (fun w => if P (low bits w) then some (low bits w) else none) =
      ((uniformOfFintype Word).map (low bits)).map fun x => if P x then some x else none := by
    rw [map_comp, once]; rfl
  rw [this, map_apply, tsum_eq_sum (s := (Finset.range (2 ^ bits)).filter fun x => ¬ P x)]
  · rw [Finset.sum_congr rfl (g := fun _ => ((2 : ℝ≥0∞) ^ bits)⁻¹)]
    · simp [div_eq_mul_inv]
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_range] at hx
      simp [map_low_apply hb, hx]
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_range, not_and, not_not] at hx
    rw [map_low_apply hb]
    by_cases h : x < 2 ^ bits <;> simp [h, hx]

/-! ## One value below `q` -/

/-- The chance that one word is rejected. -/
noncomputable def rej (q bits : ℕ) : ℝ≥0∞ := 1 - q / 2 ^ bits

/-- The mass that `uniform q bits` puts on each value below `q`. -/
noncomputable def mass (q bits : ℕ) : ℝ≥0∞ :=
  ((2 : ℝ≥0∞) ^ bits)⁻¹ * ∑ i ∈ Finset.range cap, rej q bits ^ i

theorem once_uniform_none {q bits : ℕ} (hb : bits ≤ 64) :
    once (fun w => if low bits w < q then some (low bits w) else none) none = rej q bits := by
  rw [once_filter_none hb (· < q)]
  have : ((Finset.range (2 ^ bits)).filter fun x => ¬ x < q) = Finset.Ico q (2 ^ bits) := by
    ext x; simp; omega
  rw [this, Nat.card_Ico, rej, ENNReal.natCast_sub, ENNReal.sub_div (by simp)]
  push_cast
  rw [ENNReal.div_self (by simp) (by simp)]

theorem uniform_none {q bits : ℕ} (hb : bits ≤ 64) :
    (uniform q bits).dist none = (1 - (q : ℝ≥0∞) / 2 ^ bits) ^ 256 := by
  rw [uniform, tries_none, once_uniform_none hb]; rfl

/-- Every value below `q` has the same mass, and no other value occurs. -/
theorem uniform_some {q bits : ℕ} (hq : q ≤ 2 ^ bits) (hb : bits ≤ 64) (v : ℕ) :
    (uniform q bits).dist (some v) = if v < q then mass q bits else 0 := by
  rw [uniform, tries_some, once_uniform_none hb, once_filter_some hb (· < q)]
  by_cases h : v < q
  · simp [h, h.trans_le hq, mass]
  · simp [h]

theorem mass_le {q bits : ℕ} (hq : q ≤ 2 ^ bits) (hb : bits ≤ 64) : mass q bits ≤ (q : ℝ≥0∞)⁻¹ := by
  have := mass_le_inv_card (uniform q bits).dist ((Finset.range q).map ⟨some, Option.some_injective _⟩)
    (mass q bits) (by
      simp only [Finset.mem_map, Finset.mem_range]
      rintro _ ⟨v, hv, rfl⟩
      simp [uniform_some hq hb, hv])
  simpa using this

/-! ## Several values -/

theorem dist_many_succ (p : Sampler (Option α)) (n) :
    (many p (n + 1)).dist = p.dist.bind fun o => match o with
      | none => PMF.pure none
      | some a => (many p n).dist.map (Option.map (a :: ·)) := by
  rw [many, dist_bind]
  congr 1; funext o
  cases o with
  | none => rfl
  | some a => exact dist_map _ _

/-- The values are independent. -/
theorem many_some (p : Sampler (Option α)) (n) (l : List α) :
    (many p n).dist (some l) =
      if l.length = n then (l.map fun a => p.dist (some a)).prod else 0 := by
  classical
  induction n generalizing l with
  | zero => cases l <;> simp [many]
  | succ n ih =>
    rw [dist_many_succ, bind_apply]
    cases l with
    | nil =>
      simp only [List.length_nil, Nat.zero_ne_add_one, if_false, ENNReal.tsum_eq_zero]
      rintro (_ | a)
      · simp
      · simp only [map_apply, mul_eq_zero, ENNReal.tsum_eq_zero]
        right; rintro (_ | r) <;> simp
    | cons a r =>
      rw [tsum_eq_single (some a)]
      · simp only [map_apply]
        rw [tsum_eq_single (some r)]
        · simp [ih]
        · rintro (_ | r') h
          · simp
          · have : r ≠ r' := by rintro rfl; exact h rfl
            simp [this]
      · rintro (_ | b) h
        · simp
        · have : a ≠ b := by rintro rfl; exact h rfl
          simp only [map_apply, mul_eq_zero, ENNReal.tsum_eq_zero]
          right; rintro (_ | r) <;> simp [this]

/-- A step that fails with `p none`, followed by steps that fail with at most `ε`. -/
theorem bind_none_le {β} (p : PMF (Option α)) (f : Option α → PMF (Option β)) (ε : ℝ≥0∞)
    (h : ∀ a, p (some a) ≠ 0 → f (some a) none ≤ ε) : p.bind f none ≤ p none + ε := by
  classical
  rw [bind_apply, ENNReal.tsum_eq_add_tsum_ite none]
  gcongr
  · exact mul_le_of_le_one_right' (coe_le_one _ _)
  · calc _ ≤ ∑' o, p o * ε := by
          refine ENNReal.tsum_le_tsum ?_
          rintro (_ | a)
          · simp
          · by_cases h0 : p (some a) = 0
            · simp [h0]
            · simp only [reduceCtorEq, if_false]; gcongr; exact h a h0
      _ = ε := by rw [ENNReal.tsum_mul_right, tsum_coe, one_mul]

theorem many_none_le (p : Sampler (Option α)) (n) : (many p n).dist none ≤ n * p.dist none := by
  classical
  induction n with
  | zero => simp [many]
  | succ n ih =>
    rw [dist_many_succ]
    refine (bind_none_le _ _ (n * p.dist none) fun a _ => ?_).trans (by push_cast; rw [add_mul, one_mul, add_comm])
    simp only [map_apply]
    rw [tsum_eq_single none]
    · simpa using ih
    · rintro (_ | r) h
      · exact absurd rfl h
      · simp

/-- Every list of `n` values below `q` has the same mass, and no other list occurs. -/
theorem many_uniform_some {q bits : ℕ} (hq : q ≤ 2 ^ bits) (hb : bits ≤ 64) (n : ℕ) (l : List ℕ) :
    (many (uniform q bits) n).dist (some l) =
      if l.length = n ∧ ∀ v ∈ l, v < q then mass q bits ^ n else 0 := by
  rw [many_some]
  by_cases hl : l.length = n
  · by_cases h : ∀ v ∈ l, v < q
    · rw [if_pos hl, if_pos ⟨hl, h⟩, ← hl, List.map_congr_left (g := fun _ => mass q bits)]
      · simp
      · intro v hv; simp [uniform_some hq hb, h v hv]
    · rw [if_pos hl, if_neg (fun c => h c.2)]
      push Not at h
      obtain ⟨v, hv, h⟩ := h
      apply List.prod_eq_zero
      exact List.mem_map.2 ⟨v, hv, by simp [uniform_some hq hb, h]⟩
  · simp [hl]

theorem many_uniform_none_le {q bits : ℕ} (hb : bits ≤ 64) (n : ℕ) :
    (many (uniform q bits) n).dist none ≤ n * (1 - (q : ℝ≥0∞) / 2 ^ bits) ^ 256 := by
  rw [← uniform_none hb]; exact many_none_le _ _

theorem Close.mono {β} {ε ε' : ℝ≥0∞} {p p' : PMF β} (h : Close ε p p') (he : ε ≤ ε') :
    Close ε' p p' := fun E => ⟨(h E).1.trans (by gcongr), (h E).2.trans (by gcongr)⟩

/-- With at least half of the words accepted, one element fails with chance at most `2 ^ -256`. -/
theorem rej_le_half {q bits : ℕ} (h : 2 ^ bits ≤ 2 * q) :
    (1 - (q : ℝ≥0∞) / 2 ^ bits) ^ 256 ≤ (2 ^ 256)⁻¹ := by
  rw [ENNReal.inv_pow]
  gcongr
  rw [tsub_le_iff_right]
  have : (2 : ℝ≥0∞)⁻¹ ≤ q / 2 ^ bits := by
    rw [ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm, ← div_eq_mul_inv,
      ENNReal.div_le_iff (by simp) (by simp), mul_comm]
    exact_mod_cast h
  calc (1 : ℝ≥0∞) = 2⁻¹ + 2⁻¹ := ENNReal.inv_two_add_inv_two.symm
    _ ≤ _ := by gcongr

end Sampler
end Sylvanite
