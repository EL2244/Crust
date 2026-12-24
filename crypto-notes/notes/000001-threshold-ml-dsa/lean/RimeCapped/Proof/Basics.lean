import RimeCapped.Statement.Laws
import Common.Tools.Given
import Common.Tools.GaussVec
/-! # Masses of draws that may fail -/
noncomputable section
namespace RimeCapped
open Classical Finset Function Real Common
open scoped ENNReal
variable {α β : Type} {n : ℕ}

/-! ## Draws with values in an option type -/
theorem tsum_option (f : Option α → ℝ≥0∞) : ∑' o, f o = f none + ∑' a, f (some a) := by
  have := (Option.some_injective α).tsum_eq (f := fun o => if o = none then 0 else f o) (by
    rintro (_ | a) h
    · simp at h
    · exact ⟨a, rfl⟩)
  rw [ENNReal.tsum_eq_add_tsum_ite none]
  congr 1
  exact (tsum_congr fun o => by congr).trans (this.symm.trans (by simp))
theorem none_add_tsum (p : PMF (Option α)) : p none + ∑' a, p (some a) = 1 := (tsum_option p).symm.trans p.tsum_coe
theorem tsum_some_le_one (p : PMF (Option α)) : ∑' a, p (some a) ≤ 1 := le_add_self.trans (none_add_tsum p).le
theorem none_eq (p : PMF (Option α)) : p none = 1 - ∑' a, p (some a) :=
  ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top (tsum_some_le_one p)) (none_add_tsum p)
/-- Two draws are equal if their masses on values are. -/
theorem ext_some {p p' : PMF (Option α)} (h : ∀ a, p (some a) = p' (some a)) : p = p' := PMF.ext fun
  | none => by rw [none_eq, none_eq, tsum_congr h]
  | some a => h a
theorem mean_option (p : PMF (Option α)) (g : Option α → ℝ≥0∞) :
    mean p g = p none * g none + ∑' a, p (some a) * g (some a) := tsum_option _
theorem map_apply' (f : α → β) (p : PMF α) (b : β) : (f <$> p) b = mean p fun a => ind (f a = b) := by
  rw [← mean_ind_eq, mean_map']
theorem bind_apply' (p : PMF α) (f : α → PMF β) (b : β) : p.bind f b = mean p fun a => f a b := PMF.bind_apply ..
theorem isSome_true (p : PMF (Option α)) : (Option.isSome <$> p) true = ∑' a, p (some a) := by
  rw [map_apply', mean_option]; simp [ind]
theorem isSome_false (p : PMF (Option α)) : (Option.isSome <$> p) false = p none := by
  rw [map_apply', mean_option]; simp [ind]
theorem event_isSome (p : PMF (Option α)) : p.toOuterMeasure {o | o.isSome} = (Option.isSome <$> p) true := by
  rw [map_apply', mean_ind]
theorem none_eq_sub (p : PMF (Option α)) : p none = 1 - (Option.isSome <$> p) true := by rw [isSome_true, none_eq]
theorem map_some_apply {f : α → β} (hf : Injective f) (p : PMF (Option α)) (a : α) :
    (Option.map f <$> p) (some (f a)) = p (some a) := by
  rw [map_apply', ← mean_ind_eq]
  exact mean_congr _ fun o _ => ind_congr ((Option.map_injective hf).eq_iff (a := o) (b := some a))
theorem map_none_apply (f : α → β) (p : PMF (Option α)) : (Option.map f <$> p) none = p none := by
  rw [map_apply', ← mean_ind_eq]
  exact mean_congr _ fun o _ => ind_congr Option.map_eq_none_iff
theorem isSome_map (f : α → β) (p : PMF (Option α)) : Option.isSome <$> (Option.map f <$> p) = Option.isSome <$> p := by
  rw [← comp_map]; congr 1; funext o; simp

/-! ## partly and coin -/
theorem partly_apply {w : α → ℝ≥0∞} (h : tsum w ≤ 1) (o : Option α) : partly w o = o.elim (1 - tsum w) w := by
  have e : ∑' o : Option α, o.elim (1 - tsum w) w = 1 := by
    rw [tsum_option]; exact tsub_add_cancel_of_le h
  rw [partly, dif_pos (by rw [e]; simp), PMF.normalize_apply, e]; simp
theorem partly_some {w : α → ℝ≥0∞} (h : tsum w ≤ 1) (a : α) : partly w (some a) = w a := partly_apply h _
theorem partly_none {w : α → ℝ≥0∞} (h : tsum w ≤ 1) : partly w none = 1 - tsum w := partly_apply h _
theorem isSome_partly {w : α → ℝ≥0∞} (h : tsum w ≤ 1) : (Option.isSome <$> partly w) true = tsum w := by
  rw [isSome_true]; exact tsum_congr (partly_some h)
theorem coin_true {r : ℝ} (h : r ≤ 1) : coin r true = .ofReal r := by
  rw [coin, isSome_partly (by simpa using h)]; simp
theorem coin_false {r : ℝ} (h0 : 0 ≤ r) (h : r ≤ 1) : coin r false = .ofReal (1 - r) := by
  rw [coin, isSome_false, partly_none (by simpa using h), ENNReal.ofReal_sub _ h0]; simp
theorem mean_bool (p : PMF Bool) (g : Bool → ℝ≥0∞) : mean p g = p true * g true + p false * g false := by
  rw [mean, tsum_fintype]; simp
theorem mean_coin {r : ℝ} (h0 : 0 ≤ r) (h : r ≤ 1) (g : Bool → ℝ≥0∞) :
    mean (coin r) g = .ofReal r * g true + .ofReal (1 - r) * g false := by
  rw [mean_bool, coin_true h, coin_false h0 h]

/-! ## every -/
section
variable [Inhabited β]
theorem every_eq_some {v : Fin n → Option β} {x : Fin n → β} : every v = some x ↔ v = fun i => some (x i) := by
  unfold every
  refine ⟨fun h => ?_, fun h => by simp [h]⟩
  split_ifs at h with c
  funext i
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.1 (c i)
  rw [← Option.some.inj h]; simp [ha]
theorem every_some (x : Fin n → β) : every (fun i => some (x i)) = some x := every_eq_some.2 rfl
theorem isSome_every {v : Fin n → Option β} : (every v).isSome ↔ ∀ i, (v i).isSome := by
  unfold every; split_ifs with c <;> simp [c]
theorem every_eq_none {v : Fin n → Option β} : every v = none ↔ ∃ i, v i = none := by
  rw [← Option.not_isSome_iff_eq_none, isSome_every]; simp
theorem every_each_some (p : Fin n → PMF (Option β)) (x : Fin n → β) :
    (every <$> each n p) (some x) = ∏ i, p i (some (x i)) := by
  rw [map_apply', ← Gauss.each_eq n p fun i => some (x i), ← mean_ind_eq]
  exact mean_congr _ fun v _ => ind_congr every_eq_some
theorem isSome_every_each (p : Fin n → PMF (Option β)) :
    (Option.isSome <$> (every <$> each n p)) true = ∏ i, (Option.isSome <$> p i) true := by
  simp only [map_apply', mean_map']
  rw [← Gauss.mean_each_prod]
  refine mean_congr _ fun v _ => ?_
  by_cases c : ∀ i, (v i).isSome
  · simp [ind_pos (isSome_every.2 c), c]
  · obtain ⟨i, hi⟩ := not_forall.1 c
    rw [ind_neg (mt isSome_every.1 c), prod_eq_zero (mem_univ i) (ind_neg hi)]

/-! ## sure and tries -/
theorem sure_apply {p : PMF (Option β)} (h : (Option.isSome <$> p) true ≠ 0) (b : β) :
    sure p b = p (some b) / (Option.isSome <$> p) true := by
  have h' := (event_isSome p).trans_ne h
  rw [sure, map_apply', mean_congr (g' := fun o => ind (o = some b)), mean_ind_eq, given_apply h', event_isSome]
  · simp [div_eq_mul_inv]
  · intro o ho
    obtain ⟨a, rfl⟩ := Option.isSome_iff_exists.1 (given_passes h' ho)
    exact ind_congr (by simp)
theorem mul_sure (p : PMF (Option β)) (b : β) : (Option.isSome <$> p) true * sure p b = p (some b) := by
  by_cases h : (Option.isSome <$> p) true = 0
  · rw [h, zero_mul]
    exact (nonpos_iff_eq_zero.1 ((ENNReal.le_tsum b).trans ((isSome_true p).symm.trans h).le)).symm
  · rw [sure_apply h, ENNReal.mul_div_cancel h (PMF.apply_ne_top _ _)]
theorem mul_mean_sure (p : PMF (Option β)) (g : β → ℝ≥0∞) :
    (Option.isSome <$> p) true * mean (sure p) g = ∑' b, p (some b) * g b := by
  rw [mean, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun b => by rw [← mul_assoc, mul_sure]
theorem mem_sure {p : PMF (Option β)} (h : (Option.isSome <$> p) true ≠ 0) {b : β} :
    b ∈ (sure p).support ↔ some b ∈ p.support := by
  simp [sure_apply h, PMF.apply_ne_top]
end
theorem tries_succ_apply (p : PMF (Option β)) (n : ℕ) (o : Option β) :
    tries p (n + 1) o = p none * tries p n o + o.elim 0 fun b => p (some b) := by
  refine (bind_apply' p _ o).trans ?_
  rw [mean_option]
  congr 1
  rcases o with _ | b
  · simp [pure]
  · rw [tsum_eq_single b] <;> simp +contextual [pure, eq_comm]
/-- All n draws fail. -/
theorem tries_none (p : PMF (Option β)) : ∀ n, tries p n none = p none ^ n
  | 0 => by simp [tries, pure]
  | n + 1 => by rw [tries_succ_apply, tries_none p n, pow_succ']; simp
theorem tries_some (p : PMF (Option β)) (b : β) : ∀ n, tries p n (some b) = (∑ i ∈ range n, p none ^ i) * p (some b)
  | 0 => by simp [tries, pure]
  | n + 1 => by
    rw [tries_succ_apply, tries_some p b n, sum_range_succ', add_mul, ← mul_assoc, mul_sum]; simp [pow_succ']
theorem isSome_tries (p : PMF (Option β)) (n : ℕ) : (Option.isSome <$> tries p n) true = 1 - p none ^ n := by
  rw [← tries_none, isSome_true]
  exact ENNReal.eq_sub_of_add_eq (PMF.apply_ne_top _ _) ((add_comm _ _).trans (none_add_tsum _))
/-- A value has its mass under sure, times the chance that some draw passes. -/
theorem tries_some_eq [Inhabited β] (p : PMF (Option β)) (n : ℕ) (b : β) : tries p n (some b) = (1 - p none ^ n) * sure p b := by
  rw [← isSome_tries, isSome_true, tries_some, ← mul_sure, ← mul_assoc, isSome_true, ← ENNReal.tsum_mul_left]
  simp only [tries_some]
theorem tries_some_le [Inhabited β] (p : PMF (Option β)) (n : ℕ) (b : β) : tries p n (some b) ≤ sure p b := by
  rw [tries_some_eq]; exact mul_le_of_le_one_left' tsub_le_self
theorem mean_tries [Inhabited β] (p : PMF (Option β)) (n : ℕ) (g : Option β → ℝ≥0∞) :
    mean (tries p n) g = p none ^ n * g none + (1 - p none ^ n) * mean (sure p) fun b => g (some b) := by
  rw [mean_option, tries_none, mean, ← ENNReal.tsum_mul_left]
  simp only [tries_some_eq, mul_assoc]
/-- At a chance of 0.05 to pass, 4,096 draws all fail with a chance under 2^-300. -/
theorem tries_stop {p : PMF (Option β)} (h : .ofReal 0.05 ≤ (Option.isSome <$> p) true) :
    tries p 4096 none ≤ .ofReal (1 / 2 ^ 300) := by
  have e : p none ≤ .ofReal (19 / 20) := by
    rw [none_eq_sub]
    refine (tsub_le_tsub_left h _).trans_eq ?_
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (by norm_num)]; norm_num
  rw [tries_none]
  refine (pow_le_pow_left' e _).trans ?_
  rw [← ENNReal.ofReal_pow (by norm_num)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (19 / 20 : ℝ) ^ 4096 = ((19 / 20) ^ 68) ^ 60 * (19 / 20) ^ 16 := by rw [← pow_mul, ← pow_add]
    _ ≤ (1 / 2 ^ 5) ^ 60 * 1 := by
      gcongr
      · norm_num
      · exact pow_le_one₀ (by norm_num) (by norm_num)
    _ = _ := by rw [mul_one, div_pow, one_pow, ← pow_mul]

/-! ## Within -/
theorem Within.symm {k : ℝ} {p p' : PMF β} (h : Within k p p') : Within k p' p := ⟨h.2, h.1⟩
theorem Within.mono {k k' : ℝ} {p p' : PMF β} (h : Within k p p') (l : k ≤ k') : Within k' p p' :=
  ⟨h.1.mono (ENNReal.ofReal_le_ofReal l), h.2.mono (ENNReal.ofReal_le_ofReal l)⟩
theorem Within.refl (p : PMF β) : Within 1 p p := ⟨by simpa using RatioLe.refl p, by simpa using RatioLe.refl p⟩
theorem Within.trans {k k' : ℝ} {p p' p'' : PMF β} (hk : 0 ≤ k) (h : Within k p p') (h' : Within k' p' p'') :
    Within (k * k') p p'' := by
  refine ⟨?_, ?_⟩ <;> rw [ENNReal.ofReal_mul hk]
  · exact h.1.trans h'.1
  · rw [mul_comm]; exact h'.2.trans h.2
theorem Within.map {k : ℝ} {p p' : PMF α} (h : Within k p p') (f : α → β) : Within k (f <$> p) (f <$> p') :=
  ⟨h.1.map f, h.2.map f⟩
theorem Within.bind {k k' : ℝ} {p p' : PMF α} {f f' : α → PMF β} (hk : 0 ≤ k) (h : Within k p p')
    (h' : ∀ a, Within k' (f a) (f' a)) : Within (k * k') (p.bind f) (p'.bind f') := by
  refine ⟨?_, ?_⟩ <;> rw [ENNReal.ofReal_mul hk]
  · exact h.1.bind fun a _ => (h' a).1
  · exact h.2.bind fun a _ => (h' a).2
end RimeCapped
