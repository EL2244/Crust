import Ml87.Glaze.SetCounts.Proof.Key.Embeds
import Ml87.Glaze.SetCounts.Statement.Joined
import Ml87.Glaze.SetCounts.Proof.Slots
-- A copy of `Glaze.SetCounts.Proof.Key.Joined` at the constants of ML-DSA-87.
/-! # Slots and the embedding, joined -/
set_option maxRecDepth 2000
noncomputable section
namespace SetCounts.Keys
open Common Real Classical Function MeasureTheory
open JointTest (parts Chal)
open Finset hiding pi image
open scoped ENNReal

section
variable {n : ℕ} {W Y α : Type} [AddCommGroup W] [Fintype W] {F : Frame n W} (ct : Chal → W)
theorem slots_le_one {g : α → Book F Y → ℝ≥0∞} (h : ∀ a b, g a b ≤ 1) (p : Player F Y α) : ∀ b P V v, slots ct g p b P V v ≤ 1 := by
  induction p with
  | ret a => exact fun b _ _ _ => h a b
  | draw p f ih => exact fun b P V v => mean_le_one _ fun x => ih x b P V v
  | ask x f ih =>
    intro b P V v
    rcases x with ⟨l, t, w⟩ | ⟨l, x⟩ | ⟨l, j⟩ | l <;> rw [slots]
    · split_ifs
      · dsimp only; split_ifs
        exacts [(lintegral_mono fun _ => ih ..).trans_eq (by simp), zero_le_one]
      · exact ih ..
    · cases b.arms l x
      exacts [ih .., mean_le_one _ fun _ => ih ..]
    · cases b.releases l j
      exacts [ih .., ih ..]
    · cases b.held l
      exacts [ih .., ih ..]
/-- With at most `Q` armed attempts of at most `m` signers, the factor is at most its value at `(m + 2) Q`. -/
theorem slots_cap {e : ℝ} (he : 1 ≤ e) (m : ℕ) (g : α → ℝ≥0∞) (p : Player F Y α) : ∀ Q b P V v, p.Calls Call.arms Q → p.Calls (Call.over m) 0 →
    (∀ l, ∀ B ∈ b.held l, B.t ≤ m) →
    slots ct (fun a b => .ofReal (e ^ b.paid) * g a) p b P V v ≤ .ofReal (e ^ (b.paid + (m + 2) * Q)) * slots ct (fun a _ => g a) p b P V v := by
  induction p with
  | ret a => exact fun Q b _ _ _ _ _ _ => mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ he (Nat.le_add_right ..))) _
  | draw p f ih => exact fun Q b P V v c c' h => (mean_mono _ fun x _ => ih x Q b P V v (c x) (c' x) h).trans_eq (mean_mul ..)
  | ask x f ih =>
    intro Q b P V v c c' h
    have gone (l) (l') (B) (m : B ∈ update b.held l none l') : B ∈ b.held l' := by
      by_cases e : l' = l
      · simp [e] at m
      · rwa [update_of_ne e] at m
    rcases x with ⟨l, t, w⟩ | ⟨l, x⟩ | ⟨l, j⟩ | l <;> rw [slots, slots]
    · have small : t ≤ m := by have := c'.1; by_contra k; simp [Call.over, not_le.1 k] at this
      have c₂ := c'.2 ()
      rw [Nat.zero_sub] at c₂
      split_ifs
      · dsimp only; split_ifs
        · rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine lintegral_mono fun _ => ih () Q (b.started l t w) _ _ _ (c.2 ()) c₂ fun l' B k => ?_
          by_cases e : l' = l
          · subst e; simp only [Book.started, update_self, Option.mem_def, Option.some.injEq] at k; exact k ▸ small
          · simp only [Book.started, update_of_ne e] at k; exact h l' B k
        · exact zero_le
      · exact ih () Q b _ _ _ (c.2 ()) c₂ h
    · have q : 1 ≤ Q := c.1
      cases a : b.arms l x with
      | none => exact (ih none _ b _ _ _ (c.2 _) (c'.2 _) h).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ he (by gcongr; exact Nat.sub_le ..))) _)
      | some B =>
        have t : B.t ≤ m := h l B (Option.mem_filter_iff.1 a).1
        rw [Option.elim_some, Option.elim_some, ← mean_mul]
        refine mean_mono _ fun y _ => (ih (some _) (Q - 1) (b.armed l B x _) _ _ _ (c.2 _) (c'.2 _) fun l' B' k => ?_).trans
          (mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ he ?_)) _)
        · by_cases e : l' = l
          · subst e; simp only [Book.armed, update_self, Option.mem_def, Option.some.injEq] at k; exact k ▸ t
          · simp only [Book.armed, update_of_ne e] at k; exact h l' B' k
        · obtain ⟨Q, rfl⟩ : ∃ k, Q = k + 1 := ⟨Q - 1, by omega⟩
          simp only [Book.armed, Nat.add_sub_cancel, mul_add, mul_one]; omega
    · cases b.releases l j
      exacts [ih none Q b _ _ _ (c.2 _) (c'.2 _) h, ih (some _) Q (b.released l _) _ _ _ (c.2 _) (c'.2 _) fun l' B k => h l' B (gone l l' B k)]
    · cases b.held l
      exacts [ih () Q (b.dropped l) _ _ _ (c.2 _) (c'.2 _) fun l' B k => h l' B (gone l l' B k), ih () Q (b.dropped l) _ _ _ (c.2 _) (c'.2 _) fun l' B k => h l' B (gone l l' B k)]
end

/-! ## The matrix -/
def pairs (S : Type) : Vec 15 S ≃ Vec 7 S × Vec 8 S := ⟨parts, stack, fun z => funext fun i => by
  unfold stack; split_ifs
  exacts [rfl, congrArg z (Fin.ext (by simp only; omega))], parts_stack⟩
theorem card_images : (Fintype.card (Vec 8 Fq) : ℝ≥0∞) = .ofReal ((q : ℝ) ^ 2048) := by
  have e (m k : ℕ) [NeZero m] (i : Fintype (Fin k → ZMod m)) : (@Fintype.card _ i : ℝ≥0∞) = .ofReal ((m : ℝ) ^ k) := by
    rw [Subsingleton.elim i Pi.instFintype, Fintype.card_fun, ZMod.card, Fintype.card_fin, ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast, Nat.cast_pow]
  exact e q (8 * 256) _
theorem smooths : Smooths := fun κ U c A good v hv u w => by
  have lo (i : Fin (7 * 256)) : √32 * 941 ≤ √((parts v).1 i) := le_sqrt_of_sq_le (by
    rw [mul_pow, sq_sqrt (by norm_num)]; exact le_of_eq_of_le (if_pos i.2).symm (hv ⟨i, by omega⟩))
  have lo' (i : Fin (8 * 256)) : 941 ≤ √((parts v).2 i) := le_sqrt_of_sq_le (le_of_eq_of_le (if_neg (by simp)).symm (hv ⟨7 * 256 + i, by omega⟩))
  have pos (i) : 0 < v i := lt_of_lt_of_le (by dsimp only; split_ifs <;> norm_num) (hv i)
  have band := good (fun i => √((parts v).1 i), fun i => √((parts v).2 i)) (parts u) lo lo' w
  have one (i) (x : ℝ) : exp (-x ^ 2 / (2 * v i)) / √(2 * π * v i) = Smoothing.density √(v i) x := by
    rw [Smoothing.density, sq_sqrt (pos i).le, sqrt_mul (by positivity), mul_comm √(v i)]
  let f (y : Pair) : ℝ := if image A y = w then (∏ i, Smoothing.density √((parts v).1 i) (y.1 i - (parts u).1 i)) * ∏ i, Smoothing.density √((parts v).2 i) (y.2 i - (parts u).2 i) else 0
  have f0 (y) : 0 ≤ f y := by
    have d (s x : ℝ) : 0 ≤ Smoothing.density √s x := by unfold Smoothing.density; positivity
    dsimp only [f]; split_ifs
    exacts [mul_nonneg (prod_nonneg fun _ _ => d ..) (prod_nonneg fun _ _ => d ..), le_rfl]
  change |(q : ℝ) ^ 2048 * ∑' y, f y - 1| ≤ _ at band
  have sum : Summable f := by
    by_contra k
    rw [tsum_eq_zero_of_not_summable k] at band
    norm_num at band
  have e : (∑' z, if (frame U c A).image z = w then ENNReal.ofReal (density v fun i => z i - u i) else 0) = .ofReal (∑' y, f y) := by
    rw [ENNReal.ofReal_tsum_of_nonneg f0 sum, ← (pairs ℤ).tsum_eq]
    refine tsum_congr fun z => ?_
    dsimp only [f]
    rw [apply_ite ENNReal.ofReal, ENNReal.ofReal_zero]
    refine ite_congr rfl (fun _ => congrArg _ ?_) fun _ => rfl
    simp only [density, one]
    exact Fin.prod_univ_add (a := 7 * 256) (b := 8 * 256) fun i => Smoothing.density √(v i) (z i - u i)
  intro x
  rw [show x = .ofReal ((q : ℝ) ^ 2048) * .ofReal (∑' y, f y) from congrArg₂ (· * ·) card_images (by convert e), ← ENNReal.ofReal_mul (by positivity)]
  have := abs_le.1 band
  rw [show (frame U c A).ε = 1 / 2 ^ 110 from rfl]
  generalize (q : ℝ) ^ 2048 * ∑' y, f y = X at this ⊢
  exact ⟨ENNReal.ofReal_le_ofReal (by linarith [this.1]), ENNReal.ofReal_le_ofReal (by linarith [this.2])⟩
theorem parts_scale (c : Chal) (s : Vec 15 ℤ) : parts (scale c s) = (scale c (parts s).1, scale c (parts s).2) := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp only [parts, scale, ringMul] <;> refine sum_congr ?_ fun e _ => ?_
  · rfl
  · rfl
  · rfl
  · have m : Fin.modNat (⟨7 * 256 + i, by omega⟩ : Fin (15 * 256)) = i.modNat := Fin.ext (by simp only [Fin.modNat]; omega)
    rw [m]
    exact congrArg (_ * s ·) (Fin.ext (by simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.divNat]; omega))
theorem imageOf_scale (A : Mat) (c : Chal) (s : Vec 15 ℤ) : imageOf A (scale c s) = scale c (imageOf A s) := by
  rw [imageOf, parts_scale]; exact image_scale A c (parts s)

theorem smooth_ge {κ : Key 15} (U : Finset κ.Party) (c : Caps) : 1 ≤ (frame U c 0).smooth := by
  rw [Frame.smooth, one_le_div] <;> norm_num
theorem any_image {n : ℕ} {W : Type} [AddCommGroup W] (F : Frame n W) (g) :
    ({ F with image := g } : Frame n W).first = F.first ∧ ({ F with image := g } : Frame n W).smooth = F.smooth := ⟨rfl, rfl⟩
theorem first_eq {κ : Key 15} (U : Finset κ.Party) (c : Caps) (A : Mat) : (frame U c A).first = first U c :=
  (any_image (frame U c 0) (frame U c A).image).1
theorem smooth_eq {κ : Key 15} (U : Finset κ.Party) (c : Caps) (A : Mat) : (frame U c A).smooth = (frame U c 0).smooth :=
  (any_image (frame U c 0) (frame U c A).image).2
theorem frame_fits {κ : Key 15} {U : Finset κ.Party} {c : Caps} (f : Fine κ U) (l₁ : 0 < c.least.1) (l₂ : 0 < c.least.2) (u : 0 ≤ c.bound) (p : 0 < c.chance) (A : Mat) : (frame U c A).Fits :=
  ⟨f.outside, f.range.1, f.range.2.1, fun i => by dsimp only; split_ifs <;> norm_num, fun k => by dsimp only; split_ifs; exacts [l₁, l₂],
    by norm_num, by norm_num, u, by norm_num, by norm_num, by norm_num, p⟩
theorem joined : Joined := fun κ r _ U c Y _ D Q range hr hU five l₁ l₂ u p b cap => by
  have f : Fine κ U := ⟨range, hU⟩
  have es := smooth_ge U c
  have m (o A t) : Measurable (underSlots D o A t) := (defined _ _ _ _ (frame_fits f l₁ l₂ u p A) rfl _ _ _).2 _
  have one (o A t V) : underSlots D o A t V ≤ 1 := slots_le_one _ (fun _ _ => by split_ifs <;> simp) ..
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (embeds κ r U _ _ range hr hU five b m one).1 (by positivity))
  rw [onImage, inFirstHalf, ← ENNReal.toReal_ofReal (pow_nonneg (zero_le_one.trans es) _), ← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (mean_ne_top _ fun A => mean_le_one _ fun _ => (lintegral_mono fun _ => one ..).trans_eq (by simp))) ?_
  rw [← mean_mul]
  refine mean_mono _ fun A _ => ?_
  rw [onDeal, ← mean_mul]
  refine mean_mono _ fun d _ => ?_
  split_ifs with g
  swap; · exact zero_le
  refine (slotted 15 _ Y _ (frame_fits f l₁ l₂ u p A) (smooths κ U c A g) rfl (d.hidden U) _ _ fun a _ => if a then 1 else 0).trans ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, Frame.copy, first_eq, smooth_eq, copyOf]
  refine lintegral_mono fun V => ?_
  simp only [underSlots]
  rw [show (fun c' => (frame U c A).image (scale c' (d.hidden U))) = (scale · (imageOf A (d.hidden U))) from funext fun c' => imageOf_scale A c' _]
  simpa only [fromCopy, Book.empty, zero_add] using slots_cap _ es κ.m (fun a : Prop => if a then 1 else 0) _ Q .empty _ V _ (cap ..).1 (cap ..).2.1 fun _ _ k => by simp [Book.empty] at k

theorem factor : Factor := fun κ U c m inner => by
  have s : (frame U c 0).smooth ≤ exp (2⁻¹ ^ 108) := le_trans (by rw [Frame.smooth, div_le_iff₀] <;> norm_num) (add_one_le_exp _)
  have a : (frame U c 0).smooth ^ ((κ.m + 2) * 2 ^ 72) ≤ exp (2⁻¹ ^ 32) := by
    refine (pow_le_pow_right₀ (smooth_ge U c) (Nat.mul_le_mul_right _ (show κ.m + 2 ≤ 16 by omega))).trans ((pow_le_pow_left₀ (zero_le_one.trans (smooth_ge U c)) s _).trans_eq ?_)
    rw [← exp_nat_mul]; norm_num
  have l : loss κ ≤ 2⁻¹ ^ 32 := (loss_le (x := 315) (by exact_mod_cast (by omega : κ.inner + 2 * κ.m ≤ 315))).trans (by norm_num)
  have e : exp (2⁻¹ ^ 32) ≤ (1 + 2⁻¹ ^ 31 : ℝ) := (exp_bound_div_one_sub_of_interval (by positivity) (by norm_num)).trans (by norm_num)
  have p : 1.07 * 2⁻¹ ^ 14 ≤ (2 : ℝ) ^ (-13.9 : ℝ) := by
    rw [show (-13.9 : ℝ) = -(14 : ℕ) + 0.1 by norm_num, rpow_add two_pos, rpow_neg two_pos.le, rpow_natCast, inv_pow, mul_comm]
    refine mul_le_mul_of_nonneg_left (le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) ?_) (by positivity)
    rw [← rpow_natCast ((2 : ℝ) ^ (0.1 : ℝ)), ← rpow_mul two_pos.le]; norm_num
  calc _ ≤ (1 + 2⁻¹ ^ 31 : ℝ) * ((1 + 2⁻¹ ^ 14) * (1 + 2⁻¹ ^ 31)) := by
        gcongr
        exacts [a.trans e, (exp_le_exp.2 l).trans e]
    _ ≤ 1 + 1.07 * 2⁻¹ ^ 14 := by norm_num
    _ ≤ _ := by linarith

end SetCounts.Keys
