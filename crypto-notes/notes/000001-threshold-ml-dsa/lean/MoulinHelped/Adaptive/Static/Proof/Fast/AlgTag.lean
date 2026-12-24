-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.AlgTag`.
import MoulinMajority.Proof.AlgFit
import MoulinHelped.Adaptive.Static.Proof.Fast.AlgLin
import MoulinHelped.Adaptive.Static.Proof.Fast.TidyPieces
open MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Function Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open Shared.Gauss (Chal conj)
variable {x y : Vals} {r : Kp × Kq}

theorem wide_ext {v w : Vals} (h : ∀ c < 8, (v c).1 = (w c).1) (h' : ∀ c < 16, (v c).2 = (w c).2) : wide v = wide w :=
  Prod.ext (congrArg ofCoords (funext fun c => h c c.2)) (congrArg coordsq.symm (funext fun c => h' c c.2))
theorem wide_fst_congr {v w : Vals} (h : ∀ c < 8, (v c).1 = (w c).1) : (wide v).1 = (wide w).1 := congrArg ofCoords (funext fun c => h c c.2)
theorem wide_snd_congr {v w : Vals} (h : ∀ c < 16, (v c).2 = (w c).2) : (wide v).2 = (wide w).2 :=
  congrArg coordsq.symm (funext fun c => h c c.2)
theorem wide_fst_zero {v : Vals} : (wide v).1 = 0 ↔ ∀ c < 8, (v c).1 = 0 :=
  ofCoords.map_eq_zero_iff.trans ⟨fun h c hc => congrFun h ⟨c, hc⟩, fun h => funext fun c => h c c.2⟩
theorem wide_snd_zero {v : Vals} : (wide v).2 = 0 ↔ ∀ c < 16, (v c).2 = 0 :=
  coordsq.symm.map_eq_zero_iff.trans ⟨fun h c hc => congrFun h ⟨c, hc⟩, fun h => funext fun c => h c c.2⟩
theorem element_add (x y : Vals) (k : ℕ) : element (x + y) k = element x k + element y k :=
  wide_add (skip _ x) (skip _ y)
theorem element_sub (x y : Vals) (k : ℕ) : element (x - y) k = element x k - element y k := wide_sub (skip _ x) (skip _ y)
theorem element_smul (c : Twin) (x : Vals) (k : ℕ) : element (c • x) k = up c * element x k := wide_smul' c (skip _ x)
theorem element_zero (k : ℕ) : element 0 k = 0 := wide_zero
theorem element_at_zero (x : Vals) : element x 0 = wide x := congrArg wide (funext fun i => by simp [skip])
theorem element_cat_zero (a : Kp × Kq) (y : Vals) : element (cat (8, 16) (narrow a) y) 0 = a := by
  rw [element_at_zero, ← wide_cut (n := (8, 16)) le_rfl le_rfl, cut_cat, wide_cut le_rfl le_rfl, wide_narrow]
theorem element_cat_succ (x y : Vals) (k : ℕ) : element (cat (8, 16) x y) (k + 1) = element y k := by
  unfold element
  rw [show skip (8 * (k + 1), 16 * (k + 1)) (cat (8, 16) x y) = skip (8 * k, 16 * k) (skip (8, 16) (cat (8, 16) x y)) by
    rw [skip_skip]; congr 2 <;> simp <;> ring, skip_cat]
theorem element_cut {n : ℕ × ℕ} {k : ℕ} (h : 8 * (k + 1) ≤ n.1 ∧ 16 * (k + 1) ≤ n.2) (x : Vals) : element (cut n x) k = element x k := by
  refine wide_ext (fun c hc => ?_) fun c hc => ?_
  · exact if_pos (by omega)
  · exact if_pos (by omega)
def coefAt (n : ℕ × ℕ) (x : Vals) (b : ℕ) : Kp × Kq := wide fun c => ((x (n.1 * c + b)).1, (x (n.2 * c + b)).2)
theorem coefAt_byCoef (n : ℕ × ℕ) (x : ℕ → Kp × Kq) (b : ℕ) :
    (b < n.1 → (coefAt n (byCoef n x) b).1 = (x b).1) ∧ (b < n.2 → (coefAt n (byCoef n x) b).2 = (x b).2) := by
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · show ofCoords _ = _
    rw [LinearEquiv.symm_apply_eq]; funext c
    have hc := c.2
    have h : n.1 * c + b < 8 * n.1 := by nlinarith
    simp only [byCoef, cut, if_pos h, Nat.mul_add_mod, Nat.mod_eq_of_lt hb, Nat.mul_add_div (by omega : n.1 > 0),
      Nat.div_eq_of_lt hb, add_zero, nth_fin]
  · show coordsq.symm _ = _
    rw [LinearEquiv.symm_apply_eq]; funext c
    have hc := c.2
    have h : n.2 * c + b < 16 * n.2 := by nlinarith
    simp only [byCoef, cut, if_pos h, Nat.mul_add_mod, Nat.mod_eq_of_lt hb, Nat.mul_add_div (by omega : n.2 > 0),
      Nat.div_eq_of_lt hb, add_zero, nth_fin]
theorem byCoef_coefAt (n : ℕ × ℕ) (x : Vals) : byCoef n (coefAt n x) = cut (8 * n.1, 16 * n.2) x := by
  funext k
  simp only [byCoef, cut, coefAt, wide, ofCoords, LinearEquiv.apply_symm_apply]
  ext
  · dsimp only; split_ifs with h
    · have : k / n.1 < 8 := Nat.div_lt_of_lt_mul (by omega)
      rw [nth_eq, dif_pos this, Nat.div_add_mod]
    · rfl
  · dsimp only; split_ifs with h
    · have : k / n.2 < 16 := Nat.div_lt_of_lt_mul (by omega)
      rw [nth_eq, dif_pos this, Nat.div_add_mod]
    · rfl
theorem byCoef_congr {n : ℕ × ℕ} {x y : ℕ → Kp × Kq} (h : (∀ b < n.1, (x b).1 = (y b).1) ∧ ∀ b < n.2, (x b).2 = (y b).2) :
    byCoef n x = byCoef n y := by
  funext k
  simp only [byCoef, cut]
  ext
  · dsimp only; split_ifs with hk
    · rw [h.1 _ (Nat.mod_lt _ (by omega))]
    · rfl
  · dsimp only; split_ifs with hk
    · rw [h.2 _ (Nat.mod_lt _ (by omega))]
    · rfl
theorem byCoef_eq_zero {n : ℕ × ℕ} {x : ℕ → Kp × Kq} : byCoef n x = 0 ↔ (∀ b < n.1, (x b).1 = 0) ∧ ∀ b < n.2, (x b).2 = 0 := by
  refine ⟨fun h => ⟨fun b hb => ?_, fun b hb => ?_⟩, fun h => (byCoef_congr (y := fun _ => 0) h).trans (byCoef_zero n)⟩
  · rw [← (coefAt_byCoef n x b).1 hb, h]; exact congrArg Prod.fst wide_zero
  · rw [← (coefAt_byCoef n x b).2 hb, h]; exact congrArg Prod.snd wide_zero

theorem tagAt_eq (x : Vals) (b : ℕ) : tagAt x b = coefAt (369, 81) (skip (2960, 1312) x) b := by
  simp only [tagAt, coefAt, skip, add_assoc]
theorem recordAt_add (x y : Vals) (b : ℕ) : shareBlock (x + y) b = shareBlock x b + shareBlock y b := by
  unfold shareBlock; split_ifs
  · exact wide_add (skip _ x) (skip _ y)
  · rw [← element_add, ← cutL_apply, map_add]; rfl
theorem recordAt_smul (c : Twin) (x : Vals) (b : ℕ) : shareBlock (c • x) b = up c * shareBlock x b := by
  unfold shareBlock; split_ifs
  · exact wide_smul' c (skip _ x)
  · rw [← element_smul, ← cutL_apply, map_smul]; rfl
theorem tagKey_add (x y : Vals) : tagKey (x + y) = tagKey x + tagKey y := wide_add (skip _ x) (skip _ y)
theorem tagKey_smul (c : Twin) (x : Vals) : tagKey (c • x) = up c * tagKey x := wide_smul' c (skip _ x)
theorem tagAt_add (x y : Vals) (b : ℕ) : tagAt (x + y) b = tagAt x b + tagAt y b := wide_add (fun c => ((x (2960 + 369 * c + b)).1, (x (1312 + 81 * c + b)).2))
  fun c => ((y (2960 + 369 * c + b)).1, (y (1312 + 81 * c + b)).2)
theorem tagAt_smul (c : Twin) (x : Vals) (b : ℕ) : tagAt (c • x) b = up c * tagAt x b := wide_smul' c fun k => ((x (2960 + 369 * k + b)).1, (x (1312 + 81 * k + b)).2)
theorem Lin.recordAt {L : OutputShares → Vals} (h : Lin L) (b : ℕ) : Half up fun o => shareBlock (L o) b := ⟨fun x y => by simp only [h.1, recordAt_add], fun c x => by simp only [h.2, recordAt_smul]⟩
theorem Lin.tagKey {L : OutputShares → Vals} (h : Lin L) : Half up fun o => MoulinHelped.Adaptive.tagKey (L o) := ⟨fun x y => by simp only [h.1, tagKey_add], fun c x => by simp only [h.2, tagKey_smul]⟩
theorem Lin.tagAt {L : OutputShares → Vals} (h : Lin L) (b : ℕ) : Half up fun o => MoulinHelped.Adaptive.tagAt (L o) b := ⟨fun x y => by simp only [h.1, tagAt_add], fun c x => by simp only [h.2, tagAt_smul]⟩
theorem weighedBy_add (r : Kp × Kq) (y z : ℕ → Kp × Kq) : combineBy r (fun b => y b + z b) = combineBy r y + combineBy r z := by
  ext <;> simp [combineBy, mul_add, sum_add_distrib]
theorem weighedBy_sub (r : Kp × Kq) (y z : ℕ → Kp × Kq) : combineBy r (fun b => y b - z b) = combineBy r y - combineBy r z := by
  ext <;> simp [combineBy, mul_sub, sum_sub_distrib]
theorem weighedBy_mul (r a : Kp × Kq) (y : ℕ → Kp × Kq) : combineBy r (fun b => a * y b) = a * combineBy r y := by
  ext <;> simp [combineBy, mul_sum, mul_left_comm]
theorem weighedBy_congr {y z : ℕ → Kp × Kq} (h : (∀ b < 369, (y b).1 = (z b).1) ∧ ∀ b < 81, (y b).2 = (z b).2) :
    combineBy r y = combineBy r z := by
  unfold combineBy
  rw [sum_congr rfl fun b hb => congrArg (r.1 ^ (b + 1) * ·) (h.1 b (mem_range.1 hb)),
    sum_congr rfl fun b hb => congrArg (r.2 ^ (b + 1) * ·) (h.2 b (mem_range.1 hb))]
theorem Half.weighedBy (r : Kp × Kq) {y : OutputShares → ℕ → Kp × Kq} (h : ∀ b, Half up (y · b)) : Half up fun o => combineBy r (y o) :=
  ⟨fun a b => (congrArg _ (funext fun k => (h k).1 a b)).trans (weighedBy_add r (y a) (y b)),
    fun c a => (congrArg _ (funext fun k => (h k).2 c a)).trans (weighedBy_mul r (up c) (y a))⟩
theorem cut_cat_wide {n m : ℕ × ℕ} (x : Vals) {y : Vals} (h : cut m y = y) : cut (n.1 + m.1, n.2 + m.2) (cat n x y) = cat n x y := by
  funext k; rw [← h]; simp only [cut, cat]; ext <;> dsimp only <;> split_ifs <;> first | rfl | omega
theorem parts_cut (x : Vals) : (∀ b, shareBlock (cut (5912, 2608) x) b = shareBlock x b) ∧ tagKey (cut (5912, 2608) x) = tagKey x ∧
    (∀ b < 369, (tagAt (cut (5912, 2608) x) b).1 = (tagAt x b).1) ∧ ∀ b < 81, (tagAt (cut (5912, 2608) x) b).2 = (tagAt x b).2 := by
  refine ⟨fun b => ?_, wide_ext (fun c hc => if_pos (by omega)) fun c hc => if_pos (by omega),
    fun b hb => wide_fst_congr fun c hc => if_pos (by omega), fun b hb => wide_snd_congr fun c hc => if_pos (by omega)⟩
  unfold shareBlock; split_ifs
  · exact wide_ext (fun c hc => if_pos (by omega)) fun c hc => if_pos (by omega)
  · rw [cut_cut]; rfl
theorem record_zero_fst (x : Vals) : (∀ k < 5912, (x k).1 = 0) ↔
    (∀ b < 369, (shareBlock x b).1 = 0) ∧ (tagKey x).1 = 0 ∧ ∀ b < 369, (tagAt x b).1 = 0 := by
  constructor
  · refine fun h => ⟨fun b hb => ?_, wide_fst_zero.2 fun c hc => h _ (by omega), fun b hb => wide_fst_zero.2 fun c hc => h _ (by omega)⟩
    unfold shareBlock; split_ifs
    · exact wide_fst_zero.2 fun c hc => h _ (by omega)
    · exact wide_fst_zero.2 fun c hc => (if_pos (by omega)).trans (h _ (by omega))
  · rintro ⟨h1, h2, h3⟩ k hk
    by_cases a : k < 2944
    · have := h1 (k / 8 + 1) (by omega)
      rw [shareBlock, if_neg (by omega)] at this
      have := wide_fst_zero.1 this (k % 8) (by omega)
      simp only [skip, cut, Nat.add_sub_cancel, Nat.div_add_mod, if_pos a] at this
      exact this
    by_cases b : k < 2952
    · have := h1 0 (by omega)
      rw [shareBlock, if_pos rfl] at this
      have := wide_fst_zero.1 this (k - 2944) (by omega)
      simp only [skip] at this
      rwa [show 2944 + (k - 2944) = k by omega] at this
    by_cases c : k < 2960
    · have := wide_fst_zero.1 h2 (k - 2952) (by omega)
      simp only [skip] at this
      rwa [show 2952 + (k - 2952) = k by omega] at this
    · have := wide_fst_zero.1 (h3 ((k - 2960) % 369) (by omega)) ((k - 2960) / 369) (by omega)
      dsimp only at this
      rwa [show 2960 + 369 * ((k - 2960) / 369) + (k - 2960) % 369 = k by omega] at this
theorem record_zero_snd (x : Vals) : (∀ k < 2608, (x k).2 = 0) ↔
    (∀ b < 81, (shareBlock x b).2 = 0) ∧ (tagKey x).2 = 0 ∧ ∀ b < 81, (tagAt x b).2 = 0 := by
  constructor
  · refine fun h => ⟨fun b hb => ?_, wide_snd_zero.2 fun c hc => h _ (by omega), fun b hb => wide_snd_zero.2 fun c hc => h _ (by omega)⟩
    unfold shareBlock; split_ifs
    · exact wide_snd_zero.2 fun c hc => h _ (by omega)
    · exact wide_snd_zero.2 fun c hc => (if_pos (by omega)).trans (h _ (by omega))
  · rintro ⟨h1, h2, h3⟩ k hk
    by_cases a : k < 1280
    · have := h1 (k / 16 + 1) (by omega)
      rw [shareBlock, if_neg (by omega)] at this
      have := wide_snd_zero.1 this (k % 16) (by omega)
      simp only [skip, cut, Nat.add_sub_cancel, Nat.div_add_mod, if_pos a] at this
      exact this
    by_cases b : k < 1296
    · have := h1 0 (by omega)
      rw [shareBlock, if_pos rfl] at this
      have := wide_snd_zero.1 this (k - 1280) (by omega)
      simp only [skip] at this
      rwa [show 1280 + (k - 1280) = k by omega] at this
    by_cases c : k < 1312
    · have := wide_snd_zero.1 h2 (k - 1296) (by omega)
      simp only [skip] at this
      rwa [show 1296 + (k - 1296) = k by omega] at this
    · have := wide_snd_zero.1 (h3 ((k - 1312) % 81) (by omega)) ((k - 1312) / 81) (by omega)
      dsimp only at this
      rwa [show 1312 + 81 * ((k - 1312) / 81) + (k - 1312) % 81 = k by omega] at this
def withTags (s : Vals) (v₀ tk : Kp × Kq) : Vals := let x := cat (2944, 1280) s (cat (8, 16) (narrow v₀) (narrow tk))
  cat (2960, 1312) x (byCoef (369, 81) fun b => shareBlock x b * tk)
def TrueTags (x : Vals) : Prop := byCoef (369, 81) (fun b => shareBlock x b * tagKey x - tagAt x b) = 0
theorem cut_cat_le {m n : ℕ × ℕ} (h : m.1 ≤ n.1 ∧ m.2 ≤ n.2) (x y : Vals) : cut m (cat n x y) = cut m x := by
  funext k; simp only [cut, cat]; ext <;> dsimp only <;> split_ifs <;> first | rfl | omega
theorem cut_byCoef (n : ℕ × ℕ) (x : ℕ → Kp × Kq) : cut (8 * n.1, 16 * n.2) (byCoef n x) = byCoef n x := by
  rw [byCoef, cut_cut, min_self, min_self]
theorem parts_congr (h : cut (2960, 1312) x = cut (2960, 1312) y) : shareBlock x = shareBlock y ∧ tagKey x = tagKey y := by
  have p (k : ℕ) (hk : k < 2960) : (x k).1 = (y k).1 := by simpa only [cut, if_pos hk] using congrArg Prod.fst (congrFun h k)
  have p' (k : ℕ) (hk : k < 1312) : (x k).2 = (y k).2 := by simpa only [cut, if_pos hk] using congrArg Prod.snd (congrFun h k)
  refine ⟨funext fun b => ?_, wide_ext (fun c hc => p _ (by omega)) fun c hc => p' _ (by omega)⟩
  unfold shareBlock; split_ifs
  · exact wide_ext (fun c hc => p _ (by omega)) fun c hc => p' _ (by omega)
  · congr 1; funext k; simp only [cut]; ext <;> dsimp only <;> split_ifs
    exacts [p _ (by omega), rfl, p' _ (by omega), rfl]
theorem recordAt_sub (x y : Vals) (b : ℕ) : shareBlock (x - y) b = shareBlock x b - shareBlock y b :=
  eq_sub_of_add_eq (by rw [← recordAt_add, sub_add_cancel])
theorem tagKey_sub (x y : Vals) : tagKey (x - y) = tagKey x - tagKey y := eq_sub_of_add_eq (by rw [← tagKey_add, sub_add_cancel])
theorem tagAt_sub (x y : Vals) (b : ℕ) : tagAt (x - y) b = tagAt x b - tagAt y b :=
  eq_sub_of_add_eq (by rw [← tagAt_add, sub_add_cancel])
theorem withTags_parts (s : Vals) (v₀ tk : Kp × Kq) : let x := withTags s v₀ tk
    cut (2944, 1280) x = cut (2944, 1280) s ∧ shareBlock x 0 = v₀ ∧ (∀ b, shareBlock x (b + 1) = shareBlock s (b + 1)) ∧ tagKey x = tk ∧
      cut (5912, 2608) x = x ∧ TrueTags x := by
  intro x
  obtain ⟨h1, h2⟩ := parts_congr (x := x) (cut_cat (2960, 1312) _ _)
  have c0 : cut (2944, 1280) x = cut (2944, 1280) s := (cut_cat_le (by decide) _ _).trans (cut_cat _ _ _)
  have k : tagKey x = tk := by
    rw [h2, tagKey, show ((2952, 1296) : ℕ × ℕ) = ((2944, 1280).1 + (8, 16).1, (2944, 1280).2 + (8, 16).2) from rfl, ← skip_skip,
      skip_cat, skip_cat, wide_narrow]
  refine ⟨c0, ?_, fun b => ?_, k, cut_cat_wide (n := (2960, 1312)) (m := (2952, 1296)) _ (cut_byCoef (369, 81) _), ?_⟩
  · rw [h1, shareBlock, if_pos rfl, skip_cat, ← element_at_zero, element_cat_zero]
  · simp only [shareBlock, Nat.succ_ne_zero, if_false, c0]
  · have t (b : ℕ) := coefAt_byCoef (369, 81) (fun b => shareBlock x b * tk) b
    have e (b : ℕ) : tagAt x b = coefAt (369, 81) (byCoef (369, 81) fun b => shareBlock x b * tk) b := by
      rw [tagAt_eq, h1]; exact congrArg (coefAt (369, 81) · b) (skip_cat ..)
    exact byCoef_eq_zero.2 ⟨fun b hb => by rw [k, e, Prod.fst_sub, (t b).1 hb, sub_self],
      fun b hb => by rw [k, e, Prod.snd_sub, (t b).2 hb, sub_self]⟩
theorem TrueTags.eq (h : TrueTags x) : cut (5912, 2608) x = withTags x (shareBlock x 0) (tagKey x) := by
  obtain ⟨-, h0, h1, h2, h3, h4⟩ := withTags_parts x (shareBlock x 0) (tagKey x)
  generalize withTags x (shareBlock x 0) (tagKey x) = y at h0 h1 h2 h3 h4
  have r (b : ℕ) : shareBlock y b = shareBlock x b := by cases b; exacts [h0, h1 _]
  obtain ⟨a1, a2⟩ := byCoef_eq_zero.1 h
  obtain ⟨b1, b2⟩ := byCoef_eq_zero.1 h4
  have p := (record_zero_fst (x - y)).2 ⟨fun b _ => by rw [recordAt_sub, r, sub_self]; rfl, by rw [tagKey_sub, h2, sub_self]; rfl,
    fun b hb => by
      have u := a1 b hb; have v := b1 b hb
      rw [r, h2] at v; rw [tagAt_sub]; simp only [Prod.fst_sub] at u v ⊢; linear_combination v - u⟩
  have p' := (record_zero_snd (x - y)).2 ⟨fun b _ => by rw [recordAt_sub, r, sub_self]; rfl, by rw [tagKey_sub, h2, sub_self]; rfl,
    fun b hb => by
      have u := a2 b hb; have v := b2 b hb
      rw [r, h2] at v; rw [tagAt_sub]; simp only [Prod.snd_sub] at u v ⊢; linear_combination v - u⟩
  rw [← h3]; funext k; simp only [cut]
  ext <;> dsimp only <;> split_ifs with hk
  exacts [sub_eq_zero.1 (p k hk), rfl, sub_eq_zero.1 (p' k hk), rfl]

def tagGap (r : Kp × Kq) (x : Vals) : Kp × Kq := tagKey x * combineBy r (shareBlock x) - combineBy r (tagAt x)
theorem tagGap_eq (r : Kp × Kq) (x : Vals) : tagGap r x = combineBy r fun b => shareBlock x b * tagKey x - tagAt x b := by
  rw [tagGap, weighedBy_sub, ← weighedBy_mul]; simp only [mul_comm]
theorem TrueTags.gap (h : TrueTags x) (r : Kp × Kq) : tagGap r x = 0 := by
  rw [tagGap_eq, weighedBy_congr (z := fun _ => 0) (byCoef_eq_zero.1 h)]; ext <;> simp [combineBy]
theorem TrueTags.gap_add (h : TrueTags x) (r : Kp × Kq) (e : Vals) : tagGap r (x + e) = combineBy r fun b =>
    tagKey x * shareBlock e b + tagKey e * shareBlock x b + tagKey e * shareBlock e b - tagAt e b := by
  obtain ⟨h1, h2⟩ := byCoef_eq_zero.1 h
  rw [tagGap_eq]
  refine weighedBy_congr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · have := h1 b hb
    simp only [recordAt_add, tagKey_add, tagAt_add, Prod.fst_add, Prod.fst_mul, Prod.fst_sub] at this ⊢
    linear_combination this
  · have := h2 b hb
    simp only [recordAt_add, tagKey_add, tagAt_add, Prod.snd_add, Prod.snd_mul, Prod.snd_sub] at this ⊢
    linear_combination this
variable (X : OutputShares → Vals) (s : Vals) (more : Kp × Kq → OutputShares → Vals) (o : OutputShares)
theorem entryKey_zero : element (entryKey X more r o) 0 = tagKey (X o) - element (o .tagTest) 0 := element_cat_zero _ _
theorem entryKey_one : element (entryKey X more r o) 1 = combineBy r (shareBlock (X o)) - element (o .tagTest) 1 := (element_cat_succ _ _ 0).trans (element_cat_zero _ _)
theorem entryKey_rest : skip (16, 32) (entryKey X more r o) = more r o := by
  rw [show ((16, 32) : ℕ × ℕ) = ((8, 16).1 + (8, 16).1, (8, 16).2 + (8, 16).2) from rfl, ← skip_skip, entryKey, skip_cat, skip_cat]
theorem entryGap_true {l : Vals} (h0 : element l 0 = tagKey (X o) - element (o .tagTest) 0)
    (h1 : element l 1 = combineBy r (shareBlock (X o)) - element (o .tagTest) 1) : wide (entryGap X s r l o) =
    tagGap r (X o) + (element s 0 - element (triples o) 0) - element (o .tagTest) 4 := by
  rw [entryGap, wide_narrow, h0, h1, tagGap, show element (triples o) 0 = _ from element_cat_zero _ _]; ring
theorem entryTest_true (z : Kp × Kq) : wide (entryTest s (z - element (o .tagTest) 4) o) =
    element (o .tagTest) 3 * z + (element s 1 - element (triples o) 1) := by
  rw [entryTest, wide_narrow, show element (triples o) 1 = _ from (element_cat_succ _ _ 0).trans ((element_at_zero _).trans (wide_narrow _))]
  ring
theorem triples_zero : element (triples o) 0 = element (o .tagTest) 0 * element (o .tagTest) 1 - element (o .tagTest) 2 := element_cat_zero _ _
theorem cut_triples : cut (16, 32) (triples o) = triples o := cut_cat_wide (n := (8, 16)) (m := (8, 16)) _ (cut_narrow le_rfl le_rfl _)

def Aff (f L : OutputShares → Vals) : Prop := Lin L ∧ ∀ o, f o = L o + f 0
theorem Lin.aff {L : OutputShares → Vals} (h : Lin L) : Aff L L := ⟨h, fun o => by rw [h.map_zero, add_zero]⟩
theorem Aff.add {f L : OutputShares → Vals} (h : Aff f L) (o γ : OutputShares) : f (o + γ) = f o + L γ := by rw [h.2 (o + γ), h.2 o, h.1.map_add]; abel
theorem Aff.sub {f L : OutputShares → Vals} (h : Aff f L) (o γ : OutputShares) : f (o - γ) = f o - L γ := by rw [h.2 (o - γ), h.2 o, h.1.map_sub]; abel
theorem Aff.curve {f L : OutputShares → Vals} (h : Aff f L) (n : ℕ) (c : ℕ → OutputShares) (e : ℕ) :
    f (MoulinMajority.curve n c e) = MoulinMajority.curve n (fun k => if k = 0 then f (c 0) else L (c k)) e := by
  have e1 : L (MoulinMajority.curve n c e) = MoulinMajority.curve n (fun k => L (c k)) e := by
    unfold MoulinMajority.curve; exact (map_sum (h.1.mk' L) _ _).trans (sum_congr rfl fun k _ => h.1.map_smul _ _)
  rw [h.2, e1]; unfold MoulinMajority.curve
  rw [sum_range_succ', sum_range_succ']
  simp only [Nat.succ_ne_zero, if_false, if_true, pow_zero, one_smul, h.2 (c 0), add_assoc]
theorem lin_entryCoin (n : ℕ) : Lin (entryCoin n) := .narrow ((Lin.name _).element n)
theorem aff_entryKey {X L M : OutputShares → Vals} {more} (h : Aff X L) (h' : Aff (more r) M) : Aff (entryKey X more r) (entryKey L (fun _ => M) r) := by
  have l : Lin (entryKey L (fun _ => M) r) := .cat _ (.narrow (h.1.tagKey.minus ((Lin.name _).element 0)))
    (.cat _ (.narrow ((Half.weighedBy r h.1.recordAt).minus ((Lin.name _).element 1))) h'.1)
  refine ⟨l, fun o => ?_⟩
  simp only [entryKey, ← cat_add, ← narrow_add, Pi.zero_apply, element_zero]
  rw [h.2 o, h'.2 o, tagKey_add, show shareBlock (L o + X 0) = _ from funext (recordAt_add _ _), weighedBy_add]
  generalize combineBy r (shareBlock (L o)) = a, combineBy r (shareBlock (X 0)) = b
  exact congrArg₂ _ (congrArg narrow (by ring)) (congrArg₂ _ (congrArg narrow (by ring)) rfl)
theorem aff_entryGap {X L : OutputShares → Vals} (h : Aff X L) (s l : Vals) : Aff (entryGap X s r l) fun o => let e := element (o .tagTest)
    narrow (element l 0 * e 1 + element l 1 * e 0 + e 2 - combineBy r (tagAt (L o)) - e 4) := by
  have e (k : ℕ) := (Lin.name .tagTest).element k
  refine ⟨.narrow ((((((e 1).mul _).add ((e 0).mul _)).add (e 2)).minus (Half.weighedBy r h.1.tagAt)).minus (e 4)), fun o => ?_⟩
  simp only [entryGap, ← narrow_add, Pi.zero_apply, element_zero]
  rw [h.2 o, show tagAt (L o + X 0) = _ from funext (tagAt_add _ _), weighedBy_add]
  generalize combineBy r (tagAt (L o)) = a, combineBy r (tagAt (X 0)) = b
  exact congrArg narrow (by ring)
theorem aff_entryTest (s : Vals) (y : Kp × Kq) : Aff (entryTest s y) (entryTest 0 y) := by
  have e (k : ℕ) := (Lin.name .tagTest).element k
  refine ⟨?_, fun o => ?_⟩
  · unfold entryTest; simp only [element_zero, add_zero]; exact .narrow (((e 3).mul _).add (e 5))
  · simp only [entryTest, ← narrow_add, Pi.zero_apply, element_zero]; congr 1; ring
theorem lin_keyHeld : Lin keyWithMasks := .cat _ (.of fun _ => ⟨.fst _ _, .snd _ _⟩) (.name _)
def keyTaggedLin (r : Vals) (o : OutputShares) : Vals := let low := cut (0, 1280) (ofQ fun k => (r k).1.valMinAbs + (r k).2)
  cut (5912, 2608) (keyWithMasks o + cat (2960, 1312) 0 (byCoef (0, 81) fun b => shareBlock low b * tagKey (keyWithMasks o)))
theorem aff_keyTagged (r : Vals) : Aff (keyTagged r) (keyTaggedLin r) := by
  refine ⟨.cut _ (lin_keyHeld.plus (.cat _ .zero' (.byCoef _ fun _ => lin_keyHeld.tagKey.mul _))), fun o => ?_⟩
  have z : tagKey 0 = 0 := wide_zero
  have c (a b : Vals) : cat (2960, 1312) 0 (a + b) = cat (2960, 1312) 0 a + cat (2960, 1312) 0 b := by rw [← cat_add, add_zero]
  simp only [keyTagged, keyTaggedLin, z, lin_keyHeld.map_zero, mul_zero, byCoef_zero, add_zero, zero_add, c]
  rw [← cutL_apply (5912, 2608), ← cutL_apply (5912, 2608), ← cutL_apply (5912, 2608), ← map_add]
  congr 1; abel
theorem cut_keyTagged (r : Vals) (o : OutputShares) : cut (2944, 1280) (keyTagged r o) =
    cut (2944, 1280) fun k => ((o .key k).1, (o .tieMask k).2 + ((r k).1.valMinAbs : ℤ) + (r k).2) := by
  funext k
  simp only [keyTagged, keyWithMasks, cut, cat, ofQ, Pi.add_apply, Pi.zero_apply, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
  ext <;> dsimp only <;> split_ifs <;> first | omega | rfl | ring
theorem cut_fst_past {n : ℕ × ℕ} {k : ℕ} (h : n.1 ≤ k) (v : Vals) : (cut n v k).1 = 0 := if_neg (not_lt.2 h)
theorem cut_snd_past {n : ℕ × ℕ} {k : ℕ} (h : n.2 ≤ k) (v : Vals) : (cut n v k).2 = 0 := if_neg (not_lt.2 h)
theorem coefAt_add (n : ℕ × ℕ) (x y : Vals) (b : ℕ) : coefAt n (x + y) b = coefAt n x b + coefAt n y b :=
  wide_add (fun c => ((x (n.1 * c + b)).1, (x (n.2 * c + b)).2)) fun c => ((y (n.1 * c + b)).1, (y (n.2 * c + b)).2)
theorem low_parts {low : Vals} (lowP : ∀ k, (low k).1 = 0) (past : ∀ k, 1280 ≤ k → low k = 0) :
    shareBlock low 0 = 0 ∧ tagKey low = 0 ∧ (∀ b, tagAt low b = 0) ∧ ∀ b, (shareBlock low b).1 = 0 := by
  have z (v : Vals) (h : ∀ c, (v c).1 = 0) (h' : ∀ c, (v c).2 = 0) : wide v = 0 :=
    (wide_ext (w := 0) (fun c _ => h c) fun c _ => h' c).trans wide_zero
  have l0 : shareBlock low 0 = 0 := by
    rw [shareBlock, if_pos rfl]; exact z _ (fun c => lowP (2944 + c)) fun c => congrArg Prod.snd (past (1280 + c) (by omega))
  have l1 : tagKey low = 0 := z _ (fun c => lowP (2952 + c)) fun c => congrArg Prod.snd (past (1296 + c) (by omega))
  have l2 (b : ℕ) : tagAt low b = 0 :=
    z _ (fun c => lowP (2960 + 369 * c + b)) fun c => congrArg Prod.snd (past (1312 + 81 * c + b) (by omega))
  have l3 (b : ℕ) : (shareBlock low b).1 = 0 := by
    unfold shareBlock; split_ifs
    · exact wide_fst_zero.2 fun c _ => lowP (2944 + c)
    · exact wide_fst_zero.2 fun c _ => by simp only [skip, cut, lowP, ite_self]
  exact ⟨l0, l1, l2, l3⟩
theorem coefAt_byCoef_zero (n : ℕ × ℕ) (m : ℕ) (x : ℕ → Kp × Kq) (b : ℕ) : (coefAt n (byCoef (0, m) x) b).1 = 0 :=
  wide_fst_zero.2 fun c _ => by simp only [byCoef, cut, mul_zero, Nat.not_lt_zero, if_false]
theorem coefAt_snd (n n' m : ℕ) (x : Vals) (b : ℕ) : (coefAt (n, m) x b).2 = (coefAt (n', m) x b).2 := wide_snd_congr fun _ _ => rfl
theorem keyTagged_parts (r : Vals) (o : OutputShares) : let x := keyTagged r o; let e := skip (1301, 1301) r - tagRelations o
    shareBlock x 0 = wide (o .macKeys) ∧ tagKey x = element (o .macKeys) 1 ∧
    byCoef (369, 81) (fun b => shareBlock x b * tagKey x - tagAt x b) = -cut (2952, 1296) e := by
  intro x e
  let low : Vals := cut (0, 1280) (ofQ fun k => (r k).1.valMinAbs + (r k).2)
  let T : Vals := skip (1301, 1301) r + byCoef (0, 81) fun b => shareBlock low b * tagKey (keyWithMasks o)
  obtain ⟨p1, p2, p3, p4⟩ := parts_cut (keyWithMasks o + low + cat (2960, 1312) 0 T)
  obtain ⟨z1, z2⟩ := parts_congr (x := cat (2960, 1312) 0 T) (y := 0) (cut_cat _ _ _)
  have r0 (b : ℕ) : shareBlock 0 b = 0 := by simpa using recordAt_sub 0 0 b
  have lowP (k : ℕ) : (low k).1 = 0 := cut_fst_past (Nat.zero_le k) _
  have past (k : ℕ) (hk : 1280 ≤ k) : low k = 0 := Prod.ext (lowP k) (cut_snd_past hk _)
  obtain ⟨l0, l1, l2, l3⟩ := low_parts lowP past
  have hr (b : ℕ) : shareBlock x b = shareBlock (keyWithMasks o) b + shareBlock low b := by
    rw [show shareBlock x b = _ from p1 b, recordAt_add, recordAt_add, z1, r0, add_zero]
  have hk : tagKey x = tagKey (keyWithMasks o) := by
    rw [show tagKey x = _ from p2, tagKey_add, tagKey_add, z2, l1, add_zero, show tagKey 0 = 0 from wide_zero, add_zero]
  have ht (b : ℕ) : tagAt (keyWithMasks o + low + cat (2960, 1312) 0 T) b = tagAt (keyWithMasks o) b + (coefAt (369, 81) (skip (1301, 1301) r) b +
      coefAt (369, 81) (byCoef (0, 81) fun b => shareBlock low b * tagKey (keyWithMasks o)) b) := by
    rw [tagAt_add, tagAt_add, l2, add_zero, tagAt_eq (cat _ _ _), skip_cat, coefAt_add]
  refine ⟨?_, ?_, ?_⟩
  · rw [hr, l0, add_zero, shareBlock, if_pos rfl, keyWithMasks, skip_cat]
  · rw [hk, tagKey, show ((2952, 1296) : ℕ × ℕ) = ((2944, 1280).1 + (8, 16).1, (2944, 1280).2 + (8, 16).2) from rfl, ← skip_skip,
      keyWithMasks, skip_cat]; rfl
  · have c : cut (2952, 1296) e = byCoef (369, 81) (coefAt (369, 81) (skip (1301, 1301) r)) -
        byCoef (369, 81) fun b => shareBlock (keyWithMasks o) b * tagKey (keyWithMasks o) - tagAt (keyWithMasks o) b := by
      rw [byCoef_coefAt, ← cut_byCoef, ← cutL_apply (2952, 1296), map_sub]
      exact congrArg₂ _ rfl (cut_cat ..)
    rw [c, neg_sub, ← byCoef_sub]
    refine byCoef_congr ⟨fun b hb => ?_, fun b hb => ?_⟩
    · have g : (coefAt (369, 81) (byCoef (0, 81) fun b => shareBlock low b * tagKey (keyWithMasks o)) b).1 = 0 :=
        coefAt_byCoef_zero ..
      rw [Prod.fst_sub, show (tagAt x b).1 = _ from p3 b hb, ht, hr, hk]
      simp only [Prod.fst_add, Prod.fst_mul, Prod.fst_sub, g, l3]; ring
    · have g : (coefAt (369, 81) (byCoef (0, 81) fun b => shareBlock low b * tagKey (keyWithMasks o)) b).2 = _ :=
        (coefAt_snd _ 0 _ _ b).trans ((coefAt_byCoef (0, 81) (fun b => shareBlock low b * tagKey (keyWithMasks o)) b).2 hb)
      rw [Prod.snd_sub, show (tagAt x b).2 = _ from p4 b hb, ht, hr, hk]
      simp only [Prod.snd_add, Prod.snd_mul, Prod.snd_sub, g]; ring
theorem aff_handHeld (d : Vals) : Aff (fun o => cut (5912, 2608) (o .keyMask + d)) fun o => cut (5912, 2608) (o .keyMask) := ⟨.cut _ (.name _), fun o => by
  simp only [Pi.zero_apply, zero_add]; exact (cutL (5912, 2608)).map_add _ _⟩
theorem lin_handFit (r : Kp × Kq) : Lin fun o => fitSum (5960, 2704) r (cat (5912, 2608) (o .keyMask) (o .tagTest)) := .fitSum _ _ (.cat _ (.name _) (.name _))

theorem cat_sub (n : ℕ × ℕ) (x x' y y' : Vals) : cat n (x - x') (y - y') = cat n x y - cat n x' y' :=
  eq_sub_of_add_eq (by rw [← cat_add, sub_add_cancel, sub_add_cancel])
theorem Lin.on_curve {L : OutputShares → Vals} (h : Lin L) (f : ℕ) (c : ℕ → OutputShares) (e : ℕ) : L (curve f c e) = curve f (fun k => L (c k)) e := by
  unfold curve; exact (map_sum (h.mk' L) _ _).trans (sum_congr rfl fun k _ => h.map_smul _ _)
theorem deg_quad {Q : OutputShares → Vals} (P : OutputShares → OutputShares → Vals) (L : OutputShares → Vals) (h1 : ∀ o', Lin (P · o')) (h2 : ∀ o, Lin (P o))
    (hL : Lin L) (h : ∀ o, Q o = P o o - L o) {f : ℕ} (c : ℕ → OutputShares) : Deg (2 * f) fun e => Q (curve f c e) := by
  have pow {m : ℕ} (hm : m ≤ 2 * f) (v : Vals) : Deg (2 * f) fun e : ℕ => (e : Twin) ^ m • v :=
    ⟨fun k => if k = m then v else 0, fun e => by
      rw [curve, sum_eq_single m (fun k _ hk => by rw [if_neg hk, smul_zero]) fun h => absurd (mem_range.2 (by omega)) h, if_pos rfl]⟩
  have a : Deg (2 * f) (∑ i ∈ range (f + 1), ∑ j ∈ range (f + 1), fun e : ℕ => (e : Twin) ^ (i + j) • P (c i) (c j)) :=
    .sum _ fun i hi => .sum _ fun j hj => pow (by have := mem_range.1 hi; have := mem_range.1 hj; omega) _
  have b : Deg (2 * f) (curve f fun k => L (c k)) := (Deg.of_curve f _).mono (by omega)
  refine (funext fun e => ?_ : (fun e => Q (curve f c e)) = _) ▸ a.sub b
  rw [h, hL.on_curve, (h1 _).on_curve, Pi.sub_apply]
  simp only [(h2 _).on_curve, Finset.sum_apply]
  simp only [curve, smul_sum, smul_smul, pow_add]
def triplesP (o o' : OutputShares) : Vals :=
  cat (8, 16) (narrow (element (o .tagTest) 0 * element (o' .tagTest) 1)) (narrow (element (o .tagTest) 3 * element (o' .tagTest) 4))
def triplesL (o : OutputShares) : Vals := cat (8, 16) (narrow (element (o .tagTest) 2)) (narrow (element (o .tagTest) 5))
theorem triples_eq (o : OutputShares) : triples o = triplesP o o - triplesL o := by
  rw [triples, triplesP, triplesL, ← cat_sub, ← narrow_sub, ← narrow_sub]
theorem lin_triplesP_left (o' : OutputShares) : Lin (triplesP · o') :=
  .cat _ (.narrow (((Lin.name _).element 0).times _)) (.narrow (((Lin.name _).element 3).times _))
theorem lin_triplesP_right (o : OutputShares) : Lin (triplesP o) :=
  .cat _ (.narrow (((Lin.name _).element 1).mul _)) (.narrow (((Lin.name _).element 4).mul _))
theorem lin_triplesL : Lin triplesL := .cat _ (.narrow ((Lin.name _).element 2)) (.narrow ((Lin.name _).element 5))
theorem triples_deg {f : ℕ} (c : ℕ → OutputShares) : Deg (2 * f) fun e => triples (curve f c e) :=
  deg_quad triplesP triplesL lin_triplesP_left lin_triplesP_right lin_triplesL triples_eq c
theorem tagClaims_deg {f : ℕ} (c : ℕ → OutputShares) : Deg (2 * f) fun e => tagRelations (curve f c e) :=
  deg_quad (fun o o' => cat (2952, 1296) (byCoef (369, 81) fun b => shareBlock (keyWithMasks o) b * tagKey (keyWithMasks o')) (triplesP o o'))
    (fun o => cat (2952, 1296) (byCoef (369, 81) (tagAt (keyWithMasks o))) (triplesL o))
    (fun o' => .cat _ (.byCoef _ fun b => (lin_keyHeld.recordAt b).times _) (lin_triplesP_left o'))
    (fun o => .cat _ (.byCoef _ fun _ => lin_keyHeld.tagKey.mul _) (lin_triplesP_right o))
    (.cat _ (.byCoef _ lin_keyHeld.tagAt) lin_triplesL) (fun o => by rw [tagRelations, ← cat_sub, ← byCoef_sub, ← triples_eq]) c
end MoulinHelped.Adaptive
