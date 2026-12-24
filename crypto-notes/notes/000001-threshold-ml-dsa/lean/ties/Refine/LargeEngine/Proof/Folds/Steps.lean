import Refine.LargeEngine.Proof.Folds.Forms
/-! # The inner product of the whole entries after each step of a fold -/
noncomputable section
namespace Refine.LargeEngine.Folding
open Finset Proof
open large_engine.base (Ring)
open large_engine.program
variable {ρ : Ring} (P : Plan) (pts : List Vector) (me : ℕ) {S : Sided ρ} {w : List (Chk ρ)}

/-- The functional that reads the products, and the inner product of the whole entries. -/
def reader (S : Sided ρ) : Ten ρ := atMe P me S.values .Out
def whole (S : Sided ρ) : Chk ρ := ∑ a ∈ range S.s.length, pairing ρ (S.left P me a) (S.y.getD a 0)
/-- The term of the left factor of group x and the right factor of group y. -/
def term (S : Sided ρ) (x y : ℕ) : Ten ρ :=
  if x < S.rows.groups.length ∧ y < S.rows.groups.length then (S.group x).2.2 • tensor ρ ((S.group x).1.mul ρ (S.group y).2.1) else 0
/-- Both sides have the same entries, and the parts that are kept apart belong to some of them. -/
def Even (S : Sided ρ) : Prop := S.y.length = S.s.length ∧ ∀ x ∈ S.extra, x.2.1 < S.s.length

theorem extra_over {n each b r : ℕ} (hr : r < each) (h : n ≤ b * each) (a : ℕ → Chk ρ) (l : List (Ten ρ × ℕ × Chk ρ)) (hl : ∀ x ∈ l, x.2.1 < n) :
    (l.map fun x => if x.2.1 % each = r then a (x.2.1 / each) • x.1 else 0).sum =
      overBlocks n each b r fun m i => a m • (l.map fun x => if x.2.1 = i then x.1 else 0).sum := by
  induction l with
  | nil => simp [overBlocks]
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, smul_add, over_add, smul_ite, smul_zero]
    rw [ih fun y hy => hl y (List.mem_cons_of_mem _ hy), over_single hr (hl x List.mem_cons_self) h fun m => a m • x.1]
theorem whole_fold (e : Even S) (hw : 0 < w.length) : whole P me (S.fold w) = ∑ m ∈ range w.length, ∑ m' ∈ range w.length,
    w.getD m 0 * w.getD m' 0 * crossing S.s.length (upTo S.s.length w.length) m m' fun x y => pairing ρ (S.left P me x) (S.y.getD y 0) := by
  have l : (S.fold w).s.length = upTo S.s.length w.length := by simp [Sided.fold]
  rw [whole, l, sum_congr rfl (g := fun r => pairs ρ
    (overBlocks S.s.length (upTo S.s.length w.length) w.length r fun m i => w.getD m 0 • S.left P me i)
    (overBlocks S.s.length (upTo S.s.length w.length) w.length r fun m i => w.getD m 0 • S.y.getD i 0)), cross_blocks]
  · refine sum_congr rfl fun m _ => sum_congr rfl fun m' _ => ?_
    rw [← smul_eq_mul, smul_crossing]
    exact crossing_congr fun x _ y _ => by rw [← pairs_eq, pairing_smul_left, pairing_smul_right, smul_eq_mul, mul_assoc]
  · intro r hr
    have hr := mem_range.1 hr
    rw [pairs_eq]
    congr 2
    · simp only [Sided.left, Sided.fold, range_at hr, smul_add, over_add, duals_eq, map_over, map_smul, List.map_map]
      rw [← extra_over hr (cover _ hw) (w.getD · 0) _ e.2]
      rfl
    · simp only [Sided.fold, range_at hr, e.1]
theorem Even.fold (e : Even S) (hw : 0 < w.length) : Even (S.fold w) := by
  refine ⟨by simp [Sided.fold], fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
  have := e.2 y hy
  simpa [Sided.fold] using Nat.mod_lt y.2.1 (show 0 < upTo S.s.length w.length from Nat.div_pos (by omega) hw)

theorem whole_append (e : Even S) {Z : Sided ρ} {u v : List (Ten ρ)} (hv : Z.values = S.values) (hs : Z.s = S.s ++ u) (hy : Z.y = S.y ++ v)
    (he : Z.extra = S.extra) : whole P me Z = whole P me S + ∑ a ∈ range u.length, form (reader P me S) (u.getD a 0) (v.getD a 0) := by
  simp only [whole, Sided.left, hv, hs, hy, he, List.length_append, sum_range_add]
  congr 1
  · exact sum_congr rfl fun a ha => by
      rw [List.getD_append _ _ _ _ (mem_range.1 ha), List.getD_append _ _ _ _ (e.1 ▸ mem_range.1 ha)]
  · refine sum_congr rfl fun a _ => ?_
    rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by have := e.1; omega), e.1, Nat.add_sub_cancel_left,
      List.sum_eq_zero, add_zero]
    · rfl
    · intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact if_neg (by have := e.2 y hy; omega)
theorem Even.spreadStars (e : Even S) : Even (S.spreadStars P pts w) :=
  ⟨by simp [Sided.spreadStars, e.1], fun x hx => by have := e.2 x hx; simp [Sided.spreadStars]; omega⟩

theorem over_apply (n each b r : ℕ) (f : ℕ → ℕ → Ten ρ) (c : ℕ) : overBlocks n each b r f c = overBlocks n each b r fun m i => f m i c :=
  map_over (ρ := ρ) n each b (LinearMap.proj c) r f
section
variable (h : ρ ≠ .Huge)
include h
theorem whole_stars (e : Even S) (hw : w.length = (layout P.steps.val ρ).blocks[0]!) : whole P me (S.spreadStars P pts w) = whole P me S +
    pairs ρ (reader P me S) (∑ m ∈ range w.length, ∑ m' ∈ range w.length, (w.getD m 0 * w.getD m' 0) • S.crossStars P pts m m') := by
  rw [whole_append P me e (Z := S.spreadStars P pts w) rfl rfl rfl rfl, List.length_map, List.length_range,
    sum_congr rfl fun r hr => by rw [range_at (mem_range.1 hr), range_at (mem_range.1 hr)], cross_blocks]
  simp only [map_sum, Sided.crossStars, smul_crossing, map_crossing, ← hw]
  refine congrArg _ (sum_congr rfl fun m _ => sum_congr rfl fun m' _ => crossing_congr fun x _ y _ => ?_)
  show form _ _ (w.getD m' 0 • flat ρ (S.star P pts y).2.2) = _
  simp only [map_smul, LinearMap.smul_apply, form_times h, smul_eq_mul]
  ring
theorem whole_groups (e : Even S) (hg : ∀ x ∈ S.rows.groups, x.1.count = (layout P.steps.val ρ).width)
    (hd : (layout P.steps.val ρ).width ≤ degreeOf ρ) : let each := (layout P.steps.val ρ).each
    whole P me (S.spreadGroups P w) = whole P me S + pairs ρ (reader P me S)
      (∑ m ∈ range w.length, ∑ m' ∈ range w.length, w.getD m' 0 • ∑ r ∈ range each, term S (m * each + r) (m' * each + r)) := by
  intro each
  rw [whole_append P me e (Z := S.spreadGroups P w) rfl rfl rfl rfl, rows_length, List.length_range, sum_blocks, sum_comm,
    sum_congr rfl fun t ht => (sum_congr rfl (g := fun r => form (reader P me S)
      (overBlocks S.rows.groups.length each w.length r fun _ i => ((S.group i).2.2 * ex ρ ^ t) • flat ρ ((S.group i).1.val · t))
      (overBlocks S.rows.groups.length each w.length r fun m i => w.getD m 0 • flat ρ ((S.group i).2.1.val · t))) ?_).trans
      (cross_blocks _ _ _ _ _ _), sum_comm, map_sum]
  · refine congrArg _ (sum_congr rfl fun m _ => ?_)
    rw [sum_comm, map_sum]
    refine sum_congr rfl fun m' _ => ?_
    show _ = pairs ρ _ (w.getD m' 0 • crossing S.rows.groups.length each m m' fun x y =>
      (S.group x).2.2 • tensor ρ ((S.group x).1.mul ρ (S.group y).2.1))
    rw [sum_crossing, smul_crossing, map_crossing]
    refine crossing_congr fun x hx y _ => ?_
    have c := hg (S.group x) (by rw [Sided.group, List.getD_eq_getElem _ _ hx]; exact List.getElem_mem _)
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [← form_lanes h _ _ _ (c ▸ hd), c, mul_sum, mul_sum]
    exact sum_congr rfl fun t _ => by ring
  · intro r hr
    have hr' : r < (List.range each).length := by simpa using hr
    rw [rows_at _ 0 hr' (mem_range.1 ht), rows_at _ 0 hr' (mem_range.1 ht), List.getD_eq_getElem _ _ hr', List.getElem_range]
    congr 2
    · funext c
      rw [over_apply, mul_comm, ← smul_eq_mul]
      refine (map_over (ρ := ρ) _ _ _ (LinearMap.lsmul _ _ (ex ρ ^ t)) _ _).trans ?_
      congr 1
      funext m i
      simp only [LinearMap.lsmul_apply, Pi.smul_apply, smul_eq_mul, flat]
      ring
    · funext c
      rw [over_apply]
      rfl
end

theorem group_weigh (l i : ℕ) : (S.weigh P l w).group i =
    ((S.group i).1, (S.group i).2.1, (S.group i).2.2 * w.getD (i / runIn (layout P.steps.val ρ) l % w.length) 0) := by
  simp only [Sided.group, Sided.weigh, List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  cases S.rows.groups[i]? <;> simp
theorem term_weigh (l x y : ℕ) : term (S.weigh P l w) x y = w.getD (x / runIn (layout P.steps.val ρ) l % w.length) 0 • term S x y := by
  have e : (S.weigh P l w).rows.groups.length = S.rows.groups.length := by simp [Sided.weigh]
  simp only [term, e, group_weigh, smul_ite, smul_zero, smul_smul, mul_comm]
theorem counts_weigh {k : ℕ} (l : ℕ) (hg : ∀ x ∈ S.rows.groups, x.1.count = k) : ∀ x ∈ (S.weigh P l w).rows.groups, x.1.count = k := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_mapIdx.1 hx
  exact hg S.rows.groups[i] (List.getElem_mem hi)

end Refine.LargeEngine.Folding
