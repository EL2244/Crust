import Refine.Frazil.Proof.Tables.Pure.Normal
/-! # Lists of wires and tables of values -/
namespace Refine.Frazil.Tables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil
open frazil.tables (Gates Value Terms Table)
variable {B : Type} [Inhabited B] (inst : core.marker.Copy B)

theorem low_test (x : U128) : x &&& 1#u128 = 1#u128 ↔ x.val.testBit 0 = true := by
  rw [← low_bit x (x &&& 1#u128) (by rw [UScalar.val_and]; rfl)]; simp
/-- One more item of a range under a filter. -/
theorem filter_step {α : Type} (p : ℕ → Bool) (g : ℕ → α) (s k : ℕ) (h : s ≤ k) :
    ((List.range' s (k + 1 - s)).filter p).map g = ((List.range' s (k - s)).filter p).map g ++ if p k then [g k] else [] := by
  rw [show k + 1 - s = k - s + 1 by omega, List.range'_concat, show s + 1 * (k - s) = k by omega, List.filter_append, List.map_append]
  cases e : p k <;> simp [e]
theorem filter_short {α : Type} (p : ℕ → Bool) (g : ℕ → α) (s n : ℕ) : (((List.range' s n).filter p).map g).length ≤ n := by
  simpa using List.length_filter_le p (List.range' s n)

@[step] theorem named_spec (all : Slice B) (x : U128) (h : all.val.length ≤ 128) : tables.named inst all x ⦃ r =>
    r.val = ((List.range' 1 (all.val.length - 1)).filter x.val.testBit).map (all.val[·]!) ⦄ := by
  have m := small_max
  unfold tables.named tables.named_loop
  refine span_loop stepsSize _ (fun k (o : alloc.vec.Vec B) => o.val = ((List.range' 1 (k - 1)).filter x.val.testBit).map (all.val[·]!))
    _ _ _ _ (by simp) ?_ ?_
  · intro i it it' o h1 hi en ho
    have h1 : 1 ≤ i.val := h1
    have hi : i.val < all.val.length := by simpa using hi
    have sh := filter_short x.val.testBit (all.val[·]!) 1 (i.val - 1)
    rw [← ho] at sh
    unfold tables.named_loop.body
    simp only [en, bind_tc_ok, lift]
    step as ⟨s, hs⟩
    have t := low_test s
    rw [hs, Nat.testBit_shiftRight, Nat.add_zero] at t
    split
    · rename_i b
      step as ⟨y, hy⟩
      step as ⟨o', ho'⟩
      exact .inl ⟨_, rfl, by rw [filter_step _ _ _ _ h1, if_pos (t.1 b), ho', ho, hy, getElem!_pos]⟩
    · rename_i b
      simp only [spec_ok]
      exact .inl ⟨_, rfl, by rw [filter_step _ _ _ _ h1, if_neg fun c => b (t.2 c), ho, List.append_nil]⟩
  · intro it it' o en ho
    unfold tables.named_loop.body
    simp only [en, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ho.trans ?_⟩
    rw [show max (1#usize).val all.len.val - 1 = all.val.length - 1 by simp; omega]
@[step] theorem changes_spec (forms : Slice U128) (zeros : Slice B) (a : Usize) (ha : a.val < 128)
    (hl : zeros.val.length + 1 ≤ forms.val.length) : tables.changes inst forms zeros a ⦃ r => r.val =
      ((List.range zeros.val.length).filter fun g => (forms.val[g]!).val.testBit a.val != (forms.val[g + 1]!).val.testBit a.val).map
        (zeros.val[·]!) ⦄ := by
  have m := forms.property
  unfold tables.changes tables.changes_loop
  generalize hp : (fun g => (forms.val[g]!).val.testBit a.val != (forms.val[g + 1]!).val.testBit a.val) = p
  refine index_loop _ (fun k (o : alloc.vec.Vec B) => o.val = ((List.range' 0 (k - 0)).filter p).map (zeros.val[·]!))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi en ho
    have hi : i.val < zeros.val.length := by simpa using hi
    have sh := filter_short p (zeros.val[·]!) 0 (i.val - 0)
    rw [← ho] at sh
    unfold tables.changes_loop.body
    simp only [nextOf] at en
    simp only [en, bind_tc_ok, lift]
    step as ⟨u, hu⟩
    step as ⟨j, hj⟩
    step as ⟨v, hv⟩
    step as ⟨s, hs⟩
    have t := low_test s
    have e : s.val.testBit 0 = p i.val := by
      rw [hs, Nat.testBit_shiftRight, Nat.add_zero, UScalar.val_xor, Nat.testBit_xor, ← hp, hu, hv]
      simp only [hj]
      rw [getElem!_pos forms.val i.val (by omega), getElem!_pos forms.val (i.val + 1) (by omega)]
    rw [e] at t
    split
    · rename_i b
      step as ⟨y, hy⟩
      step as ⟨o', ho'⟩
      exact ⟨_, rfl, by rw [filter_step _ _ _ _ (Nat.zero_le _), if_pos (t.1 b), ho', ho, hy, getElem!_pos]⟩
    · rename_i b
      simp only [spec_ok]
      exact ⟨_, rfl, by rw [filter_step _ _ _ _ (Nat.zero_le _), if_neg fun c => b (t.2 c), ho, List.append_nil]⟩
  · intro it it' o en ho
    unfold tables.changes_loop.body
    simp only [nextOf] at en
    simp only [en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa [List.range_eq_range'] using ho⟩

/-- The word y holds the values g j at the places under k, and zeros above. -/
def Holds (y : U128) (g : ℕ → Bool) (k : ℕ) : Prop := ∀ j, y.val.testBit j = (decide (j < k) && g j)
theorem Holds.zero (g : ℕ → Bool) : Holds 0#u128 g 0 := fun j => by simp
theorem Holds.put {y z : U128} {g : ℕ → Bool} {k x : ℕ} (h : Holds y g k) (hk : k < 128) (hz : z.val = (x &&& 1) <<< k % U128.size)
    (hx : x.testBit 0 = g k) : Holds (y ||| z) g (k + 1) := fun j => by
  rw [UScalar.val_or, Nat.testBit_or, h j, hz, placed _ _ _ hk, hx]
  by_cases c : j = k
  · simp [c]
  · simp [c, show j < k + 1 ↔ j < k by omega]

theorem form_of_spec (row : Slice U8) (n i : Usize) (hn : n.val ≤ 7) (hi : i.val ≤ 7) (hl : row.val.length = 2 ^ n.val) :
    tables.form_of row n i ⦃ r => ∀ a < 2 ^ n.val, r.val.testBit a = coeff (fun j => (row.val[j]!).val.testBit i.val) a ⦄ := by
  have p : 2 ^ n.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) hn
  unfold tables.form_of tables.form_of_loop
  refine spec_bind (index_loop _ (fun k (y : U128) => Holds y (fun j => (row.val[j]!).val.testBit i.val) k)
    (fun y => Holds y (fun j => (row.val[j]!).val.testBit i.val) row.val.length) _ _ _ (by simp) (Holds.zero _) ?_ ?_) ?_
  · intro j it it' y hj en hy
    have hj : j.val < row.val.length := by simpa using hj
    unfold tables.form_of_loop.body
    simp only [nextOf] at en
    simp only [en, bind_tc_ok, lift]
    step as ⟨u, hu⟩
    step as ⟨s, hs⟩
    step as ⟨z, hz⟩
    refine ⟨_, rfl, hy.put (x := s.val) (by omega) (by rw [hz]; congr 2) ?_⟩
    rw [hs, Nat.testBit_shiftRight, Nat.add_zero, hu, getElem!_pos]
  · intro it it' y en hy
    unfold tables.form_of_loop.body
    simp only [nextOf] at en
    simp only [en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa using hy⟩
  · intro y hy
    refine spec_mono (normal_spec y n hn) fun r hr a ha => (hr a ha).trans (coeff_congr fun j hj => ?_)
    rw [hy j, decide_eq_true (by omega), Bool.true_and]
/-- g << n. -/
theorem shl_eq (g n : Usize) (hn : n.val ≤ 7) (hg : g.val ≤ 65) : (g <<< n : Result Usize) ⦃ r => r.val = 2 ^ n.val * g.val ⦄ := by
  have p : g.val * 2 ^ n.val ≤ 65 * 2 ^ 7 := Nat.mul_le_mul hg (Nat.pow_le_pow_right (by norm_num) hn)
  have m := small_max
  have nb := System.Platform.le_numBits
  have : Usize.max < Usize.size := by scalar_tac
  step as ⟨o, ho⟩
  rw [ho, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), mul_comm]
@[step] theorem forms_of_spec (table : Slice U8) (count n i : Usize) (hn : n.val ≤ 7) (hi : i.val ≤ 7) (hc : count.val ≤ 65)
    (hl : table.val.length = 2 ^ n.val * count.val) : tables.forms_of table count n i ⦃ r => r.val.length = count.val ∧
      ∀ g < count.val, ∀ a < 2 ^ n.val,
        (r.val[g]!).val.testBit a = coeff (fun j => (nats table.val)[2 ^ n.val * g + j]!.testBit i.val) a ⦄ := by
  have m := small_max
  unfold tables.forms_of tables.forms_of_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U128) => o.val.length = k ∧ ∀ g < k, ∀ a < 2 ^ n.val,
    (o.val[g]!).val.testBit a = coeff (fun j => (nats table.val)[2 ^ n.val * g + j]!.testBit i.val) a) _ _ _ _ (by simp)
    ⟨by simp [alloc.vec.Vec.with_capacity], by simp⟩ ?_ ?_
  · rintro g it it' o hg en ⟨lo, ho⟩
    have le : 2 ^ n.val * (g.val + 1) ≤ 2 ^ n.val * count.val := Nat.mul_le_mul_left _ hg
    rw [Nat.mul_succ] at le
    have pp := Nat.two_pow_pos n.val
    unfold tables.forms_of_loop.body
    simp only [nextOf] at en
    simp only [en, bind_tc_ok]
    step with shl_eq g n hn (by omega) as ⟨u, hu⟩
    step as ⟨g1, h1⟩
    step with shl_eq g1 n hn (by omega) as ⟨v, hv⟩
    rw [h1, Nat.mul_succ] at hv
    step as ⟨s, hs, ls⟩
    step with form_of_spec s n i hn hi (by simp only [Slice.length] at ls; omega) as ⟨f, hf⟩
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, by simp [ho', lo], fun k hk a ha => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with c | rfl
    · rw [← ho k c a ha, ho']
      simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (lo ▸ c : k < o.val.length)]
    · have e : o'.val[g.val]! = f := by rw [ho', ← lo]; simp
      rw [e, hf a ha]
      refine coeff_congr fun j hj => ?_
      have : j < v.val - 2 ^ n.val * g.val := by omega
      have l2 : 2 ^ n.val * g.val + j < table.val.length := by omega
      simp [hs, List.slice, nats, List.getElem!_eq_getElem?_getD, List.getElem?_take, this, hu, List.getElem?_eq_getElem l2]
  · intro it it' o en ho
    unfold tables.forms_of_loop.body
    simp only [nextOf] at en
    simp only [en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, ho⟩
@[step] theorem thresholds_spec (T : Table) (i : Usize) (hi : i.val < 64) (h : T.cells.val.length ≤ 128) :
    tables.thresholds T i ⦃ r => ∀ j < T.cells.val.length, r.val.testBit j = (threshold T j).testBit i.val ⦄ := by
  unfold tables.thresholds tables.thresholds_loop
  refine index_loop _ (fun k (y : U128) => Holds y (fun j => (threshold T j).testBit i.val) k) _ _ _ _ (by simp) (Holds.zero _) ?_ ?_
  · intro j it it' y hj en hy
    have hj : j.val < T.cells.val.length := by simpa using hj
    unfold tables.thresholds_loop.body
    simp only [nextOf] at en
    simp only [en, bind_tc_ok, lift]
    step as ⟨u, w, hu⟩
    step as ⟨s, hs⟩
    step as ⟨z, hz⟩
    refine ⟨_, rfl, hy.put (x := s.val) (by omega) (by rw [hz]; congr 2) ?_⟩
    rw [hs, Nat.testBit_shiftRight, Nat.add_zero, threshold, getElem!_pos T.cells.val _ hj, ← hu]
  · intro it it' y en hy
    unfold tables.thresholds_loop.body
    simp only [nextOf] at en
    simp only [en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, fun j hj => by rw [hy j, decide_eq_true (by simpa using hj), Bool.true_and]⟩
@[step] theorem aliased_spec (T : Table) (φ : U128) (w : ℕ) (h : Fit T w) :
    tables.aliased T φ ⦃ r => ∀ j < 2 ^ w, r.val.testBit j = φ.val.testBit (other T j) ⦄ := by
  obtain ⟨l, -, w7⟩ := h.cells
  have p : 2 ^ w ≤ 2 ^ 7 := Nat.pow_le_pow_right (by norm_num) w7
  unfold tables.aliased tables.aliased_loop
  refine index_loop _ (fun k (y : U128) => Holds y (fun j => φ.val.testBit (other T j)) k) _ _ _ _ (by simp) (Holds.zero _) ?_ ?_
  · intro j it it' y hj en hy
    have hj : j.val < T.cells.val.length := by simpa using hj
    have o := h.others j.val (by omega)
    unfold tables.aliased_loop.body
    simp only [nextOf] at en
    simp only [en, bind_tc_ok, lift]
    step as ⟨u, x, hu⟩
    have ex : other T j.val = x.val := by rw [other, getElem!_pos T.cells.val _ hj, ← hu]
    step as ⟨s, hs⟩
    step as ⟨z, hz⟩
    refine ⟨_, rfl, hy.put (x := s.val) (by omega) (by rw [hz]; congr 2) ?_⟩
    rw [hs, Nat.testBit_shiftRight, Nat.add_zero, ex]
  · intro it it' y en hy
    unfold tables.aliased_loop.body
    simp only [nextOf] at en
    simp only [en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, fun j hj => by rw [hy j, decide_eq_true (by simpa [l] using hj), Bool.true_and]⟩

end Refine.Frazil.Tables.Proof
