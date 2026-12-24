import Refine.SeedEngineFirm.Proof.Slots.Lines
/-! # The room of the claims -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Slots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Field R T} {P : Plan} {t : Test} {s : store.Store} {x : Mem}

/-- The cells that the products and stars, and the dots, of the first k lines take. -/
def spent (P : Plan) (t : Test) (k : ℕ) : ℕ := ((List.range k).map fun j =>
  (line P (order t)[j]!).count.val * (line P (order t)[j]!).form.products.val.length + starLanes P (order t)[j]!).sum
def dotted (P : Plan) (t : Test) (k : ℕ) : ℕ := ((List.range k).map fun j => Check.joined P (order t)[j]!).sum
theorem spent_succ (k : ℕ) : spent P t (k + 1) = spent P t k +
    ((line P (order t)[k]!).count.val * (line P (order t)[k]!).form.products.val.length + starLanes P (order t)[k]!) := by
  simp [spent, List.range_succ]
theorem dotted_succ (k : ℕ) : dotted P t (k + 1) = dotted P t k + Check.joined P (order t)[k]! := by simp [dotted, List.range_succ]
theorem spent_lt (ht : TestOk C P t) {k j : ℕ} (hk : k ≤ (order t).length) (hj : j ≤ (order t).length) : spent P t k + dotted P t j < cap := by
  refine lt_of_le_of_lt ((add_le_add (sum_range_le _ hk) (sum_range_le _ hj)).trans ?_) ht.size
  rw [← map_order, ← List.sum_map_add]
  exact List.sum_le_sum fun i _ => by simp only [Nat.mul_succ]; omega
theorem take_range {α : Type} (f : ℕ → α) {a n k : ℕ} (h : k < n) :
    ((List.range' a n).map f).take (k + 1) = ((List.range' a n).map f).take k ++ [f (a + k)] := by
  rw [List.take_succ_eq_append_getElem (by simpa using h)]; simp
theorem filter_succ {α : Type} (f : ℕ → α) (p : α → Bool) {a n k : ℕ} (h : k < n) : (((List.range' a n).map f).take (k + 1)).filter p =
    (((List.range' a n).map f).take k).filter p ++ if p (f (a + k)) then [f (a + k)] else [] := by
  rw [take_range f h, List.filter_append, List.filter_singleton, cond_eq_ite]
theorem sum_succ {α : Type} (f : ℕ → α) (g : α → R) {a n k : ℕ} (h : k < n) :
    ((((List.range' a n).map f).take (k + 1)).map g).sum = ((((List.range' a n).map f).take k).map g).sum + g (f (a + k)) := by
  rw [take_range f h, List.map_append, List.sum_append]; simp
variable {B : check.Big T}

theorem joined_spec (W : Words64) {i} (h : LineOk P (line P i)) : Line.joined (line P i) ⦃ m => m.val = Check.joined P i ⦄ := by
  have := umax W
  unfold Line.joined Check.joined
  cases c : (line P i).dot with
  | none => simp
  | some d =>
    have a := (h.2.1 d c).1.2.1.sizes
    have := Nat.mul_le_mul a.2.2.2.2 a.1.2
    exact spec_mono (Usize.mul_spec (by omega)) fun _ h => h
theorem slot_spec (ht : TestOk C P t) {i} (m : i ∈ order t) : (core.option.Option.unwrap_or (line P i).slot 0#usize).val = (line P i).slot.elim 0 (·.val) ∧
    (line P i).slot.elim 0 (·.val) < P.terms.slots.val := by
  obtain ⟨-, -, -, k⟩ := ht.lines i m
  cases e : (line P i).slot with
  | none => exact ⟨rfl, ht.plan.1.2.2.2.2.1⟩
  | some a => rw [e] at k; exact ⟨rfl, k.1⟩
theorem room_spec (W : Words64) (ht : TestOk C P t) (stars : Bool) :
    check.slots.room P t P.terms.slots stars ⦃ r => r.val.length = P.terms.slots.val ⦄ := by
  have um := umax W
  have hc := cap_eq
  have bump : ∀ (r : alloc.vec.Vec Usize) (i a : Usize) n, i.val < r.val.length → (∀ b ∈ r.val, b.val ≤ n) → n + a.val < 2 ^ 40 →
      r.index_mut_usize i ⦃ p => (p.1 + a) ⦃ d => (p.2 d).val.length = r.val.length ∧ ∀ e ∈ (p.2 d).val, e.val ≤ n + a.val ⦄ ⦄ := fun r i a n hi h hn => by
    refine spec_mono (alloc.vec.Vec.index_mut_usize_spec r i hi) ?_
    rintro ⟨b, back⟩ ⟨eb, e⟩
    have := h b (eb ▸ List.getElem_mem hi)
    step as ⟨d, ed⟩
    refine ⟨by simp [e], fun y m => ?_⟩
    rcases List.mem_or_eq_of_mem_set (by simpa [e] using m) with m | rfl
    exacts [(h y m).trans (Nat.le_add_right ..), by omega]
  unfold check.slots.room check.slots.room_loop0 check.slots.room_loop1
  refine spec_bind (fromElem_spec _ _ rfl _) fun r er => ?_
  refine spec_bind (index_loop _ (fun k (p : Bool × alloc.vec.Vec Usize) => p.2.val.length = P.terms.slots.val ∧
    ∀ b ∈ p.2.val, b.val ≤ 1 + spent P t k + dotted P t k) (fun p => p.1 = P ∧ p.2.val.length = P.terms.slots.val ∧
    ∀ b ∈ p.2.val, b.val ≤ 1 + spent P t t.small.val.length + dotted P t t.small.val.length) _ _ _ (by simp)
    ⟨by simp [er], fun b m => by rw [er] at m; rw [List.eq_of_mem_replicate m]; exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)⟩ ?_ ?_) ?_
  · rintro k it it' ⟨st, v⟩ hk e ⟨lv, hv⟩
    dsimp only at lv hv
    have hk : k.val < t.small.val.length := by simpa using hk
    have ko : k.val < (order t).length := by rw [order_length]; omega
    have m := order_mem ko
    have b := spent_lt ht (show k.val + 1 ≤ _ from ko) (show k.val + 1 ≤ _ from ko)
    obtain ⟨s1, s2⟩ := slot_spec ht m
    rw [spent_succ, dotted_succ] at b ⊢
    simp only [check.slots.room_loop0.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    have ea' : a.val = (order t)[k.val]! := by rw [order_small hk, ea]
    step with line_at a (ea' ▸ (ht.small _ (small_mem hk)).1) as ⟨l, el⟩
    rw [ea'] at el
    subst el
    refine spec_bind (joined_spec W (ht.lines _ m)) fun j ej => ?_
    simp only [lift, bind_tc_ok, alloc.vec.Vec.index_mut_slice_index]
    refine spec_bind (bump v _ j _ (by omega) hv (by omega)) fun ⟨_, back⟩ h => spec_bind h fun d ⟨ld, hd⟩ => ?_
    have keep : (back d).val.length = P.terms.slots.val ∧ ∀ b ∈ (back d).val, b.val ≤ 1 + (spent P t k.val + ((line P (order t)[k.val]!).count.val *
      (line P (order t)[k.val]!).form.products.val.length + starLanes P (order t)[k.val]!)) + (dotted P t k.val + Check.joined P (order t)[k.val]!) :=
      ⟨ld.trans lv, fun b m => (hd b m).trans (by omega)⟩
    cases es : (line P (order t)[k.val]!).form.star with
    | none => exact (spec_ok _).2 ⟨_, rfl, keep⟩
    | some p =>
      dsimp only
      split
      swap; · exact (spec_ok _).2 ⟨_, rfl, keep⟩
      have ws : p.2.val < P.nodes.val.length := by
        obtain ⟨-, -, -, k⟩ := ht.lines _ m
        obtain ⟨a, ea⟩ := Option.ne_none_iff_exists'.1 (ht.small _ (small_mem hk)).2.2
        rw [ea] at k
        exact (k.2.1.1 p es).choose_spec.1.1
      have sl : starLanes P (order t)[k.val]! = (node P p.2.val).count.val := by rw [starLanes, es]; rfl
      refine spec_bind (count_spec P p.2 ws) fun n en => spec_bind (bump (back d) _ n _ (by omega) hd (by rw [en]; omega)) fun ⟨_, back'⟩ h => ?_
      exact spec_bind h fun d' ⟨ld', hd'⟩ => (spec_ok _).2 ⟨_, rfl, ld'.trans (ld.trans lv), fun b m => (hd' b m).trans (by rw [en]; omega)⟩
  · rintro it it' ⟨st, v⟩ e hv
    simp only [check.slots.room_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa using hv⟩
  rintro ⟨Q, v⟩ ⟨eQ, hv⟩
  obtain rfl : P = Q := eQ.symm
  refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => v.val.length = P.terms.slots.val ∧
    ∀ b ∈ v.val, b.val ≤ 1 + spent P t (t.small.val.length + k) + dotted P t t.small.val.length) _ _ _ _ (by simp) hv ?_ ?_
  · rintro k it it' v hk e ⟨lv, hv⟩
    have hk : k.val < t.whole.val.length := by simpa using hk
    have ko : t.small.val.length + k.val < (order t).length := by rw [order_length]; omega
    have b := spent_lt ht (show t.small.val.length + k.val + 1 ≤ _ from ko) (show t.small.val.length ≤ _ by omega)
    obtain ⟨s1, s2⟩ := slot_spec ht (order_mem ko)
    rw [← add_assoc]
    rw [spent_succ] at b ⊢
    simp only [check.slots.room_loop1.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    have ea' : a.val = (order t)[t.small.val.length + k.val]! := by rw [order_whole hk, ea]
    step with line_at a (ea' ▸ (ht.whole _ (whole_mem hk)).1) as ⟨l, el⟩
    rw [ea'] at el
    subst el
    refine spec_bind (mul_ok W _ _ (by rw [vec_len_val]; omega)) fun j ej => ?_
    simp only [lift, bind_tc_ok, vec_len_val, alloc.vec.Vec.index_mut_slice_index] at ej ⊢
    refine spec_bind (bump v _ j _ (by omega) hv (by omega)) fun ⟨_, back⟩ h => spec_bind h fun d ⟨ld, hd⟩ => ?_
    exact (spec_ok _).2 ⟨_, rfl, ld.trans lv, fun b m => (hd b m).trans (by omega)⟩
  · rintro it it' v e hv
    simp only [check.slots.room_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv.1⟩
theorem empty_spec (L : Laws C P B) (ht : TestOk C P t) (room : Slice Usize) (h : room.val.length = P.terms.slots.val) :
    check.slots.empty B room ⦃ r => Each C P t r.val (fun _ => []) (fun _ => []) (fun _ => []) (fun _ => 0) 0 ⦄ := by
  obtain ⟨z, hz, zero⟩ := L.whole.zero
  have : P.terms.slots.val ≤ 31 := by obtain ⟨_, _, _, _, _, _, _⟩ := ht.plan.1; omega
  unfold check.slots.empty check.slots.empty_loop
  refine spec_mono (SeedEngineFirm.Proof.list_loop _ (fun _ => ()) (fun _ => ()) (Part C P t · [] [] [] 0 0) _ _ rfl ?_ ?_) fun r hr =>
    ⟨by simpa [h] using congrArg List.length hr.1, fun k hk => hr.2 _ (List.getElem_mem hk)⟩
  · intro k it it' u hk e lu
    simp only [check.slots.empty_loop.body, e, bind_tc_ok, hz]
    step
    step
    step as ⟨u', eu⟩
    exact ⟨u', _, rfl, eu, ⟨are_nil, are_nil, zero⟩, ⟨rfl, rfl, rfl, le_rfl⟩, ⟨⟨by simp, rfl⟩, by simp, fun _ => ⟨rfl, rfl⟩⟩, by simp [upto], by simp⟩
  · intro it it' u e
    simp [check.slots.empty_loop.body, e]

end Refine.SeedEngineFirm.Slots
