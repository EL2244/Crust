import Refine.SeedEngine.Proof.Primes.Groups
/-! # The products of blocks of groups modulo P -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Words.Primes
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof.Residue Refine.SeedEngine.Batch.Check.Proof
open Refine.SeedEngine.Batch.Check (upto blend)
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)

theorem tail_mut {T : Type} (v : alloc.vec.Vec T) (a : Usize) (ha : a.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice T) v ⟨a⟩ ⦃ s back => s.val = v.val.drop a.val ∧
      ∀ s' : Slice T, s'.val.length = v.val.length - a.val → (back s').val = v.val.take a.val ++ s'.val ⦄ := by
  unfold alloc.vec.Vec.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨a⟩ v.slice ha) ?_
  rintro ⟨s, back⟩ ⟨e, -, eb⟩
  refine (spec_ok _).2 ⟨e, fun s' ls => ?_⟩
  have : (⟨back s'⟩ : alloc.vec.Vec T).val = v.val.setSlice! a.val s'.val := eb s'
  have m : min s'.val.length (v.val.length - a.val) = s'.val.length := by omega
  rw [this]
  simp only [List.setSlice!, m, List.take_length]
  rw [List.drop_of_length_le (by omega), List.append_nil]

/-- The words l are n elements, and element j is y j. -/
def Cells (l : List prime.Six) (n : ℕ) (y : ℕ → Six) : Prop := l.length = n ∧ RedSix l ∧ ∀ j < n, (elsSix l).getD j 0 = y j
theorem add_entry_spec (sums y : Slice prime.Six) (x w : prime.Six) {n : ℕ} {S : ℕ → Six} {z} (hs : Cells sums.val n S)
    (hy : RedSix y.val) (hl : y.val.length ≤ n) (hx : RedP x.val) (hw : IsSix w z) : check.primes.add_entry sums x y w ⦃ r =>
      Cells r.val n fun j => S j + if j < y.val.length then
        (∑ a ∈ range 6, inSix (resP x.val[a]!) * inSix (resP (y.val[j]!).val[a]!) * genS ^ a) * z else 0 ⦄ := by
  unfold check.primes.add_entry check.primes.add_entry_loop
  refine index_loop _ (fun k (r : Slice prime.Six) => Cells r.val n fun j => S j + if j < k then
    (∑ a ∈ range 6, inSix (resP x.val[a]!) * inSix (resP (y.val[j]!).val[a]!) * genS ^ a) * z else 0) _ _ _ _ (by simp)
    (by simpa using hs) ?_ ?_
  · rintro i it it' r hi e ⟨l1, r1, h1⟩
    have hi : i.val < y.val.length := by simpa using hi
    simp only [check.primes.add_entry_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_is (sixes_self r1) i (by omega)) fun u hu => spec_bind (slice_at_spec y i hi) fun v ev => ?_
    have rv : RedP v.val := by rw [ev, getElem!_pos y.val _ hi]; exact hy _ (List.getElem_mem hi)
    refine spec_bind (products_spec x v hx rv) fun p hp => spec_bind (timesSix p w hp hw) fun q hq => spec_bind (plusSix u q hu hq) fun o ho => ?_
    refine spec_bind (Slice.update_spec r i o (by show _ < r.val.length; omega)) fun r' er => ?_
    have := (sixes_self r1).set (c := o) ho i.val
    refine (spec_ok _).2 ⟨_, rfl, by simpa [er] using l1, by rw [er, Slice.set_val_eq]; exact this.1, fun j hj => ?_⟩
    rw [er, Slice.set_val_eq, elsSix, this.2, getD_set]
    split <;> rename_i c
    · obtain ⟨rfl, -⟩ := c
      rw [h1 _ hj, ev]; simp
    · have : i.val ≠ j := fun e => c ⟨e, by simp [elsSix]; omega⟩
      rw [h1 j hj]
      exact congrArg _ (if_congr (by omega) rfl rfl)
  · rintro it it' r e h
    simp only [check.primes.add_entry_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

variable {s : store.Store} {g : check.Groups prime.Six}
/-- The product of the groups at place i of block m on the left and block n on the right. -/
def prodAt (s : store.Store) (g : check.Groups prime.Six) (m n i : ℕ) : Six := ∑ a ∈ range 6,
  (leftP s g).getD (6 * (m * g.size.val + i) + a) 0 * (rightP s g).getD (6 * (n * g.size.val + i) + a) 0
section
variable (h : GroupsP s g) {i here : Usize} (h8 : here.val ≤ 8) (hh : ∀ m, m < here.val ↔ m * g.size.val + i.val < g.entries.val.length)
include h h8 hh
theorem rights_spec (y : Array prime.Six 8#usize) :
    prime.Six.Insts.Seed_engineCheckBig.cross_loop0_loop0 ⟨0#usize, here⟩ s g.entries g.size y i ⦃ r => ∀ n < here.val, RedP (r.val[n]!).val ∧
      ∀ a < 6, inSix (resP (r.val[n]!).val[a]!) = (rightP s g).getD (6 * (n * g.size.val + i.val) + a) 0 ⦄ := by
  unfold prime.Six.Insts.Seed_engineCheckBig.cross_loop0_loop0
  refine spec_mono (fill_loop _ (fun n (v : prime.Six) => RedP v.val ∧
    ∀ a < 6, inSix (resP v.val[a]!) = (rightP s g).getD (6 * (n * g.size.val + i.val) + a) 0) _ _ y (by simp) h8 ?_ ?_)
    fun r hr n hn => hr.1 n (by simp) hn
  · intro m it it' z _ hm e _ _
    simp only [prime.Six.Insts.Seed_engineCheckBig.cross_loop0_loop0.body, e, bind_tc_ok]
    refine entry_at h m i ((hh _).1 hm) fun en he => spec_bind he.right fun v hv => ?_
    exact spec_bind (Array.update_spec z m v (by simp; omega)) fun _ e => (spec_ok _).2 ⟨v, hv, by rw [e]⟩
  · intro it it' z e
    simp [prime.Six.Insts.Seed_engineCheckBig.cross_loop0_loop0.body, e]
theorem column_spec (out : alloc.vec.Vec prime.Six) (y : Array prime.Six 8#usize) {S : ℕ → Six} (ho : Cells out.val 64 S)
    (hy : ∀ n < here.val, RedP (y.val[n]!).val ∧
      ∀ a < 6, inSix (resP (y.val[n]!).val[a]!) = (rightP s g).getD (6 * (n * g.size.val + i.val) + a) 0) :
    prime.Six.Insts.Seed_engineCheckBig.cross_loop0_loop1 ⟨0#usize, here⟩ s g.entries g.weights g.size out y i here ⦃ r =>
      Cells r.val 64 fun j => S j + prodAt s g (j / 8) (j % 8) i.val ⦄ := by
  have := @usize_big
  have ly : y.val.length = 8 := y.property
  have past : ∀ m, ¬ m < here.val → g.entries.val.length ≤ m * g.size.val + i.val := fun m hm => by have := (hh m).not.1 hm; omega
  unfold prime.Six.Insts.Seed_engineCheckBig.cross_loop0_loop1
  refine index_loop _ (fun k (r : alloc.vec.Vec prime.Six) => Cells r.val 64 fun j => S j + if j / 8 < k then prodAt s g (j / 8) (j % 8) i.val else 0)
    _ _ _ _ (by simp) (by simpa using ho) ?_ ?_
  · rintro m it it' r hm e ⟨l1, r1, h1⟩
    simp only [prime.Six.Insts.Seed_engineCheckBig.cross_loop0_loop1.body, e, bind_tc_ok]
    refine entry_at h m i ((hh _).1 hm) fun en he => ?_
    step as ⟨a, ea⟩
    refine spec_bind (tail_mut r a (by omega)) ?_
    rintro ⟨t, back⟩ ⟨et, hb⟩
    refine spec_bind he.left fun u hu => spec_bind (Pₘ := fun v : Slice prime.Six => v.val = y.val.take here.val) ?_ fun v ev => ?_
    · exact spec_mono (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec ⟨here⟩ y.to_slice (by simp; omega))
        fun u hu => by simpa [List.slice] using hu.1
    have lv : v.val.length = here.val := by rw [ev, List.length_take]; omega
    have gv : ∀ n < here.val, v.val[n]! = y.val[n]! := fun n hn => by rw [ev]; simp [List.getElem!_eq_getElem?_getD, hn]
    refine spec_bind (vec_is (sixes_self h.weights) en.weight he.weight) fun w hw => ?_
    refine spec_bind (add_entry_spec t v u w (n := 64 - a.val) (S := fun j => (elsSix r.val).getD (a.val + j) 0)
      ⟨by rw [et, List.length_drop, l1], fun z hz => r1 z (List.mem_of_mem_drop (et ▸ hz)), fun j _ => by rw [et, elsSix, List.map_drop, getD_drop]; rfl⟩
      (fun z hz => ?_) (by omega) hu.1 hw) fun t' ⟨l2, r2, h2⟩ => ?_
    · obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hz
      rw [← getElem!_pos v.val n hn, gv n (by omega)]
      exact (hy n (by omega)).1
    have eb := hb t' (by omega)
    refine (spec_ok _).2 ⟨_, rfl, by rw [eb, List.length_append, List.length_take]; omega, fun z hz => ?_, fun j hj => ?_⟩
    · rcases List.mem_append.1 (eb ▸ hz) with c | c
      exacts [r1 z (List.mem_of_mem_take c), r2 z c]
    have la : ((r.val.take a.val).map elSix).length = a.val := by rw [List.length_map, List.length_take]; omega
    dsimp only
    rw [eb, elsSix, List.map_append]
    by_cases c : j < a.val
    · rw [List.getD_append _ _ _ _ (by omega), List.map_take, getD_take, if_pos c]
      exact (h1 j hj).trans (congrArg _ (if_congr (by omega) rfl rfl))
    · rw [List.getD_append_right _ _ _ _ (by omega), la]
      refine (h2 _ (by omega)).trans ?_
      dsimp only
      rw [show a.val + (j - a.val) = j by omega, h1 j hj, lv]
      dsimp only
      rw [if_neg (show ¬ j / 8 < m.val by omega), add_zero]
      congr 1
      by_cases c' : j / 8 = m.val
      · rw [if_pos (show j / 8 < m.val + 1 by omega), c', show j - a.val = j % 8 by omega, prodAt]
        split <;> rename_i d
        · rw [sum_mul]
          refine sum_congr rfl fun b hb => ?_
          rw [gv _ d, (hy _ d).2 b (mem_range.1 hb), ← hu.2 b (mem_range.1 hb)]; ring
        · exact (sum_eq_zero fun b hb => by rw [right_past (mem_range.1 hb) (past _ d), mul_zero]).symm
      · rw [if_neg (by omega), if_neg (by omega)]
  · rintro it it' r e ⟨l1, r1, h1⟩
    simp only [prime.Six.Insts.Seed_engineCheckBig.cross_loop0_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, l1, r1, fun j hj => (h1 j hj).trans (congrArg _ ?_)⟩
    split <;> rename_i d
    · rfl
    · exact (sum_eq_zero fun b hb => by rw [left_past (mem_range.1 hb) (past _ d), zero_mul]).symm
end

theorem cross_spec (h : GroupsP s g) (P : Plan) : prime.Six.Insts.Seed_engineCheckBig.cross P s g ⦃ r =>
    Grown [] r.val ((List.range 64).map fun c => ∑ k ∈ range (6 * g.size.val),
      (leftP s g).getD (c / 8 * (6 * g.size.val) + k) 0 * (rightP s g).getD (c % 8 * (6 * g.size.val) + k) 0) ⦄ := by
  unfold prime.Six.Insts.Seed_engineCheckBig.cross
  simp only [defaultSix_eq, bind_tc_ok]
  refine spec_bind (fromElem_spec _ _ rfl _) fun out ho => spec_bind (Pₘ := fun t => Cells t.1.val 64 fun j =>
    ∑ i ∈ range g.size.val, prodAt s g (j / 8) (j % 8) i) ?_ ?_
  · unfold prime.Six.Insts.Seed_engineCheckBig.cross_loop0
    have z := are_replicate (good := fun a : prime.Six => RedP a.val) (el := elSix) isSix_zero 64
    have start : Cells out.val 64 fun _ => 0 := by
      rw [ho, show (64#usize).val = 64 from rfl]
      exact ⟨by simp, z.1, fun j hj => by rw [elsSix, z.2, List.getD_replicate _ hj]⟩
    refine index_loop _ (fun k (t : alloc.vec.Vec prime.Six × Array prime.Six 8#usize) => Cells t.1.val 64 fun j =>
      ∑ i ∈ range k, prodAt s g (j / 8) (j % 8) i) _ _ _ _ (by simp) (by simpa using start) ?_ ?_
    · rintro i it it' ⟨o, y⟩ hi e ho
      simp only [prime.Six.Insts.Seed_engineCheckBig.cross_loop0.body, e, bind_tc_ok, sum_range_succ]
      refine here_spec h i hi fun here h1 h2 => spec_bind (rights_spec h h1 h2 y) fun y' hy => ?_
      exact spec_bind (column_spec h h1 h2 o y' ho hy) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ho'⟩
    · rintro it it' ⟨o, y⟩ e ho
      simp only [prime.Six.Insts.Seed_engineCheckBig.cross_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, ho⟩
  · rintro ⟨o, y⟩ ⟨l1, r1, h1⟩
    refine spec_bind (wipe_sixes y) fun _ _ => (spec_ok _).2 (grown_nil ⟨r1, ext_getD (by simpa using l1) fun j hj => ?_⟩)
    have hj : j < 64 := by rw [List.length_map] at hj; exact l1 ▸ hj
    rw [getD_range_map, if_pos hj, Nat.mul_comm 6, SeedEngine.Proof.Check.sum_blocks]
    refine (h1 j hj).trans (sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_)
    congr 2 <;> ring

end Refine.SeedEngine.Batch.Words.Primes
