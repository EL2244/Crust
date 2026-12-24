import Refine.SeedEngine.Proof.Program.Simple
/-! # Sources in all slots, sums, zeros and notes -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {c : Program} {n : ℕ}

theorem max_eq' : core.num.U32.MAX = set (2 ^ 32 - 1) := set_eq (by simp [core.num.U32.MAX, U32.rMax])
theorem everywhere_as (W : Words64) (h : Sound c n) {ring : Ring} (hr : RingOk ring) (count : Usize) (hk : count.val ≤ room ring count.val)
    (hc : n + 16 * (room ring count.val + 1) < 2 ^ 31) : Program.everywhere c .Source ring count =
      ok (Prod.map vec id (inSlotsAs c ring count (unitOf ring) false c.plan.terms.slots.val)) := by
  have hs := h.slots_le
  unfold Program.everywhere Program.everywhere_loop
  refine eq_ok (index_loop _ (fun k (x : Program × alloc.vec.Vec Wire) => x = ((inSlotsAs c ring count (unitOf ring) false k).2,
    vec (inSlotsAs c ring count (unitOf ring) false k).1)) _ _ _ _ (by simp) (Prod.ext rfl (new_eq _)) ?_ ?_)
  · rintro i it it' _ hi e rfl
    have hm : i.val * (room ring count.val + 1) ≤ 16 * (room ring count.val + 1) := Nat.mul_le_mul_right _ (by omega)
    obtain ⟨a, -, -, l⟩ := h.inSlotsAs hr count (unitOf_ok ring) false i.val hk hi.le (by omega)
    have ll : (inSlotsAs c ring count (unitOf ring) false i.val).1.length = i.val := by rw [l]; simp
    have lv := vec_val (l := (inSlotsAs c ring count (unitOf ring) false i.val).1) (by omega)
    simp only [Program.everywhere_loop.body, e, bind_tc_ok, unc, len_eq, apart_eq W a _ hr count _ _ (by omega),
      push_eq _ _ (show (vec (inSlotsAs c ring count (unitOf ring) false i.val).1).val.length + 1 < _ by rw [lv]; omega), inSlotsAs_succ,
      word_of_val, snoc, lv]
    by_cases p : 0 < i.val
    · rw [if_pos (by simpa using p), if_pos p]; exact of_eq rfl ⟨_, rfl, rfl⟩
    · rw [if_neg (by simpa using p), if_neg p]; exact of_eq rfl ⟨_, rfl, rfl⟩
  · rintro it it' _ e rfl
    simp only [Program.everywhere_loop.body, e, bind_tc_ok, unc]
    exact of_eq rfl ⟨_, rfl, rfl⟩
theorem everywhere_eq (W : Words64) (h : Sound c n) (count : Usize) (hc : n + 16 * (4 * count.val + 1) < 2 ^ 31) :
    Program.source_in_all_slots c count = ok (sourceInAll count c) := everywhere_as W h ok_k count (by show _ ≤ 4 * _; omega) hc
theorem sumOf_code (h : Sound c n) (l : Slice Wire) (b : Bool) (hl : l.val ≠ []) (hw : ∀ x ∈ l.val, x.val < c.plan.nodes.val.length) :
    Program.sum_of c l b = ok (let count := (wire c l.val[0]!).count
      newNode .Bit count (word (most (l.val.map fun x => (wire c x).ready.val))) (l.val.foldl (fun k x => k &&& (wire c x).known) (set (2 ^ 32 - 1)))
        (.Sum (vec l.val) b) (need c (∀ x ∈ l.val, IsBits c x count))) := by
  have h0 : 0 < l.val.length := List.length_pos_iff.2 hl
  have hat : ∀ i < l.val.length, (l.val[i]!).val < c.plan.nodes.val.length := fun i hi => hw _ (by rw [getElem!_pos l.val i hi]; simp)
  have loop : Program.sum_of_loop ⟨0#usize, l.len⟩ c l (wire c l.val[0]!).count 0#usize core.num.U32.MAX =
      ok (need c (∀ x ∈ l.val, IsBits c x (wire c l.val[0]!).count), word (most (l.val.map fun x => (wire c x).ready.val)),
        l.val.foldl (fun k x => k &&& (wire c x).known) (set (2 ^ 32 - 1))) := by
    unfold Program.sum_of_loop
    refine eq_ok (index_loop _ (fun k (x : Program × Usize × U32) => x = (need c (∀ x ∈ l.val.take k, IsBits c x (wire c l.val[0]!).count),
      word (most ((l.val.take k).map fun x => (wire c x).ready.val)), (l.val.take k).foldl (fun k x => k &&& (wire c x).known) (set (2 ^ 32 - 1))))
      _ _ _ _ (by simp) ?_ ?_ ?_)
    · exact Prod.ext (need_true c (by simp)).symm (Prod.ext (word_eq rfl) max_eq')
    · rintro i it it' _ hi e rfl
      have hi : i.val < l.val.length := by simpa using hi
      have hm : most ((l.val.take i.val).map fun x => (wire c x).ready.val) < 2 ^ 32 := by
        refine (most_le (n := n) fun y hy => ?_).trans_lt (by have := h.small; omega)
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        exact (h.wire (hw x (List.mem_of_mem_take hx))).2.2.1
      simp only [Program.sum_of_loop.body, e, bind_tc_ok, unc, sidx l i hi, bits_need _ (hat _ hi), here_need h _ (hat _ hi),
        ready_need _ (hat _ hi), larger_eq, need_plan, nodeAt c _ (hat _ hi), lift, word_val hm]
      refine of_eq rfl ⟨_, rfl, ?_⟩
      rw [List.take_add_one, List.getElem?_eq_getElem hi, getElem!_pos l.val i.val hi]
      refine Prod.ext (need_congr _ ?_) (Prod.ext ?_ ?_)
      · simp only [Option.toList_some, List.forall_mem_append, List.forall_mem_singleton, IsBits]; tauto
      · simp only [Option.toList_some, List.map_append, most_append, List.map_cons, List.map_nil, most_cons, most_nil, max_zero]
      · simp only [Option.toList_some, List.foldl_append, List.foldl_cons, List.foldl_nil]
    · rintro it it' _ e rfl
      simp only [Program.sum_of_loop.body, e, bind_tc_ok, unc]
      exact of_eq rfl ⟨_, rfl, by simp⟩
  have tv : alloc.slice.Slice.to_vec Wire.Insts.CoreCloneClone l = ok (vec l.val) :=
    eq_ok (spec_mono (toVec_spec _ wireClone_eq l) fun _ e => vec_eq e)
  unfold Program.sum_of
  simp only [sidx l 0#usize h0, bind_tc_ok, show (0#usize).val = 0 from rfl, count_at c _ (hat 0 h0), loop, unc, tv, node_need h _ ok_bit]
theorem zeros_code (h : Sound c n) (count : Usize) :
    Program.zeros c count = ok (newNode .Bit count 0#usize (set (2 ^ 32 - 1)) .Zero c) := by
  unfold Program.zeros
  rw [node_eq' h.modes.1 ok_bit (by have := (Sound.lens h).1; omega), max_eq']
theorem note_code (h : Sound c n) (j count round : Usize) :
    Program.note c j count round = ok (told (bare round (.Note j) .Residue count (one j)) (need c (j.val < 32))) := by
  unfold Program.note Program.noted
  simp only [need_eq, bind_tc_ok, mod32, shl_eq]
  rw [need_congr c (q := j.val < 32) (by simp)]
  exact told_code (h.need _) round _ .Residue count _ fun a u c => ok ((a, u), c)

end Refine.SeedEngine.Batch.Build.Code
