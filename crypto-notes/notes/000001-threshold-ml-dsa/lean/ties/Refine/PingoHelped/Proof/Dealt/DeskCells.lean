import Refine.PingoHelped.Proof.Dealt.DeskBase
/-! # Commitments at the coordinator -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open glaze_helped.dealt.coordinator
open List (range)
variable {G : Group} {co : Coordinator} {D : Desk}

/-- Cell x of a reply to Commit. -/
def cellAt (w : ℕ) (r : Bytes) (x : ℕ) : ℕ := number (r.drop 64) / 2 ^ (w * x) % 2 ^ w

theorem cells_read (w : ℕ) (r : Bytes) (n : ℕ) (h : r.length = 64 + 192 * w * n) :
    getBits (.replicate (n * 1536) w) (r.drop 64) = some ((range (n * 1536)).map (cellAt w r)) := by
  have l : (r.drop 64).length = 192 * w * n := by simp [h]
  have := number_lt (r.drop 64)
  rw [l, pow256] at this
  have e : n * 1536 * w = 8 * (192 * w * n) := by ring
  rw [getBits, if_pos ⟨by simp [l, e]; omega, by simpa [e] using this⟩, List.length_replicate]
  refine congrArg some (List.map_congr_left fun i hi => ?_)
  have hi := List.mem_range.1 hi
  rw [replicate_get _ _ _ hi, List.take_replicate, min_eq_left hi.le, cellAt]; simp [mul_comm]

theorem add_one (w : U32) (hw : w.val ≤ 11) (s : Slice U32) (c : alloc.vec.Vec U32) (f g : ℕ → ℕ) (hs : nats s.val = (range s.length).map fun x => f x % 2 ^ w.val)
    (hc : nats c.val = (range s.length).map fun x => g x % 2 ^ w.val) : add_cells_loop0_loop0 ⟨0#usize, s.len⟩ w s c ⦃ r =>
      nats r.val = (range s.length).map fun x => (f x + g x % 2 ^ w.val) % 2 ^ w.val ⦄ := by
  have lc : c.val.length = s.val.length := by simpa using congrArg List.length hc
  have top : 2 ^ w.val ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) hw
  have pos : 0 < 2 ^ w.val := by positivity
  unfold add_cells_loop0_loop0
  refine index_loop _ (fun k (r : Slice U32) => r.val.length = s.val.length ∧ ∀ x (h : x < r.val.length),
    r.val[x].val = if x < k then (f x + g x % 2 ^ w.val) % 2 ^ w.val else f x % 2 ^ w.val) _ _ _ _ (by simp) ⟨rfl, fun x h => ?_⟩ ?_ ?_
  · simpa [nats] using List.getElem_of_eq hs (i := x) (by simpa using h)
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < s.val.length := by simpa using hi
    simp only [add_cells_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have ea : a.val = f i.val % 2 ^ w.val := by rw [ha, h2, if_neg (by omega)]
    have eb : b.val = g i.val % 2 ^ w.val := by simpa [nats, hb] using List.getElem_of_eq hc (i := i.val) (by simpa [lc] using hi)
    have := Nat.mod_lt (f i.val) pos; have := Nat.mod_lt (g i.val) pos
    step as ⟨d, hd⟩
    step as ⟨p, hp, _⟩
    have hp : p.val = 2 ^ w.val := by rw [hp, Nat.shiftLeft_eq, Nat.mod_eq_of_lt] <;> simp [U32.size, U32.numBits]; omega
    step as ⟨p1, hp1⟩
    simp only [lift, bind_tc_ok]
    step as ⟨r', hr⟩
    refine ⟨_, rfl, by simp [hr, h1], fun x h => ?_⟩
    subst hr
    simp only [Slice.set_val_eq, List.getElem_set]
    split
    · rename_i q; subst q
      rw [if_pos (by omega), UScalar.val_and, hd, ea, eb, hp1, hp]
      exact (Nat.and_two_pow_sub_one_eq_mod _ _).trans (Nat.mod_add_mod ..)
    · rw [h2]; exact if_congr (by omega) rfl rfl
  · rintro it it' r e ⟨h1, h2⟩
    simp only [add_cells_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, List.ext_getElem (by simp [h1]) fun x h _ => ?_⟩
    have h : x < r.val.length := by simpa using h
    simp only [nats, List.getElem_map, List.getElem_range, h2 x h]
    exact if_pos (by simpa [h1] using h)

theorem add_cells_spec (hw : Words64) (w : U32) (h1w : 1 ≤ w.val ∧ w.val ≤ 11) (x : Slice (alloc.vec.Vec U8)) (n : ℕ) (hn : n < 2 ^ 16) (hx : x.length ≤ 25)
    (hl : ∀ v ∈ x.val, v.val.length = 64 + 192 * w.val * n) (s : Slice U32) (hs : nats s.val = .replicate (n * 1536) 0) :
    add_cells x w (alloc.vec.Vec.new U8) s ⦃ r c s' => r = .Ok () ∧ bytes c.val = (owned x.val).flatMap (·.take 64) ∧ c.val.length = 64 * x.length ∧
      nats s'.val = (range (n * 1536)).map fun i => ((owned x.val).map (cellAt w.val · i)).sum % 2 ^ w.val ⦄ := by
  have big := @usize_big
  unfold add_cells add_cells_loop0
  refine index_loop _ (fun k (z : alloc.vec.Vec U8 × Slice U32) => bytes z.1.val = ((owned x.val).take k).flatMap (·.take 64) ∧
    z.1.val.length = 64 * k ∧ nats z.2.val = (range (n * 1536)).map fun i => (((owned x.val).take k).map (cellAt w.val · i)).sum % 2 ^ w.val)
    _ _ _ _ (by simp) ⟨rfl, rfl, by simp [hs]⟩ ?_ ?_
  · rintro i it it' ⟨c, z⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hi : i.val < x.val.length := by simpa using hi
    have t := owned_take x.val i.val hi
    have lz : z.length = n * 1536 := by simpa using congrArg List.length h3
    simp only [add_cells_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, hv⟩
    have lv : v.val.length = 64 + 192 * w.val * n := hv ▸ hl _ (List.getElem_mem hi)
    step as ⟨a, ha, la⟩
    step with extend_spec c a (by simp at hx la ⊢; omega) as ⟨c', hc⟩
    step as ⟨v1, hv1⟩
    obtain rfl : v1 = v := hv1.trans hv.symm
    step as ⟨b, hb, _⟩
    step with unpack_spec hw w (by omega) b z.len (by simp at lz ⊢; omega) as ⟨r, hr⟩
    have eb : bytes b.val = (bytes v1.val).drop 64 := by rw [hb]; simp [bytes]
    rw [show z.len.val = n * 1536 by simpa using lz, eb, cells_read _ _ n (by simpa using lv)] at hr
    rcases r with r | r
    swap
    · exact hr.elim
    have hr : nats r.val = _ := hr
    simp only [branch_ok, bind_tc_ok]
    step with add_one w h1w.2 z r _ (fun k => number ((bytes v1.val).drop 64) / 2 ^ (w.val * k)) (lz ▸ h3) (lz ▸ hr) as ⟨z', hz⟩
    refine ⟨_, rfl, ?_, by simp [hc, h2, la]; omega, ?_⟩
    · rw [t, List.flatMap_append, ← h1, hc, bytes_append, ha, ← hv]; simp [bytes, List.slice]
    · rw [hz, lz, t, ← hv]; simp [cellAt]
  · rintro it it' ⟨c, z⟩ e ⟨h1, h2, h3⟩
    simp only [add_cells_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [List.take_of_length_le (by simp)] at h1 h3
    exact ⟨_, rfl, rfl, h1, by simpa using h2, h3⟩

theorem committed_spec (hw : Words64) (h : IsDesk co G D) (b : Usize) (x : Slice (alloc.vec.Vec U8)) :
    Coordinator.committed co b x ⦃ r => Res (IsSummed G) r (G.committed (owned x.val) D b.val) ⦄ := by
  have big := hw.max
  have short := h.cells
  have ec := h.group.1.row.2.2.1
  have wc : 1 ≤ co.group.val.plan.row.cell.val ∧ co.group.val.plan.row.cell.val ≤ 11 := by have := (group_facts h.group.1).2.2.2.1; omega
  obtain ⟨l1, l2, l3, l4, -, -⟩ := h.group.2
  have lc : co.coins.masked.len.val = D.coins.length := by rw [← h.coins.2.1]; simp
  unfold Coordinator.committed Group.committed
  split
  · rw [if_pos fun q => by scalar_tac]; exact (spec_ok _).2 rfl
  have cnt := h.count
  step with cnt as ⟨n, hn⟩
  split
  · rw [if_pos fun q => by scalar_tac]; exact (spec_ok _).2 rfl
  rw [if_neg (not_not.2 ⟨by scalar_tac, by scalar_tac⟩)]
  step with Nm.cells_val as ⟨c, hc⟩
  step as ⟨k, hk⟩
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, glaze_helped.rows.Plan.impl.row, h.t, bind_tc_ok]
  step with (names' hw _ _ _ h.group.1 h.group.2).2.2.2.2.1 as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step with lengths_spec as ⟨r, hr⟩
  rw [h5, h4] at hr
  subst hr
  split
  · rename_i q
    have q' := (counted_iff ..).1 q
    simp only [branch_ok, bind_tc_ok]
    step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 k rfl as ⟨z, hz, _⟩
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    step with add_cells_spec hw _ wc x G.size l4 q'.1.le (ec ▸ q'.2) z.slice
      (by rw [show z.slice.val = z.val from rfl, hz, hk, hc, l2]; simp [nats]) as ⟨r, cms, s, e, h1, h2, h3⟩
    subst e
    simp only [branch_ok, bind_tc_ok]
    have ls : s.val.length = G.size * 1536 := by simpa using congrArg List.length h3
    step with pack_spec hw co.group.val.plan.row.cell (by omega) (alloc.vec.Vec.deref ⟨s⟩) (alloc.vec.Vec.new U8) (fun v m => by
      have : v.val ∈ nats s.val := List.mem_map_of_mem (by simpa using m)
      rw [h3] at this
      obtain ⟨i, -, e⟩ := List.mem_map.1 this
      exact e ▸ Nat.mod_lt _ (Nat.two_pow_pos _)) (by simp [ls]; omega) as ⟨p, hp⟩
    have ep : bytes p.val = putBits (.replicate (G.size * 1536) G.cell) (nats s.val) := by simpa [ls, ec] using hp
    refine ⟨h.names.1, rfl, h1, by rw [ep, h3, ec, Group.cellWidths, Nat.mul_comm G.size]; rfl, ?_, ?_⟩
    · dsimp only; rw [← h1]; simp [h2, q'.1]
    · simp only [putBits_length, Group.cellWidths, List.sum_replicate, smul_eq_mul, Group.cellsLength]
      rw [show 1536 * G.size * G.cell = 8 * (192 * G.cell * G.size) by ring]; omega
  · rename_i q
    simp only [branch_err, residual_err, spec_ok, bind_tc_ok]
    rfl

theorem commit_spec (b : Usize) : Coordinator.commit co b ⦃ r => bytes r.val = two b.val ⦄ := by
  unfold Coordinator.commit
  step as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  step as ⟨r, hr⟩
  rw [hr, to_slice_val, ha]

end Refine.PingoHelped.Dealt
