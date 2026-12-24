import Refine.PingoHelped.Proof.Desk.Base
/-! # Commitments and keepers at the coordinator -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open glaze_helped.coordinator (Coordinator Committed Session After)
open List (range finRange ofFn)
open glaze_helped.coordinator
variable {Γ : Family} {K : Signer Γ} {co : Coordinator} {D : Desk}

/-- Cell x of a reply to Commit. -/
def cellAt (r : Bytes) (x : ℕ) : ℕ := number (r.drop 64) / 2 ^ (10 * x) % 1024

theorem cells_read (r : Bytes) (n : ℕ) (h : r.length = 64 + n * 1920) :
    getBits (.replicate (n * 1536) 10) (r.drop 64) = some ((range (n * 1536)).map (cellAt r)) := by
  have l : (r.drop 64).length = n * 1920 := by simp [h]
  have := number_lt (r.drop 64)
  rw [l, pow256] at this
  rw [getBits, if_pos ⟨by simp [l]; omega, by simpa [show n * 1536 * 10 = 8 * (n * 1920) by omega] using this⟩, List.length_replicate]
  refine congrArg some (List.map_congr_left fun i hi => ?_)
  have hi := List.mem_range.1 hi
  rw [replicate_get _ _ _ hi, List.take_replicate, min_eq_left hi.le, cellAt]; simp [mul_comm]

theorem add_one (s : Slice U32) (c : alloc.vec.Vec U32) (f g : ℕ → ℕ) (hs : nats s.val = (range s.length).map fun x => f x % 1024)
    (hc : nats c.val = (range s.length).map fun x => g x % 1024) : add_cells_loop0_loop0 ⟨0#usize, s.len⟩ s c ⦃ r =>
      nats r.val = (range s.length).map fun x => (f x + g x % 1024) % 1024 ⦄ := by
  have lc : c.val.length = s.val.length := by simpa using congrArg List.length hc
  unfold add_cells_loop0_loop0
  refine index_loop _ (fun k (r : Slice U32) => r.val.length = s.val.length ∧ ∀ x (h : x < r.val.length),
    r.val[x].val = if x < k then (f x + g x % 1024) % 1024 else f x % 1024) _ _ _ _ (by simp) ⟨rfl, fun x h => ?_⟩ ?_ ?_
  · simpa [nats] using List.getElem_of_eq hs (i := x) (by simpa using h)
  · rintro i it it' r hi e ⟨h1, h2⟩
    have hi : i.val < s.val.length := by simpa using hi
    simp only [add_cells_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have ea : a.val = f i.val % 1024 := by rw [ha, h2, if_neg (by omega)]
    have eb : b.val = g i.val % 1024 := by simpa [nats, hb] using List.getElem_of_eq hc (i := i.val) (by simpa [lc] using hi)
    step as ⟨d, hd⟩
    simp only [lift, bind_tc_ok]
    step as ⟨r', hr⟩
    refine ⟨_, rfl, by simp [hr, h1], fun x h => ?_⟩
    subst hr
    simp only [Slice.set_val_eq, List.getElem_set]
    split
    · rename_i q; subst q
      rw [if_pos (by omega), UScalar.val_and, hd, ea, eb]
      exact (Nat.and_two_pow_sub_one_eq_mod _ 10).trans (by omega)
    · rw [h2]; exact if_congr (by omega) rfl rfl
  · rintro it it' r e ⟨h1, h2⟩
    simp only [add_cells_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, List.ext_getElem (by simp [h1]) fun x h _ => ?_⟩
    have h : x < r.val.length := by simpa using h
    simp only [nats, List.getElem_map, List.getElem_range, h2 x h]
    exact if_pos (by simpa [h1] using h)

theorem add_cells_spec (hw : Words64) (x : Slice (alloc.vec.Vec U8)) (n : ℕ) (hn : n < 2 ^ 16) (hx : x.length ≤ 17)
    (hl : ∀ v ∈ x.val, v.val.length = 64 + n * 1920) (s : Slice U32) (hs : nats s.val = .replicate (n * 1536) 0) :
    add_cells x (alloc.vec.Vec.new U8) s ⦃ r c s' => r = .Ok () ∧ bytes c.val = (owned x.val).flatMap (·.take 64) ∧ c.val.length = 64 * x.length ∧
      nats s'.val = (range (n * 1536)).map fun i => ((owned x.val).map (cellAt · i)).sum % 1024 ⦄ := by
  have big := @usize_big
  unfold add_cells add_cells_loop0
  refine index_loop _ (fun k (z : alloc.vec.Vec U8 × Slice U32) => bytes z.1.val = ((owned x.val).take k).flatMap (·.take 64) ∧
    z.1.val.length = 64 * k ∧ nats z.2.val = (range (n * 1536)).map fun i => (((owned x.val).take k).map (cellAt · i)).sum % 1024)
    _ _ _ _ (by simp) ⟨rfl, rfl, by simp [hs]⟩ ?_ ?_
  · rintro i it it' ⟨c, z⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hi : i.val < x.val.length := by simpa using hi
    have t := owned_take x.val i.val hi
    have lz : z.length = n * 1536 := by simpa using congrArg List.length h3
    simp only [add_cells_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, hv⟩
    have lv : v.val.length = 64 + n * 1920 := hv ▸ hl _ (List.getElem_mem hi)
    step as ⟨a, ha, la⟩
    step with extend_spec c a (by simp at hx la ⊢; omega) as ⟨c', hc⟩
    step as ⟨v1, hv1⟩
    obtain rfl : v1 = v := hv1.trans hv.symm
    step as ⟨b, hb, _⟩
    step with unpack_spec hw 10#u32 (by simp) b z.len (by simp at lz ⊢; omega) as ⟨r, hr⟩
    have eb : bytes b.val = (bytes v1.val).drop 64 := by rw [hb]; simp [bytes]
    rw [show z.len.val = n * 1536 by simpa using lz, eb, cells_read _ n (by simpa using lv)] at hr
    rcases r with r | r
    swap
    · exact hr.elim
    have hr : nats r.val = _ := hr
    simp only [branch_ok, bind_tc_ok]
    step with add_one z r _ (fun k => number ((bytes v1.val).drop 64) / 2 ^ (10 * k)) (lz ▸ h3) (lz ▸ hr) as ⟨z', hz⟩
    refine ⟨_, rfl, ?_, by simp [hc, h2, la]; omega, ?_⟩
    · rw [t, List.flatMap_append, ← h1, hc, bytes_append, ha, ← hv]; simp [bytes, List.slice]
    · rw [hz, lz, t, ← hv]; simp [cellAt]
  · rintro it it' ⟨c, z⟩ e ⟨h1, h2, h3⟩
    simp only [add_cells_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [List.take_of_length_le (by simp)] at h1 h3
    exact ⟨_, rfl, rfl, h1, by simpa using h2, h3⟩

theorem committed_spec (hw : Words64) (h : IsDesk co K D) (b : Usize) (x : Slice (alloc.vec.Vec U8)) :
    Coordinator.committed co b x ⦃ r => Res (IsSummed K) r (K.committed (owned x.val) D b.val) ⦄ := by
  have := h.facts; have big := @usize_big
  obtain ⟨l1, l2, l3, l4, -, -⟩ := h.layout
  have lc : co.coins.masked.len.val = D.coins.length := by rw [← h.coins.2.1]; simp
  unfold Coordinator.committed Signer.committed
  split
  · rw [if_pos fun q => by scalar_tac]; exact (spec_ok _).2 rfl
  have cnt := h.count
  step with cnt as ⟨n, hn⟩
  split
  · rw [if_pos fun q => by scalar_tac]; exact (spec_ok _).2 rfl
  rw [if_neg (not_not.2 ⟨by scalar_tac, by scalar_tac⟩)]
  step with Nm.cells_val as ⟨c, hc⟩
  step as ⟨k, hk⟩
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with Nm.cell_bytes_val as ⟨c', hc'⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step with lengths_spec as ⟨r, hr⟩
  rw [h.row.active, h5, h4, hc', l2] at hr
  subst hr
  split
  · rename_i q
    have q' := (counted_iff ..).1 q
    simp only [branch_ok, bind_tc_ok]
    step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 k rfl as ⟨z, hz, _⟩
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    step with add_cells_spec hw x K.size l4 (by simp; omega) q'.2 z.slice
      (by rw [show z.slice.val = z.val from rfl, hz, hk, hc, l2]; simp [nats]) as ⟨r, cms, s, e, h1, h2, h3⟩
    subst e
    simp only [branch_ok, bind_tc_ok]
    have ls : s.val.length = K.size * 1536 := by simpa using congrArg List.length h3
    step with pack_spec hw 10#u32 (by simp) (alloc.vec.Vec.deref ⟨s⟩) (alloc.vec.Vec.new U8) (fun v m => by
      have : v.val ∈ nats s.val := List.mem_map_of_mem (by simpa using m)
      rw [h3] at this
      obtain ⟨i, -, e⟩ := List.mem_map.1 this
      simp; omega) (by simp [ls]; omega) as ⟨p, hp⟩
    have ep : bytes p.val = putBits (.replicate (K.size * 1536) 10) (nats s.val) := by simpa [ls] using hp
    refine ⟨h.names.1, rfl, h1, by rw [ep, h3]; rfl, ?_, ?_⟩
    · dsimp only; rw [← h1]; simp [h2, q'.1]
    · simp; omega
  · rename_i q
    simp only [branch_err, residual_err, spec_ok, bind_tc_ok]
    rfl

theorem commit_spec (b : Usize) : Coordinator.commit co b ⦃ r => bytes r.val = two b.val ⦄ := by
  unfold Coordinator.commit
  step as ⟨a, ha⟩
  simp only [lift, bind_tc_ok]
  step as ⟨r, hr⟩
  rw [hr, to_slice_val, ha]

theorem sum_pows (l : List ℕ) (h : l.Nodup) (i : ℕ) : (l.map (2 ^ ·)).sum.testBit i ↔ i ∈ l := by
  rw [← List.sum_toFinset _ h, ← List.mem_toFinset, ← Nat.mem_bitIndices, ← List.mem_toFinset, Finset.toFinset_bitIndices_sum_two_pow]

theorem keepers_spec (h : IsDesk co K D) (b : Usize) : Coordinator.keepers co b ⦃ r => bytes r.val = K.keepers b.val ⦄ := by
  have := h.facts; have big := @usize_big; have f := h.row.f
  unfold Coordinator.keepers
  step with desk_actives h b as ⟨v, hv⟩
  obtain ⟨lv, gv⟩ := get_of_map hv
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step as ⟨n, hn⟩
  step as ⟨s, hs, ls⟩
  have es : s.val = v.val.take (Γ.row.f + 1) := by rw [hs, hn, f]; simp [List.slice]
  have seat (y) (m : y ∈ s.val) : ∃ a : Slot Γ, a.val ≤ Γ.row.f ∧ y.val = (K.seat b.val a).val := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (es ▸ m)
    simp only [List.length_take, lt_min_iff] at hi
    exact ⟨⟨i, by omega⟩, by dsimp only; omega, by rw [List.getElem_take]; exact gv ⟨i, by omega⟩ _⟩
  have at' (p : Place Γ) : (co.order.val[p.val]!).val = K.party p := by
    have := h.order.1; have := p.2
    rw [getElem!_pos co.order.val _ (by omega)]; exact h.order.2 p _
  step with group_spec co.order.deref s (fun y m => by
    have : y.val ∈ nats co.order.val := List.mem_map_of_mem (by simpa using m)
    rw [h.group.2.1] at this
    obtain ⟨p, e⟩ := List.mem_ofFn.1 this
    have := h.group.1.party_lt p; omega) (fun y m => by
    obtain ⟨a, -, e⟩ := seat y m
    have := (K.seat b.val a).2; have := h.order.1; simp; omega) as ⟨w, hw⟩
  simp only [lift, bind_tc_ok]
  step as ⟨r, hr⟩
  rw [hr, to_slice_val, u64_to_le, Signer.keepers]
  refine congrArg (le 8) (Nat.eq_of_testBit_eq fun i => Bool.eq_iff_iff.2 ?_)
  have nd : (K.parties b.val).Nodup := List.nodup_ofFn.2 fun a a' e => h.group.1.seat_inj _ (K.S.injective (Fin.ext e))
  rw [hw, sum_pows _ (nd.sublist (List.take_sublist ..)), deref_val]
  constructor
  · rintro ⟨y, m, rfl⟩
    obtain ⟨a, ha, e⟩ := seat y m
    rw [e, at', List.mem_iff_getElem]
    exact ⟨a.val, by simp [Signer.parties]; omega, by simp [Signer.parties]⟩
  · intro m
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem m
    simp only [List.length_take, parties_length, lt_min_iff] at hk
    refine ⟨v.val[k], by rw [es]; exact List.mem_iff_getElem.2 ⟨k, by simp; omega, by simp⟩, ?_⟩
    rw [gv ⟨k, hk.2⟩, at']; simp [Signer.parties]

end Refine.PingoHelped
