import Refine.ChainRelay.Proof.ServeOrder
/-! The parts of an answer, the prints of an ask, and the price. -/
namespace Refine.ChainRelay
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps
variable {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C : Spec.Conf} {r : core.Relay L H} {s : Spec.State}
  (now : core.time.Duration)

theorem length_spec (k : core.Kept) : core.Kept.length k ⦃ x => x.val = (toKept k).length ⦄ := by
  unfold core.Kept.length
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  refine spec_bind (max_usize _ _) fun c hc => ?_
  simp only [spec_ok, usize_cast_u64, hc, ha, hb, Spec.Kept.length, toKept]

theorem fill_spec (hw : System.Platform.numBits = 64) (k : core.Kept) (m : Slice Bool) (hm : m.val.length ≤ 2 ^ 17)
    (hp : k.parts.val.length = m.val.length * k.part.val) (hl : k.parts.val.length ≤ 2 ^ 40) :
    core.Kept.fill k m ⦃ v => v.val = (toKept k).fill m.val ∧ v.val.length ≤ 2 ^ 41 ⦄ := by
  have mx := usize_max hw
  unfold core.Kept.fill
  refine spec_bind (write_bits_spec hw _ m (by simp; omega)) fun out ho => ?_
  unfold core.Kept.fill_loop
  refine index_loop _ (fun j o => o.val = Spec.writeBits m.val ++
    ((((Spec.pieces k.parts.val m.val.length k.part.val).zip m.val).take j).filter (·.2)).flatMap (·.1) ∧
      o.val.length ≤ 2 ^ 17 + j * k.part.val) _ _ _ _ (by simp) ⟨by simpa using ho, by simp [ho]; omega⟩ ?_ ?_
  · intro i it it' o hi e ⟨h1, h2⟩
    have hi : i.val < m.val.length := by simpa using hi
    have hz : i.val < ((Spec.pieces k.parts.val m.val.length k.part.val).zip m.val).length := by simp [Spec.pieces, hi]
    have le : (i.val + 1) * k.part.val ≤ k.parts.val.length := hp ▸ Nat.mul_le_mul_right _ hi
    have ex : (i.val + 1) * k.part.val = i.val * k.part.val + k.part.val := Nat.succ_mul ..
    rw [List.take_succ_eq_append_getElem hz]
    simp only [core.Kept.fill_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, sidx_eq _ _ hi, List.getElem_zip]
    split
    next c =>
      step as ⟨p, hp'⟩
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨d, hd⟩
      subst hp'
      rw [hb] at hd
      step as ⟨x, hx, hx'⟩
      have lx : x.val.length = k.part.val := by
        have : x.val.length = d.val - a.val := hx'
        rw [this, ha, hd]; omega
      step as ⟨y, hy⟩
      refine ⟨_, rfl, ?_, by rw [hy, List.length_append]; omega⟩
      simp [hy, h1, hx, c, Spec.pieces, List.slice, ha, hd, ex]
    next c => exact (spec_ok _).2 ⟨_, rfl, by simp [h1, c], by omega⟩
  · intro it it' o e ⟨h1, h2⟩
    have : (Slice.len m).val = m.val.length := by simp
    rw [this] at h1 h2
    simp only [core.Kept.fill_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_, by omega⟩
    rw [h1, List.take_of_length_le (by simp [Spec.pieces])]; rfl

theorem missing_length (salt : Spec.Bytes) : ∀ (l : List (Spec.Bytes × Bool)) (prints : Spec.Bytes),
    (Spec.missing C salt l prints).length = l.length
  | [], _ => rfl
  | (_, true) :: l, _ | (_, false) :: l, _ => by simp [Spec.missing, missing_length salt l]

theorem missing_spec (hw : System.Platform.numBits = 64) (hh : Hashes HI C.hash C.size) (f : C.Fits)
    (ds : Slice (alloc.vec.Vec U8)) (salt : Slice U8) (bits : Slice Bool) (prints : Slice U8)
    (hl : bits.val.length = ds.val.length) (hp : prints.val.length = bits.val.count true * 8) :
    core.missing HI ds salt bits prints ⦃ v =>
      v.val = Spec.missing C salt.val ((ds.val.map (·.val)).zip bits.val) prints.val ⦄ := by
  have mx := usize_max hw
  have hP : wire.PRINT.val = 8 := by simp [wire.PRINT]
  unfold core.missing core.missing_loop
  refine index_loop _ (fun j x => x.1.val.length = j ∧ x.2.val + (bits.val.drop j).count true * 8 = prints.val.length ∧
    x.1.val ++ Spec.missing C salt.val (((ds.val.map (·.val)).zip bits.val).drop j) (prints.val.drop x.2.val) =
      Spec.missing C salt.val ((ds.val.map (·.val)).zip bits.val) prints.val) _ _ _ _ (by simp) (by simp [hp]) ?_ ?_
  · intro i it it' ⟨out, a⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hi : i.val < bits.val.length := by simpa using hi
    have hd : i.val < ds.val.length := by omega
    have hb := bits.property
    have hq := prints.property
    have hz : i.val < ((ds.val.map (·.val)).zip bits.val).length := by simp [hi, hd]
    rw [List.drop_eq_getElem_cons hz, List.getElem_zip] at h3
    rw [List.drop_eq_getElem_cons hi] at h2
    simp only [core.missing_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, sidx_eq _ _ hi, sidx_eq _ _ hd]
    split
    next c =>
      rw [c] at h2 h3
      simp only [List.count_cons_self] at h2
      step as ⟨b, hb'⟩
      step as ⟨x, hx, _⟩
      refine spec_bind (fingerprint_spec hh f salt _) fun y hy => ?_
      have ez : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) y () =
          ok y.to_slice := rfl
      rw [ez, bind_tc_ok, slice_ne, bind_tc_ok]
      step as ⟨o, ho⟩
      step as ⟨a', ha'⟩
      refine ⟨_, rfl, by simp [ho, h1], by dsimp only; omega, ?_⟩
      rw [← h3]
      simp [ho, Spec.missing, hx, hy, ha', hb', hP, List.slice, Nat.add_comm]
    next c =>
      rw [Bool.not_eq_true] at c
      rw [c] at h2 h3
      step as ⟨o, ho⟩
      refine ⟨_, rfl, by simp [ho, h1], by simpa using h2, ?_⟩
      rw [← h3]; simp [ho, Spec.missing]
  · intro it it' ⟨out, a⟩ e ⟨_, _, h3⟩
    simp only [core.missing_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [← h3, List.drop_of_length_le (by simp [hl])]; simp [Spec.missing]

theorem ask_ok (ok : Spec.Ok C s) {i : ℕ} (hi : i < s.waiting.length) : (s.ask i).peer < s.peers.length ∧
    (s.ask i).missing.length ≤ 2 ^ 17 ∧ (s.ask i).digest.length = C.size :=
  ok.waiting _ (by simp [Spec.State.ask, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi])
theorem drained_actions (t : ℕ) : (Spec.drained C s t).actions = s.actions := by unfold Spec.drained; split <;> rfl

theorem turn_away_spec [Ext] (h : Rep LI HI C r s) (ok : Spec.Ok C s) (ha : s.actions.length < 2 ^ 63) (i : Usize)
    (hi : i.val < s.waiting.length) :
    core.Relay.turn_away LI HI r now i ⦃ x => Rep LI HI C x (Spec.turnAway C s now.nanos i.val) ⦄ := by
  have hd := (ask_ok ok hi).2.2
  have := h.fixed.fits.size.2
  rw [h.waiting_len] at hi
  unfold core.Relay.turn_away Spec.turnAway
  rw [h.ask hi] at hd ⊢
  refine spec_bind (remove_spec _ _ i hi) fun ⟨w, v⟩ ⟨hw, hv⟩ => ?_
  dsimp only at hw hv
  subst hw
  refine spec_bind (drained_spec (h.setWaiting (by rw [hv, map_eraseIdx, ← h.waiting])) now) fun x hx => ?_
  exact refuse_spec hx (by rwa [drained_actions]) _ _ (by simp only [toWaiting] at hd; omega)

end Refine.ChainRelay
