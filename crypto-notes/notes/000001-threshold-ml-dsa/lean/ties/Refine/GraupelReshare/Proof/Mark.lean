import Refine.GraupelReshare.Proof.Base
/-! # The mark, and a stored share as a share of signing -/
noncomputable section
namespace Refine.GraupelReshare
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust _root_.Graupel Graupel.Reshare Refine.Graupel Refine.GraupelFhe Finset
namespace Mark
theorem spec_ok_of {α : Type} {x : α} {P : α → Prop} (h : P x) : (.ok x : Result α) ⦃ y => P y ⦄ := by simpa using h

theorem signs : Signs := by
  intro C c g k S ⟨s, hs, _, hn, hp, hl, hk, hc⟩ hX hh hid hkeys hT hN hpk hfile
  obtain ⟨e1, e2⟩ := hh s hs
  refine ⟨⟨hT, hN, hpk, fun x hx => ?_⟩, hid ▸ hp, e2 ▸ hl, ?_, fun j hj hne => ?_, ?_⟩
  · rw [e1, hX]; exact hn x hx
  · have := ‹ShareOk k›.2.2.2.2; rw [this, hN]
  · rw [hkeys]; exact hk j (hN ▸ hj) (hid ▸ hne)
  · exact ⟨by rw [hkeys, hid]; exact hc, hfile⟩

theorem finish_loop_spec (z : zeroize.Zeroizing (alloc.vec.Vec U8)) (reply : Slice U8) (e : Usize) (he : e.val = reply.length)
    (h : reply.length = z.val.length) :
    graupel_reshare.NewStored.finish_loop ⟨0#usize, e⟩ z reply 0#u8 ⦃ w => (w = 0#u8 ↔ reply.val = z.val.val) ⦄ := by
  unfold graupel_reshare.NewStored.finish_loop
  refine index_loop _ (fun k w => w = 0#u8 ↔ ∀ j < k, reply.val[j]! = z.val.val[j]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' w hi hn hw
    have h1 : k.val < reply.val.length := by simp [Slice.length] at he; scalar_tac
    have h2 : k.val < z.val.val.length := by simp [Slice.length] at h; scalar_tac
    simp only [graupel_reshare.NewStored.finish_loop.body, hn, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step*
    refine ⟨_, rfl, ?_⟩
    have e : wrong1 = 0#u8 ↔ w = 0#u8 ∧ reply.val[k.val]! = z.val.val[k.val]! := by
      simp only [UScalar.eq_equiv_bv_eq, wrong1_post1, i2_post1, i_post, i1_post]; simp [h1, h2]
    rw [e, hw]
    constructor
    · rintro ⟨a, b⟩ j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      exacts [a j hj, b]
    · exact fun a => ⟨fun j hj => a j (by omega), a _ (by omega)⟩
  · intro it it' w hn hw
    simp only [graupel_reshare.NewStored.finish_loop.body, hn, bind_tc_ok]
    have hl : reply.val.length = z.val.val.length := by simpa [Slice.length] using h
    refine ⟨_, rfl, hw.trans ⟨fun a => List.ext_getElem hl fun j h1 h2 => ?_, fun a j _ => by rw [a]⟩⟩
    simpa [h1, h2] using a j (by simp [Slice.length] at he; omega)

theorem finish_spec (x : graupel_reshare.NewStored) (k : graupel.key.KeyShare) (y : Slice U8) (hk : Sizes k.group) :
    graupel_reshare.NewStored.finish x k y ⦃ out => out =
      if k.group.handle ≠ x.handle ∨ k.party ≠ x.party ∨ x.expected.val.length ≠ 32 * (k.group.parties.val - 1) then (.Err .BadTask, k)
      else if y.length ≠ x.expected.val.length ∨ AllZero (x.expected.val.val.drop (x.expected.val.length - 16)) then (.Err .Malformed, k)
      else if y.val ≠ x.expected.val.val then (.Err .BadTag, k) else (.Ok (), { k with mark := true }) ⦄ := by
  obtain ⟨s1, s2, s3⟩ := hk
  have := usize_big
  unfold graupel_reshare.NewStored.finish graupel_reshare.TAG
  simp only [graupel.key.KeyShare.impl.group, graupel.key.KeyShare.impl.party, bind_tc_ok, array_ne]
  step as ⟨i, hi⟩
  step as ⟨o, ho⟩
  by_cases h1 : k.group.handle = x.handle
  swap
  · simp [h1]
  by_cases hp : k.party = x.party
  swap
  · simp [h1, hp]
  simp only [h1, hp, bne_self_eq_false, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    bind_tc_ok, false_or]
  step as ⟨n, hn⟩
  by_cases h0 : x.expected.val.length = 32 * (k.group.parties.val - 1)
  swap
  · rw [if_pos (by scalar_tac), if_pos h0]; simp
  rw [if_neg (by scalar_tac), if_neg (not_not.2 h0)]
  by_cases h2 : y.length = x.expected.val.length
  · have : y.len = alloc.vec.Vec.len x.expected.val := by scalar_tac
    simp only [this, bne_self_eq_false, Bool.false_eq_true, if_false, h2, not_true_eq_false, false_or]
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨s, es, ls⟩
    step with Keys.zero_spec s as ⟨z, ez⟩
    rw [es, show i7.val = x.expected.val.length - 16 by scalar_tac] at ez
    simp only [core.hint.black_box, ct.open, bind_tc_ok]
    by_cases h4 : AllZero (x.expected.val.val.drop (x.expected.val.length - 16))
    · rw [if_pos h4] at ez ⊢
      simp [show z = 1#u16 from UScalar.eq_of_val_eq ez]
    rw [if_neg h4] at ez ⊢
    rw [if_neg (by simp only [decide_eq_true_eq]; rintro rfl; cases ez)]
    step with finish_loop_spec x.expected y (alloc.vec.Vec.len x.expected.val) (by simp [Slice.length] at h2 ⊢; omega) (by simpa using h2) as ⟨w, hw⟩
    by_cases h3 : y.val = x.expected.val.val
    · simp [hw.2 h3, h3, hp, graupel.key.KeyShare.set_mark]
    · have : ¬ w = 0#u8 := fun e => h3 (hw.1 e)
      simp [this, h3]
  · have : (y.len != alloc.vec.Vec.len x.expected.val) = true := by simp [bne_iff_ne]; scalar_tac
    simp [this, h2]

theorem kept_length (x : graupel_reshare.NewStored) (n : ℕ) (h1 : x.sent.val.length = 32 * n) (h2 : x.expected.val.length = 32 * n) :
    (keptBytes x).length = 66 + 64 * n := by
  simp only [keptBytes, List.length_append, bytes_length, List.length_cons, List.length_nil]
  simp [Slice.length, alloc.vec.Vec.length] at h1 h2 ⊢; omega
theorem kept_count (x : graupel_reshare.NewStored) (n : ℕ) (hn : n < 256) (h1 : x.sent.val.length = 32 * n) :
    ((keptBytes x)[65]?.map Fin.val) = some n := by
  have : x.handle.val.length = 64 := by simp
  simp only [keptBytes, List.append_assoc]
  rw [List.getElem?_append_right (by simp [this]), bytes_length, this]
  simp [Slice.length, alloc.vec.Vec.length] at h1 ⊢; omega

theorem marks : Marks := by
  refine ⟨fun x hx => ?_, fun y => ?_, fun x => ?_, finish_spec⟩
  · obtain ⟨n, hn, -, h1, h2⟩ := hx
    have := usize_big
    unfold graupel_reshare.NewStored.encode graupel_reshare.TAG
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
      zeroize.Zeroizing.new, bind_tc_ok, lift]
    step*
    all_goals try (simp_all; omega)
    have hc : byte (UScalar.cast UScalarTy.U8 i5) = Fin.ofNat 256 (x.sent.val.val.length / 32) := by
      apply Fin.ext; simp only [byte_val, UScalar.cast_val_eq, Fin.val_ofNat]; rw [i5_post]; simp [alloc.vec.Vec.len]
    rw [v15_post, v12_post, v9_post, v6_post, v4_post, keptBytes]
    simp [bytes_append, hc, alloc.vec.Vec.with_capacity, alloc.vec.Vec.deref, Array.to_slice]
  · have := usize_big
    unfold graupel_reshare.NewStored.decode graupel_reshare.TAG
    simp only
    split
    · refine spec_ok_of ⟨rfl, fun x ⟨n, hn, h0, h1, h2⟩ e => ?_⟩
      have := congrArg List.length e; rw [kept_length x n h1 h2, bytes_length] at this; scalar_tac
    have hy : 65 < y.val.length := by scalar_tac
    step as ⟨i1, e1⟩
    split
    · refine spec_ok_of ⟨rfl, fun x ⟨n, hn, h0, h1, h2⟩ e => ?_⟩
      have l2 := kept_count x n hn h1; rw [e] at l2
      simp only [bytes, List.getElem?_map, List.getElem?_eq_getElem hy, Option.map_some, byte_val, Option.some.injEq] at l2
      scalar_tac
    have hpos : 0 < (y.val[65]'hy).val := by scalar_tac
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    have hb' : i4.val = (y.val[65]'hy).val := by rw [e4]; simp [e3]
    split
    · refine spec_ok_of ⟨rfl, fun x ⟨n, hn, h0, h1, h2⟩ e => ?_⟩
      have l1 := congrArg List.length e; rw [kept_length x n h1 h2, bytes_length] at l1
      have l2 := kept_count x n hn h1; rw [e] at l2
      simp only [bytes, List.getElem?_map, List.getElem?_eq_getElem hy, Option.map_some, byte_val, Option.some.injEq] at l2
      scalar_tac
    have hl : y.val.length = 66 + 64 * (y.val[65]'hy).val := by scalar_tac
    step*
    set n := (y.val[65]'hy).val with hn
    have hn' : n < 256 := (y.val[65]'hy).hBounds
    have hc : count.val = 32 * n := by rw [count_post, i9_post, i8_post, hn]; simp
    have hh : (to_slice_mut_back s2).val = y.val.take 64 := by
      rw [to_slice_mut_back_post, s2_post, Array.from_slice_val _ _ (by simp [s1_post1]), s1_post]; simp [List.slice]
    have hs₀ : v1.val = (y.val.drop 66).take (32 * n) := by
      have hv4 : v1.val = s4.val := by assumption
      rw [hv4, s4_post, i11_post, hc]; simp [List.slice]
    have hs : sent.val.val = (y.val.drop 66).take (32 * n) := by rw [← hs₀]; exact congrArg (·.val) (by assumption : sent.val = v1)
    have hv3 : v.val = s3.val := by assumption
    have he : expected.val.val = y.val.drop (66 + 32 * n) := by rw [v_post, hv3, s3_post, i10_post, hc]
    refine ⟨⟨n, hn', hpos, by simp [Slice.length, alloc.vec.Vec.length, hs]; omega, by simp [alloc.vec.Vec.length, he]; omega⟩, ?_⟩
    have hsl : sent.val.val.length / 32 = n := by simp [hs]; omega
    rw [keptBytes, hh, hs, he, hsl]
    conv_rhs => rw [← List.take_append_drop 64 y.val, ← List.take_append_drop 2 (y.val.drop 64),
      ← List.take_append_drop (32 * n) ((y.val.drop 64).drop 2)]
    simp only [bytes_append, List.drop_drop, List.append_assoc]
    congr 2
    · rw [show (y.val.drop 64).take 2 = [y.val[64]'(by omega), y.val[65]'hy] by
        rw [List.drop_eq_getElem_cons (show 64 < y.val.length by omega), List.drop_eq_getElem_cons hy]; rfl, i12_post]
      exact congrArg (fun b => [_, b]) (Fin.ext (Nat.mod_eq_of_lt hn'))
  · simp [graupel_reshare.NewStored.impl.sent, alloc.vec.Vec.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
end Mark
end Refine.GraupelReshare
