import Refine.ChainRelay.Proof.Basic
/-! A certificate is cut into frame and parts. -/
namespace Refine.ChainRelay
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Rust Refine.Maps
variable {L H : Type} {LI : layout.Layout L} {HI : ext.Hash H} {C : Spec.Conf} {r : core.Relay L H} {s : Spec.State}
  (now : core.time.Duration)

theorem bderef (b : Slice U8) : bytes.bytes.Bytes.Insts.CoreOpsDerefDerefSliceU8.deref b = ok b := rfl
theorem bclone (b : Slice U8) : bytes.bytes.Bytes.Insts.CoreCloneClone.clone b = ok b := rfl
theorem beq_eq (a b : Slice U8) : bytes.bytes.Bytes.Insts.CoreCmpPartialEqBytes.eq a b = ok (decide (a.val = b.val)) := rfl
theorem full_eq {T : Type} (v : alloc.vec.Vec T) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice T) v () = ok v.slice := rfl
theorem flatten_digests (f : C.Fits) (l : List Spec.Bytes) : (l.map C.partDigest).flatten.length = l.length * C.size := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.flatten_cons, List.length_append, ih, List.length_cons,
      Spec.Conf.partDigest, f.hash]; ring
theorem pieces_succ (l : Spec.Bytes) (k len : ℕ) :
    Spec.pieces l (k + 1) len = Spec.pieces l k len ++ [(l.drop (k * len)).take len] := by
  simp [Spec.pieces, List.range_succ]

theorem digests_spec (hw : System.Platform.numBits = 64) (h : Hashes HI C.hash C.size) (f : C.Fits) (parts : Slice U8)
    (count part : Usize) (hc : count.val ≤ 2 ^ 17) (hl : count.val * part.val ≤ parts.val.length) :
    core.digests HI parts count part ⦃ x => x.1.val.map (·.val) = (Spec.pieces parts.val count.val part.val).map C.partDigest ∧
      x.2.val = ((Spec.pieces parts.val count.val part.val).map C.partDigest).flatten ⦄ := by
  have hm := usize_max hw
  have hp := parts.property
  have hs := f.size
  unfold core.digests core.digests_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec (alloc.vec.Vec U8) × alloc.vec.Vec U8) =>
    x.1.val.map (·.val) = (Spec.pieces parts.val k part.val).map C.partDigest ∧
      x.2.val = ((Spec.pieces parts.val k part.val).map C.partDigest).flatten) _ _ _ _ (by simp) (by simp [Spec.pieces]) ?_ ?_
  · rintro i it it' ⟨each, all⟩ hi e ⟨h1, h2⟩
    have b1 : (i.val + 1) * part.val ≤ count.val * part.val := Nat.mul_le_mul_right _ hi
    have b2 : (i.val + 1) * part.val = i.val * part.val + part.val := by ring
    have l1 : each.val.length = i.val := by simpa [Spec.pieces] using congrArg List.length h1
    have l2 : all.val.length = i.val * C.size := by
      rw [show all.val = _ from h2, flatten_digests f]; simp [Spec.pieces]
    have b3 : i.val * C.size ≤ 2 ^ 17 * 2 ^ 16 := Nat.mul_le_mul (by omega) hs.2
    simp only [core.digests_loop.body, e, bind_tc_ok]
    step as ⟨i1, h3⟩
    step as ⟨i2, h4⟩
    have b4 : i2.val * part.val ≤ Usize.max := by rw [h4]; omega
    step as ⟨i3, h5⟩
    rw [h4] at h5
    have b5 : i1.val ≤ i3.val ∧ i3.val ≤ parts.val.length := by omega
    step as ⟨x, hx⟩
    step with part_digest_spec h as ⟨d, hd⟩
    have ld : d.val.length = C.size := by rw [hd]; exact f.hash _
    have b6 : all.val.length + (alloc.vec.Vec.deref d).val.length ≤ Usize.max := by simp only [deref_val]; omega
    step as ⟨all1, ha⟩
    step as ⟨each1, he⟩
    have ex : x.val = (parts.val.drop (i.val * part.val)).take part.val := by
      rw [hx, h3, h5, b2]; simp [List.slice]
    refine ⟨_, rfl, ?_, ?_⟩
    · simp [he, h1, pieces_succ, hd, ex]
    · simp [ha, h2, pieces_succ, hd, ex]
  · rintro it it' ⟨each, all⟩ e h
    simp only [core.digests_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem arrange_spec (h : Rep LI HI C r s) (m : Slice U8) (hm : m.val.length < 2 ^ 32) (i : Usize)
    (hi : i.val ≤ m.val.length) : core.Relay.arrange LI HI r m i ⦃ x =>
      x.map (fun y => (y.1.val, y.2)) = Spec.arranged C (m.val.drop i.val) ⦄ := by
  have sane := h.fixed.fits.layout
  have ld : (m.val.drop i.val).length < 2 ^ 32 := by simp; omega
  unfold core.Relay.arrange Spec.arranged
  simp only [bderef, bind_tc_ok, full_eq, slice_eq]
  step as ⟨b₀, hb₀⟩
  step as ⟨b, hb⟩
  step with h.fixed.serves.arrange b (by rw [hb]; omega) as ⟨o, ho⟩
  rcases o with _ | c
  · rw [← hb]; simp [show C.layout.arrange _ = none from ho]
  simp only [branch_some, bind_tc_ok]
  refine spec_bind (other_spec ho (hb₀.trans hb.symm)) fun a ha => ?_
  rw [hb] at ha
  refine spec_bind (Pₘ := fun y => y.1.val = (a.map (·.val)).getD (m.val.drop i.val) ∧ y.2 = a.isSome) ?_ ?_
  · rcases a with _ | a
    · step as ⟨y, hy⟩
      simp [hy]
    · step as ⟨y, hy⟩
      simp [hy]
  rintro ⟨y, copied⟩ ⟨hy, rfl⟩
  dsimp only at hy
  have ly : y.val.length ≤ 2 ^ 40 := by
    rw [hy]
    rcases a with _ | a
    · simp only [Option.map_none, Option.getD_none]; omega
    · exact sane.arrange _ _ ha ld
  simp only [uncurry_apply_pair, ha, Option.bind_eq_bind, Option.bind_some, ← hy, Option.isSome_map]
  step with h.fixed.serves.restore y (by omega) as ⟨o, ho⟩
  rcases o with _ | z | z
  · simp [show C.layout.restore _ = none from ho]
  · obtain ⟨back, e1, e2⟩ := ho.lent
    simp only [branch_some, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    simp only [hv, hu, e1, e2, Option.bind_some]
    by_cases c : z.val = m.val.drop i.val <;> simp [c]
  · simp only [branch_some, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    simp only [hv, hu, show C.layout.restore _ = some (some z.val) from ho, Option.bind_some, Option.getD_some]
    by_cases c : z.val = m.val.drop i.val <;> simp [c, show z.slice.val = z.val from rfl]

/-- The arranged body is at most 2^40 bytes long. -/
theorem arranged_le (f : C.Fits) {b a : Spec.Bytes} {c : Bool} (hb : b.length < 2 ^ 32)
    (h : Spec.arranged C b = some (a, c)) : a.length ≤ 2 ^ 40 := by
  unfold Spec.arranged at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, hx, y, -, h⟩ := h
  split at h
  · cases h
    rcases x with _ | x
    · simp only [Option.getD_none]; omega
    · exact f.layout.arrange _ _ hx hb
  · cases h

theorem cut_spec (h : Rep LI HI C r s) (x : wire.Subject) (m : Slice U8) (hm : m.val.length < 2 ^ 32)
    (hx : x.len.val ≤ m.val.length) (heard : alloc.vec.Vec U32) : core.Relay.cut LI HI r now x m heard ⦃ k =>
      k.map toKept = Spec.cut C now.nanos (toSubject x) m.val (nats heard.val) ⦄ := by
  have f := h.fixed.fits
  have hw := h.fixed.words
  have hu := usize_max hw
  have hs := f.size
  unfold core.Relay.cut Spec.cut
  simp only [bderef, bclone, bind_tc_ok, slice_eq]
  step with arrange_spec h m hm x.len hx as ⟨o, ho⟩
  simp only [toSubject, ← ho]
  rcases o with _ | ⟨body, copied⟩
  · simp
  have lb : body.val.length ≤ 2 ^ 40 := arranged_le f (by simp; omega) ho.symm
  simp only [branch_some, bind_tc_ok, Option.map_some, Option.bind_eq_bind, Option.bind_some]
  step with h.fixed.serves.frame body (by omega) as ⟨o, ho⟩
  rw [← ho]
  rcases o with _ | fr
  · simp
  have lf : fr.val.length ≤ 2 ^ 40 := f.layout.frame _ _ ho.symm lb
  simp only [branch_some, bind_tc_ok, Option.map_some, Option.bind_some]
  step as ⟨frame, hf⟩
  step with shape_spec h frame (by rw [hf]; omega) as ⟨o, ho⟩
  rw [← hf, ← ho]
  rcases o with _ | sh
  · simp
  obtain ⟨f1, f2, f3, f4, f5⟩ := f.layout.shape _ _ ho.symm
  simp only [toShape, nats, List.length_map] at f1 f2 f3 f4 f5
  have b1 : sh.signers.val.length * sh.part.val ≤ 2 ^ 17 * 2 ^ 32 := Nat.mul_le_mul f2 (by omega)
  rw [← hf] at lf
  simp only [branch_some, bind_tc_ok, Option.map_some, Option.bind_some, toShape, nats, List.length_map]
  step as ⟨i1, h1⟩
  simp only [vec_len_val] at h1
  step as ⟨stop, h2⟩
  step as ⟨i2, h3⟩
  step as ⟨i3, h4⟩
  refine spec_bind (Pₘ := fun b => b = true ↔
      (body.val.length = stop.val + sh.tail.val ∧ body.val.take sh.head.val = frame.val.take sh.head.val ∧
        body.val.drop stop.val = frame.val.drop (frame.val.length - sh.tail.val))) ?_ fun b hb => ?_
  · split
    · rename_i e
      have e : i2.val = i3.val := by rw [e]
      step as ⟨s3, h5⟩
      step as ⟨s5, h6⟩
      split
      · rename_i e'
        step as ⟨s7, h7⟩
        step as ⟨i4, h8⟩
        step as ⟨i5, h9⟩
        step as ⟨s9, h10⟩
        simp only [decide_eq_true_eq, h5, h6] at e'
        simp only [decide_eq_true_eq, h7, h10, h9, h8]
        simp only [List.slice, List.drop_zero, Nat.sub_zero] at e'
        exact ⟨fun c => ⟨by omega, e', c⟩, fun c => c.2.2⟩
      · rename_i e'
        simp only [decide_eq_true_eq, h5, h6, List.slice, List.drop_zero, Nat.sub_zero] at e'
        simp [e']
    · rename_i e
      have e : i2.val ≠ i3.val := fun c => e (UScalar.eq_of_val_eq c)
      simp only [spec_ok, Bool.false_eq_true, false_iff]
      omega
  rw [h2, h1] at hb
  cases b
  · have := mt hb.2 (by simp)
    simp only [Bool.false_eq_true, if_false, spec_ok, Option.map_none, guard, this]
    rfl
  have c := hb.1 rfl
  simp only [if_true, guard, c, and_self, Option.pure_def, Option.bind_some]
  step as ⟨parts, hp⟩
  have hp' : parts.val = (body.val.drop sh.head.val).take (sh.signers.val.length * sh.part.val) := by
    rw [hp, h2, h1]; simp
  have lp : parts.val.length = sh.signers.val.length * sh.part.val := by rw [hp']; simp; omega
  step with digests_spec hw h.fixed.hash f parts sh.signers.len sh.part (by simpa using f2) (by simp [lp])
    as ⟨ds, all, hd, ha⟩
  simp only [vec_len_val] at hd ha
  step as ⟨sub, hsub⟩
  step with list_digest_spec h.fixed.hash sub frame all.deref _ (by rw [deref_val, ha]) as ⟨v, hv⟩
  step as ⟨digest, hg⟩
  step as ⟨sub', hsub'⟩
  have e1 : sub.val = m.val.take x.len.val := by simp [hsub, List.slice]
  have lg : digest.val.length = C.size := by rw [hg, hv]; exact f.hash _
  step with encode_spec hw (.Announce sub' frame digest) (by
    simp only [toMessage, Spec.Message.encode, List.length_append, List.length_cons, hsub', List.length_take]; omega)
    as ⟨an, han⟩
  step as ⟨i5, h5⟩
  refine spec_bind (Pₘ := fun i6 : Usize => i6.val = if copied then body.val.length else 0) ?_ fun i6 h6 => ?_
  · cases copied <;> simp [bytes.bytes.Bytes.len]
  have : i6.val ≤ 2 ^ 40 := by rw [h6]; split <;> omega
  step as ⟨i7, h7⟩
  simp only [Option.map_some, toKept, Option.some.injEq, Spec.Kept.mk.injEq, hg, hv, e1, hd, hp', han, toMessage, hsub',
    h7, h5, h6, nats]
  simp [c.1]

end Refine.ChainRelay
