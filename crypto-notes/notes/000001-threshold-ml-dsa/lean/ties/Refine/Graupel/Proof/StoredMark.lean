import Refine.Graupel.Proof.Stored
import Refine.Graupel.Proof.Approve
/-! # The mark, the test of a key file and the labels -/
noncomputable section
namespace Refine.Graupel.Stored
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust graupel Fips204.Keccak
open Hash Residues Refine.GraupelFhe

theorem id_spec (g : key.GroupKey) : @key.GroupKey.id own g ⦃ d => bytes d.val = keyId g ⦄ := by
  unfold key.GroupKey.id
  step as ⟨v, ev⟩
  refine spec_mono (key_id v.deref (by rw [Slice.length, deref_val, ← bytes_length, ev, Keys.groupBytes_length]; omega)) fun d hd => ?_
  rw [hd, deref_val, ev, keyId]
theorem value {m : Result Usize} {c : Usize} (h : m ⦃ r => r.val = c.val ⦄) : m = .ok c :=
  let ⟨_, e, h⟩ := spec_imp_exists h; e.trans (congrArg _ (UScalar.eq_of_val_eq h))
theorem set_head {α : Type} (l s : List α) (h : s.length ≤ l.length) : l.setSlice! 0 s = s ++ l.drop s.length := by
  simp [List.setSlice!, h, List.take_of_length_le]
theorem set_after {α : Type} (a l s : List α) (h : s.length ≤ l.length) : (a ++ l).setSlice! a.length s = a ++ s ++ l.drop s.length := by
  simp [List.setSlice!, h, List.take_of_length_le, List.drop_append]
theorem name_spec (k : key.KeyShare) : @mark.name own k ⦃ a => bytes a.val = nameOf k ⦄ := by
  unfold mark.name key.KeyShare.impl.party key.KeyShare.impl.group key.KeyShare.impl.committee
  simp only [bind_tc_ok, lift]
  step as ⟨s, back, es, ls, eb⟩
  step with id_spec as ⟨d, ed⟩
  step as ⟨s2, e2⟩
  step as ⟨s3, back1, es3, ls3, eb1⟩
  step as ⟨s5, e5⟩
  have ld : d.val.length = 64 := d.property
  have lc : k.committee.val.length = 64 := k.committee.property
  rw [eb1, eb, e5, e2, to_slice_val, to_slice_val, Array.repeat_val, set_head _ _ (by simp [ld]), ld, List.drop_replicate]
  have := set_after d.val (.replicate ((129#usize : Usize).val - 64) k.party) k.committee.val (by simp [lc])
  rw [ld] at this
  rw [this, lc, List.drop_replicate, bytes_append, bytes_append, ed]
  rfl
theorem mark_spec (c : Slice U8) (hc : c.val.length = 32) (a b : Std.Array U8 64#usize) (p : U8) : hash.mark c a b p ⦃ y => bytes y.val =
    List.ofFn (start (kmacXof256 (bytes c.val) (parts [bytes a.val, bytes b.val, two p.val]) (ascii "graupel/mark")) 32) ⦄ := by
  unfold hash.mark
  rw [e_new, e_with, e_two, e_kmac, e_bytes]
  simp only [lift, bind_tc_ok]
  step with new_spec as ⟨p0, h0⟩
  step with with_spec _ a.to_slice h0 (by simp) rfl (by simp) as ⟨p1, h1⟩
  step with with_spec _ b.to_slice h1 (by simp) rfl (by simp) as ⟨p2, h2⟩
  step with number_spec (UScalar.cast .Usize p) (by scalar_tac) as ⟨n, en⟩
  step with with_spec _ n.to_slice h2 (by simp) rfl (by simp) as ⟨p3, h3⟩
  have key : Are c.val (fix 32 (bytes c.val)) := (ofFn_fix _ _ (by rw [bytes_length, hc])).symm
  step with kmac_spec c hash.label.MARK _ "graupel/mark" _ key h3 (by unfold hash.label.MARK; decide) (by decide) as ⟨t, ht⟩
  refine spec_mono (bytes_spec _ t ht) fun y hy => ?_
  rw [hy, ← key, to_slice_val, to_slice_val, to_slice_val, en, show (UScalar.cast .Usize p).val = p.val by scalar_tac]
  rfl
theorem full (a : Std.Array U8 32#usize) : core.array.Array.index (core.ops.index.IndexSlice
    (core.slice.index.SliceIndexRangeFullSlice U8)) a () = .ok a.to_slice := rfl
theorem named_spec (k : key.KeyShare) : @mark.named own k ⦃ a => bytes a.val = markOf k ⦄ := by
  have n : mark.NAME = .ok 129#usize := value (by unfold mark.NAME; step*)
  unfold mark.named key.KeyShare.impl.party key.KeyShare.impl.group key.KeyShare.impl.committee key.KeyShare.impl.coin_key
  simp only [bind_tc_ok, lift, n, zz_get, full]
  step with id_spec as ⟨d, ed⟩
  step as ⟨s, back, es, ls, eb⟩
  step with name_spec as ⟨a, ea⟩
  step as ⟨s2, e2⟩
  step as ⟨s3, back1, es3, ls3, eb1⟩
  step with mark_spec k.coin_key.val.to_slice (by simp) as ⟨m, em⟩
  step as ⟨s6, e6⟩
  have la : a.val.length = 129 := a.property
  have lm : m.val.length = 32 := m.property
  rw [eb1, eb, e6, e2, to_slice_val, to_slice_val, Array.repeat_val, set_head _ _ (by rw [la, List.length_replicate]; decide), la, List.drop_replicate]
  have := set_after a.val (.replicate ((161#usize : Usize).val - 129) 0#u8) m.val (by rw [lm, List.length_replicate]; decide)
  rw [la] at this
  rw [this, lm, List.drop_replicate, bytes_append, bytes_append, ea, em, ed, to_slice_val]
  exact List.append_nil _
theorem marks : Marks := fun k => by
  refine ⟨name_spec k, ?_, fun x => ?_⟩
  · unfold mark.to_store key.KeyShare.marked
    simp only [bind_tc_ok]
    split
    · step with named_spec as ⟨a, ea⟩
      exact ⟨a, rfl, ea⟩
    · exact (spec_ok _).2 rfl
  · unfold mark.restore key.KeyShare.set_mark
    step with named_spec as ⟨a, ea⟩
    simp only [lift, bind_tc_ok]
    step with equal_spec as ⟨b, hb⟩
    rw [← ea]
    split
    · exact (spec_ok _).2 (by rw [if_pos (by rw [hb.1 ‹_›, to_slice_val])])
    · exact (spec_ok _).2 (by rw [if_neg fun e => ‹¬ _› (hb.2 ((bytes_injective e).trans (to_slice_val _).symm))])

theorem holds_spec (pk : Std.Array U8 1952#usize) (table : Std.Array U8 64#usize) (x : Slice U8) :
    @ext.key_file_holds own pk table x ⦃ b => (b ↔ IsKeyFile (bytes pk.val) (bytes table.val) (bytes x.val)) ⦄ := by
  have n : key.REPORT_BYTES = .ok 2218#usize := value (by unfold key.REPORT_BYTES; step*)
  have f1 : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) pk () = .ok pk.to_slice := rfl
  have f2 : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8)) table () =
    .ok table.to_slice := rfl
  unfold ext.key_file_holds fips.SIGNATURE_BYTES fips.PK_BYTES fips.SET
  simp only [n, f1, f2, bind_tc_ok, slice_eq, lift]
  step as ⟨i2, e2⟩
  split
  · exact (spec_ok _).2 ⟨nofun, fun h => by have := h.1; rw [bytes_length] at this; scalar_tac⟩
  have len : x.val.length = 2218 + 3309 := by scalar_tac
  step as ⟨report, er, lr⟩
  step as ⟨sig, es, ls⟩
  step as ⟨i5, e5⟩
  step as ⟨a, ea⟩
  step as ⟨i6, e6⟩
  step as ⟨nk, enk, lnk⟩
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  step as ⟨nt, ent, lnt⟩
  have part (a b : ℕ) (h : a + b ≤ 2218) : bytes (List.slice a (a + b) report.val) = ((bytes x.val).drop a).take b := by
    rw [er, List.slice, List.slice, Nat.add_sub_cancel_left, List.drop_zero, Nat.sub_zero, List.drop_take, List.take_take,
      min_eq_left (by omega), bytes_take, bytes_drop]
  have k1 : nk.val = pk.to_slice.val ↔ ((bytes x.val).drop 138).take 1952 = bytes pk.val := by
    rw [← part 138 1952 (by omega), enk, show a.val = 138 by omega, show i6.val = 138 + 1952 by omega, to_slice_val]
    exact ⟨congrArg _, fun e => bytes_injective e⟩
  have k2 : nt.val = table.to_slice.val ↔ ((bytes x.val).drop 2090).take 64 = bytes table.val := by
    rw [← part 2090 64 (by omega), ent, show i7.val = 2090 by omega, show i9.val = 2090 + 64 by omega, to_slice_val]
    exact ⟨congrArg _, fun e => bytes_injective e⟩
  split
  swap
  · exact (spec_ok _).2 ⟨nofun, fun h => absurd (decide_eq_true (k1.2 h.2.1)) ‹_›⟩
  rename_i c1
  split
  swap
  · exact (spec_ok _).2 ⟨nofun, fun h => absurd (decide_eq_true (k2.2 h.2.2.1)) ‹_›⟩
  rename_i c2
  have form : @session.key_file_form own report ⦃ v => bytes v.val = 255 :: sha3 64 (hashBytes ("graupel/report", [bytes report.val])) ⦄ := by
    have := usize_big
    unfold session.key_file_form
    have z (n : Usize) : (alloc.vec.Vec.with_capacity U8 n).val = [] := rfl
    step as ⟨v, ev⟩
    refine spec_bind (Hash.report report (by scalar_tac)) fun d hd => ?_
    simp only [lift, bind_tc_ok]
    have lv : v.val.length = 1 := by rw [ev, z]; rfl
    step as ⟨w, ew⟩
    rw [ew, ev, z, bytes_append, to_slice_val, ← ofFn_fixed 64 d.val (by simp), show Rust.fixed 64 d.val = _ from hd,
      ofFn_fix _ _ (by simp [sha3])]
    rfl
  step with form as ⟨v, ev⟩
  refine spec_mono (Refine.Mldsa.verify_internal_spec .MlDsa65 pk.to_slice v.deref sig) fun b hb => hb.trans ?_
  rw [to_slice_val, deref_val, ev, es, bytes_drop, er, List.slice, List.drop_zero, Nat.sub_zero, bytes_take]
  exact ⟨fun h => ⟨by rw [bytes_length, len], k1.1 (of_decide_eq_true c1), k2.1 (of_decide_eq_true c2), h⟩, fun h => h.2.2.2⟩
theorem order_spec (pk table) (x : Slice U8) : @stored.file_order own pk table x ⦃ o => o.map (·.val) =
    if IsKeyFile (bytes pk.val) (bytes table.val) (bytes x.val) then some (number ((bytes x.val).take 8)) else none ⦄ := by
  unfold stored.file_order
  step with holds_spec as ⟨b, hb⟩
  split
  swap
  · exact (spec_ok _).2 (by rw [if_neg fun h => ‹¬ _› (hb.2 h)]; rfl)
  have h := hb.1 ‹_›
  have len : x.val.length = 2218 + 3309 := by rw [← bytes_length]; exact h.1
  simp only [Array.to_slice_mut, lift, bind_tc_ok]
  step as ⟨s, es, ls⟩
  step as ⟨s2, e2⟩
  rw [if_pos h, Option.map_some, u64_from_le, Array.from_slice_val _ _ (by rw [e2]; exact ls), e2, es, List.slice, List.drop_zero,
    Nat.sub_zero, bytes_take]
theorem committee_spec (t : U8) : hash.committee t 0#u64 (Std.Array.empty (alloc.vec.Vec U8)).to_slice ⦃ d =>
    bytes d.val = sha3 64 (hashBytes ("graupel/committee", [two t.val, two 0, le 8 0])) ⦄ := by
  unfold hash.committee hash.committee_loop
  rw [e_new, e_number, e_part, e_sha3]
  simp only [lift, bind_tc_ok]
  step with new_spec as ⟨p0, h0⟩
  step with parts_number_spec _ (UScalar.cast .Usize t) h0 (by simp) (by scalar_tac) as ⟨p1, h1⟩
  step with parts_number_spec _ (Std.Array.empty (alloc.vec.Vec U8)).to_slice.len h1 (by simp) (by decide) as ⟨p2, h2⟩
  step with part_spec _ (core.num.U64.to_le_bytes 0#u64).to_slice h2 (by simp) (y := le 8 0)
    (by rw [to_slice_val, u64_to_le]; rfl) (by simp) as ⟨p3, h3⟩
  have loop := index_loop (fun (x : core.ops.range.Range Usize × graupel_hash.wire.Parts) =>
      hash.committee_loop.body (Std.Array.empty (alloc.vec.Vec U8)).to_slice x.1 x.2)
    (fun _ q => q = p3) (fun q => q = p3) 0#usize (Std.Array.empty (alloc.vec.Vec U8)).to_slice.len p3 (by simp) rfl
    (fun k _ _ _ hk => absurd hk (by simp)) fun it it' q e hq => by
      simp only [hash.committee_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hq⟩
  step with loop as ⟨p4, h4⟩
  subst h4
  refine spec_mono (sha3_spec _ _ "graupel/committee" h3 (by unfold hash.label.COMMITTEE; decide) (by decide)) fun d hd => ?_
  rw [hd]
  simp
theorem retires : Retires := by
  refine ⟨order_spec, fun k x => ?_⟩
  unfold stored.KeyShare.retired_by
  step with order_spec as ⟨o, ho⟩
  simp only [lift, bind_tc_ok]
  step with committee_spec as ⟨d, ed⟩
  simp only [array_ne, bind_tc_ok]
  rw [← ed]
  have ne : bytes k.committee.val ≠ bytes d.val ↔ k.committee ≠ d :=
    not_congr ⟨fun e => Std.Array.ext _ _ (bytes_injective e), fun e => by rw [e]⟩
  split
  swap
  · exact (spec_ok _).2 ⟨nofun, fun h => absurd (decide_eq_true (ne.1 h.2.2)) ‹_›⟩
  have c := ne.2 (of_decide_eq_true ‹_›)
  have gt (a b : Option U64) : core.cmp.PartialOrd.gt.trait_default (core.option.Option.Insts.CoreCmpPartialOrdOption
      core.cmp.PartialOrdU64) a b = core.cmp.PartialOrd.gt_body (core.option.Option.Insts.CoreCmpPartialOrdOption.partial_cmp
      core.cmp.PartialOrdU64) a b := rfl
  rw [gt, core.cmp.PartialOrd.gt_body]
  cases o with
  | none =>
    simp only [core.option.Option.Insts.CoreCmpPartialOrdOption.partial_cmp, bind_tc_ok]
    refine (spec_ok _).2 ⟨by simp, fun h => ?_⟩
    rw [if_pos h.1] at ho; cases ho
  | some v =>
    split at ho
    swap
    · cases ho
    have e : v.val = number ((bytes x.val).take 8) := Option.some.inj ho
    rw [← e]
    simp only [core.option.Option.Insts.CoreCmpPartialOrdOption.partial_cmp, liftFun2, core.cmp.impls.PartialOrdU64.partial_cmp, bind_tc_ok]
    simp [compare_gt_iff_gt, c, ‹IsKeyFile ..›]

theorem apart : Apart := by
  refine ⟨fun E x y hy => ?_, fun x => ?_⟩
  · cases x <;> simp only [hashInput, Option.mem_def, reduceCtorEq, Option.some.injEq, Option.dite_none_right_eq_some,
      Option.ite_none_right_eq_some] at hy <;> first | (subst hy; dsimp only; decide) | (obtain ⟨_, rfl⟩ := hy; dsimp only; decide)
  · rcases x with ⟨_, _, m, _⟩ | _ | _
    · cases m <;> (dsimp only [prfInput]; decide)
    all_goals dsimp only [prfInput]; decide
end Refine.Graupel.Stored
