import Refine.GlazeKeygen.Proof.Store.Record
/-! # Load -/
noncomputable section
namespace Refine.GlazeKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_keygen
open Common (Bytes Fq q)
open Refine.Mldsa (Gives read)
open Refine.Glaze (Runs Words64 Flow Ints Vec ip strs text keyOf setting label cshake two IsListed)
open Refine.Pingo (P Crypto Obeys Res lex hashed slice Doing Reading Left)
open Refine.Pingo.Kg (Hx Has links)
open pingo (Abort)
open List (range)
open Refine.Pingo (run_bind run_need run_map run_pure run_orElse run_take run_done run_num run_within branch_ok branch_err residual_err)
open ControlFlow
namespace Sto
variable [pingo.Keys] (hw : Words64)
include hw
/-- body cuts the kept bytes in three and tests (G9). -/
theorem body_spec {s : store.Store} {x} (h : IsRecord s.record x) (record body tag : Bytes) (e : text s.kept.val = record ++ body ++ tag)
    (l1 : record.length = x.bytes.length) (l3 : tag.length = 32) : s.body ⦃ r =>
      if kidOf record = x.kid ∧ tag = tagOf x.kid s.i.val body then ∃ a b y, r = .Ok (Std.Array.make 2#usize [a, b], y) ∧
        bytes a.val = slice record 64 1 ∧ bytes b.val = slice record 64 3 ∧ bytes y.val = body else r = .Err .Test ⦄ := by
  have f := centred_le h.setup.cls.facts; have pv := packed_val; have nv := names_val
  have op : x.s.opening = 736 * (x.s.c.centred + x.s.c.par.k) + 32 := rfl
  have l0 := h.names.2.2
  have lk : s.kept.val.val.length = record.length + body.length + 32 := by
    have := congrArg List.length e
    simpa [text, l3, add_assoc] using this
  have ek : bytes s.kept.val.val = record ++ body ++ tag := e
  unfold store.Store.body
  refine spec_bind h.setup.opened fun o ho => ?_
  step as ⟨i1, e1⟩
  step as ⟨fr, e2⟩
  have e2 : fr.val = record.length := by rw [e2, e1, ho, pv, nv, l1, l0, op]; omega
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step as ⟨up, e3⟩
  have e3 : up.val = record.length + body.length := by rw [e3]; simp [lk]
  step as ⟨a, ea, _⟩
  step as ⟨b, eb, _⟩
  step as ⟨c, ec, _⟩
  have ea : bytes a.val = record := by
    rw [ea]; simp only [List.slice, List.drop_zero, Nat.sub_zero, bytes_take, ek, e2, List.append_assoc, List.take_left']
  have eb : bytes b.val = body := by
    rw [eb, List.slice, bytes_take, bytes_drop, ek, e2, e3, List.append_assoc, List.drop_left, Nat.add_sub_cancel_left, List.take_left]
  have ec : bytes c.val = tag := by rw [ec, bytes_drop, ek, e3, ← List.length_append, List.drop_left]
  step with Pingo.reader_new_spec a as ⟨r, _, hr⟩
  rw [ea] at hr
  refine spec_bind (take_ok hr 64#usize (by simp; omega)) ?_
  rintro ⟨_, r2⟩ ⟨_, rfl, -, h2⟩
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (arr_ok h2 64#usize (by simp; omega)) ?_
  rintro ⟨_, r3⟩ ⟨sid, rfl, es, h3⟩
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (take_ok h3 64#usize (by simp; omega)) ?_
  rintro ⟨_, r4⟩ ⟨_, rfl, -, h4⟩
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (arr_ok h4 64#usize (by simp; omega)) ?_
  rintro ⟨_, r5⟩ ⟨salt, rfl, et, -⟩
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair, Pingo.Nm.full_index, array_eq]
  refine spec_bind (kid_spec a) fun k ek' => spec_bind (tag_spec k s.i b) fun z ez => ?_
  have lc : c.val.length = 32 := by rw [← bytes_length, ec, l3]
  refine spec_bind (same_spec z.val.to_slice c (by simpa using lc.symm)) fun g hg => ?_
  rw [to_slice_val, ez, ek', ea, eb, ec] at hg
  have iff : kidOf record = x.kid ↔ k = s.record.kid := by rw [← ea, ← ek', ← h.names.1, arr_inj]
  by_cases d : kidOf record = x.kid
  swap
  · have : ¬ k = s.record.kid := iff.not.1 d
    by_cases q : g = true <;> simp [this, d, q]
  rw [d] at hg
  by_cases q : g = true
  · rw [if_pos q, if_pos (by simpa using iff.1 d), spec_ok, if_pos ⟨d, (hg.1 q).symm⟩]
    refine ⟨sid, salt, b, rfl, es, ?_, eb⟩
    rw [et, List.drop_drop, List.drop_drop]; rfl
  · rw [if_neg q, spec_ok, if_neg fun z => q (hg.2 z.2.symm)]
variable {C} (hC : Obeys C)
include hC
theorem load_more (desc stored cert : Slice U8) (kid) (i : Usize) : Does (store.load desc (kid, i) stored cert)
    (loaded C (bytes desc.val) (bytes kid.val) i.val (bytes cert.val)) (bytes stored.val) IsStore := by
  unfold Does store.load loaded
  rw [run_bind]
  refine Pingo.An.doing_bind (read_does hC hw desc) _ (fun x s h => ?_) fun e => by simp only [branch_err, bind_tc_ok, residual_err]; exact refuse _
  have f := centred_le h.cls.facts; have pv := packed_val; have nv := names_val
  have op : s.opening = 736 * (s.c.centred + s.c.par.k) + 32 := rfl
  have mx := Pingo.Words64.max hw
  simp only [branch_ok, bind_tc_ok]
  unfold store.loaded
  simp only [uncurry_apply_pair]
  refine Glaze.Runs.step ?_; step with Pingo.reader_new_spec stored as ⟨r, _, hr⟩
  rw [run_bind]
  refine (Pingo.number_reads hr).bind (fun j r1 j' s1 _ ⟨hj, lj⟩ h1 n1 => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact refuse e
  have n0 : 2 ≤ stored.val.length ∧ s1 = (bytes stored.val).drop 2 := by
    clear hj lj h1
    rw [run_num] at n1
    split at n1 <;> cases n1
    exact ⟨by simpa using ‹2 ≤ (bytes stored.val).length›, rfl⟩
  subst hj
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Glaze.Runs.step (spec_mono h.opened fun o ho => ?_)
  refine Glaze.Runs.step ?_; step as ⟨i2, e2⟩
  refine Glaze.Runs.step ?_; step as ⟨i3, e3⟩
  have e3 : i3.val = 256 + s.opening := by rw [e3, e2, ho, pv, nv, op]; omega
  rw [run_bind, ← e3]
  refine (Pingo.take_reads h1 i3).bind (fun a r2 a' s2 _ ⟨ha, la⟩ h2 n2 => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact refuse e
  subst ha
  have n2 := Pingo.Kg.took n2
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
  refine Glaze.Runs.step (spec_mono h.cls.n fun n hn => ?_)
  by_cases c : j.val < s.c.N
  swap
  · rw [if_pos (by scalar_tac), if_neg fun z => c z.1]; exact refuse _
  rw [if_neg (by scalar_tac)]
  by_cases c' : j.val = i.val
  swap
  · rw [if_pos (by simpa [UScalar.eq_equiv] using c'), if_neg fun z => c' z.2]; exact refuse _
  rw [if_neg (by simpa [UScalar.eq_equiv] using c'), if_pos ⟨c, c'⟩]
  dsimp only
  refine Glaze.Runs.step (spec_mono (h.body j c hw) fun i5 ⟨e5, l5⟩ => ?_)
  refine Glaze.Runs.step ?_; step as ⟨i6, e6⟩
  have e6 : s.c.body j.val + 32 = i6.val := by rw [e6, e5]
  rw [e6, ← Option.bind_eq_bind]
  refine (Pingo.take_reads h2 i6).bind (fun t r3 t' s3 _ ⟨ht, lt⟩ h3 n3 => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact refuse e
  have n3 := Pingo.Kg.took n3
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_done, Option.bind_eq_bind, Option.bind_some]
  refine Glaze.Runs.step (spec_mono (Pingo.done_spec h3) ?_)
  rintro _ rfl
  by_cases d : s3 = []
  swap
  · rw [if_neg d, if_neg d]; simp only [branch_err, bind_tc_ok, residual_err]; exact refuse _
  rw [if_pos d, if_pos d]
  subst d
  simp only [branch_ok, bind_tc_ok]
  refine Glaze.Runs.step ?_; step as ⟨i8, _⟩
  refine Glaze.Runs.step (spec_mono (space_spec U8 i8) ?_)
  rintro _ ⟨v, rfl, ev⟩
  simp only [branch_ok, bind_tc_ok, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
  refine Glaze.Runs.step ?_; step as ⟨u, eu, _⟩
  refine Glaze.Runs.step (spec_mono (extend_spec v u (by rw [ev]; simp)) fun w ew => ?_)
  rw [← Option.bind_eq_bind]
  refine Pingo.An.doing_bind (certified_does hw hC h kid a cert) [] (fun g y ⟨hg, _, e1, e2, e3⟩ => ?_) fun e => by
    simp only [branch_err, bind_tc_ok, residual_err]; exact refuse e
  dsimp only at n2 n3
  have lb : (t'.take (s.c.body j.val)).length = s.c.body j.val := by rw [List.length_take]; omega
  have ew : text w = y.bytes ++ t'.take (s.c.body j.val) ++ t'.drop (s.c.body j.val) := by
    rw [List.append_assoc, List.take_append_drop, e2, text, ew, ev, List.nil_append, eu, bytes_drop, ← n0.2, n2, n3, List.append_nil]
  simp only [branch_ok, bind_tc_ok, run_need, Option.bind_eq_bind, Option.bind_some]
  refine Glaze.Runs.step (spec_mono (body_spec hw (s := ⟨g, j, ⟨w⟩⟩) hg _ _ _ ew rfl (by rw [List.length_drop]; omega)) fun z hz => ?_)
  rw [e3] at hz
  by_cases q : t'.drop (s.c.body j.val) = tagOf (bytes kid.val) j.val (t'.take (s.c.body j.val))
  · rw [if_pos ⟨e3, q⟩] at hz
    obtain ⟨_, _, _, rfl, -⟩ := hz
    rw [if_pos q]
    simp only [branch_ok, bind_tc_ok]
    exact Glaze.Runs.ok ⟨hg, ⟨rfl, by rw [Store.c, e1]; exact c⟩, by rw [ew, q, e3], by rw [Store.c, e1]; exact lb⟩
  · rw [if_neg fun z => q z.2] at hz
    subst hz
    rw [if_neg q]
    simp only [branch_err, bind_tc_ok, residual_err]; exact refuse _
end Sto

end Refine.GlazeKeygen
