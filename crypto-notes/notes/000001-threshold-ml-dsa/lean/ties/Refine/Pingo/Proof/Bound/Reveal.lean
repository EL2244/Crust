import Refine.Pingo.Proof.Bound.Take
import Refine.Pingo.Proof.Bound.Reveal.Gates
/-! # Reveal -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
namespace Bound
variable {Γ : Family} [Keys] [Kind] [Wait] {key : key.Key} {K : Signer Γ} {O : Outside} {live} (c : Ctx key K O live) {p s} (h : Stands K O live key p s)
include c h
theorem reveal_step (x : Slice U8) (a : session.Approval) : Runs (session.bound.Pool.reveal_for p x a) (described (bytes key.group.val.did.val) (bytes a.did.val)
    (revealFor K (bytes a.kid.val) (nats a.set.val) a.party.val (bytes a.ctx.val) (bytes a.message.val) (bytes x.val)) s) (Gave (Stands K O live key)) := by
  have hk := c.isKey
  have no (f : ¬ K.For (bytes a.kid.val) (nats a.set.val) a.party.val) : Runs (ok (.Err .Refused, p))
      (revealFor K (bytes a.kid.val) (nats a.set.val) a.party.val (bytes a.ctx.val) (bytes a.message.val) (bytes x.val) s) (Gave (Stands K O live key)) := by
    rw [revealFor, if_neg f]; exact Runs.ok ⟨rfl, h⟩
  have full (v : alloc.vec.Vec Usize) : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Usize) v () = ok (alloc.vec.Vec.deref v) := by
    simp [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice.index, alloc.vec.Vec.deref, Slice.eq_iff]; rfl
  have same (u v : Slice Usize) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqUsize u v = ok (decide (nats u.val = nats v.val)) := by
    obtain ⟨r, q, g⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqUsize u v fun x y => by simp)
    rw [q, Bool.eq_iff_iff.2 (g.trans ((Slice.eq_iff u v).trans
      (((List.map_injective_iff.2 fun _ _ h => UScalar.eq_of_val_eq h).eq_iff).symm.trans decide_eq_true_iff.symm)))]
    rfl
  have n8 (u v) := ne_of_eq (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) (slice_eq u v)
  have nu (u v) := ne_of_eq (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqUsize) (same u v)
  unfold session.bound.Pool.reveal_for
  simp only [Cm.arc, bind_tc_ok, h.1.1]
  refine Runs.step ?_; step with c.set_spec K.j _ c.isKey.set.2 as ⟨party, hparty⟩
  simp only [bind_tc_ok, Nm.full_index, full, n8, nu, deref_val, hk.set.1, Array.val_to_slice, Bool.not_eq_true', decide_eq_false_iff_not]
  split
  · rename_i n; rw [described, if_neg fun f => n (bytes_inj.1 f)]; exact Runs.ok ⟨rfl, h⟩
  rename_i n0
  rw [described, if_pos (show bytes a.did.val = bytes key.group.val.did.val by rw [not_not.1 n0])]
  split
  · rename_i n; exact no fun f => n (bytes_inj.1 (f.1.trans hk.names.1.symm))
  rename_i n1
  split
  · rename_i n; exact no fun f => n f.2.1
  rename_i n2
  split
  · rename_i n; exact no fun f => by have := f.2.2; scalar_tac
  rename_i n3
  rw [revealFor, if_pos ⟨by rw [not_not.1 n1]; exact hk.names.1, not_not.1 n2, by scalar_tac⟩]
  clear no hk
  obtain ⟨pool, ready, e⟩ | e : (∃ a b, p.plain.stage = .Ready a b) ∨ ∀ a b, p.plain.stage ≠ .Ready a b := by
    cases p.plain.stage <;> simp
  swap
  · have := unready h e (fun y tr _ b => reveal K y tr b (bytes a.ctx.val) (bytes a.message.val)) (bytes x.val)
    cases e' : p.plain.stage <;> first | exact this | exact (e _ _ e').elim
  obtain ⟨y, tr, m, hh, rfl⟩ := ready_of h e
  obtain ⟨hk, hl, -, rfl, -, late, -, -⟩ := parts h e
  rw [e]
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine block_frame c h e x _ _ rfl _ (fun a q s1 r => ⟨⟨s1⟩, rfl, by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]⟩) ?_ ?_
  · intro b s v
    simp only [reveal, run_bind, run_need, run_take]
    split_ifs <;> simp [run_throw]
    split <;> simp
  intro b u q s1 r s l tk
  have hu := tk.held
  have hq := tk.pid
  have f := c.facts
  have m64 := c.words.max
  have := c.size
  have act := c.row.1.active
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, reveal, Cm.arc, run_bind, run_need]
  refine Runs.step ?_
  step with Mldsa.mu_spec as ⟨o, ho1, ho2⟩
  rcases o with _ | mu
  · rw [if_neg (by simpa using ho1)]
    simp only [core.option.Option.ok_or, bind_tc_ok, branch_err, residual_err]
    exact Runs.ok ⟨_, rfl, rfl⟩
  have emu : bytes mu.val = Fips204.real.h (K.tr ++ format (bytes a.ctx.val, bytes a.message.val)) 64 := by
    rw [ho2 mu rfl, c.isKey.names.2]; simp [format, Fips204.integerToBytes]
  rw [if_pos (by simpa using ho1), ← emu]
  simp only [core.option.Option.ok_or, bind_tc_ok, branch_ok, Option.bind_eq_bind, Option.bind_some]
  have := c.turns
  refine Runs.step ?_; step as ⟨i1, h1⟩
  rw [show 64 * Γ.row.active = i1.val by omega]
  refine (take_reads l i1).bind (fun cms r5 v s5 _ ⟨ec, lc⟩ l5 _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨_, rfl, rfl⟩
  subst ec
  have sc : Short cms := by simp at lc; simp [lc]; omega
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Runs.step ?_; step as ⟨j1, g1⟩
  have sd48 : names.SD.val = 48 := by simp [names.SD]
  refine Runs.step ?_; step as ⟨j2, g2⟩
  generalize hh[b.val]! = z at hu
  cases u <;> cases z <;> (try exact hu.elim) <;> (try exact Runs.ok ⟨_, rfl, rfl⟩)
  · simp only [run_bind]
    refine (array_reads l5 64#usize).bind (fun sum r7 v s7 _ es l7 _ => ?_) fun e r' _ => ?_
    swap
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨_, rfl, rfl⟩
    subst es
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_done]
    refine Runs.step ?_; step with done_spec l7 as ⟨d, hd⟩
    subst hd
    split
    swap
    · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨_, rfl, rfl⟩
    simp only [branch_ok, bind_tc_ok]
    refine Runs.some ?_
    step with content_spec c.laws ready.tr b mu cms sum sc as ⟨ct, hct⟩
    step with gates_spec c b ct (alloc.vec.Vec.with_capacity U8 j2) rfl as ⟨out, hout, _⟩
    refine spec_bind (put_spec tk _) ?_
    rintro ⟨_, s2⟩ ⟨⟨w2, rfl, hw2⟩, hs2⟩
    exact (spec_ok _).2 ⟨out, _, w2, ⟨s2⟩, rfl, by rw [hout, hct], hw2, hs2, ⟨hu, hct⟩, by simp⟩
  · rename_i early drawn leaves a sd cm
    obtain ⟨u1, u2, u3, u4⟩ := hu
    simp only [run_bind]
    refine Runs.step ?_; step with Nm.cell_bytes_val as ⟨i2, h2⟩
    have := hl.2
    refine Runs.step ?_; step as ⟨i3, h3⟩
    rw [show K.size * 1920 = i3.val by rw [h3, h2, this]]
    refine (take_reads l5 i3).bind (fun padded r7 v s7 _ ⟨es, lp⟩ l7 _ => ?_) fun e r' _ => ?_
    swap
    · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨_, rfl, rfl⟩
    subst es
    have sp : Short padded := by
      have : padded.val.length = i3.val := by simpa using lp
      rw [h2] at h3
      show padded.val.length < _
      omega
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_done]
    refine Runs.step ?_; step with done_spec l7 as ⟨d, hd⟩
    subst hd
    split
    swap
    · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨_, rfl, rfl⟩
    simp only [branch_ok, bind_tc_ok, Option.bind_eq_bind, Option.bind_some, run_orElse]
    refine Runs.step ?_; step with (Ctx.turns_spec c) as ⟨n, hn⟩
    refine Runs.step ?_; step as ⟨turn, ht⟩
    rw [hn] at ht
    refine Runs.step ?_; step with c.own_slot b.val turn ht as ⟨o1, ho⟩
    obtain ⟨a0, e0⟩ := Option.isSome_iff_exists.1 ((c.slot_some b.val).2 u1.1)
    rw [e0] at ho ⊢
    obtain ⟨slot, rfl, hslot⟩ := Option.map_eq_some_iff.1 ho
    have := a0.2
    have lc' : cms.val.length = 64 * Γ.row.active := by simp at lc; omega
    simp only [core.option.Option.ok_or, bind_tc_ok, branch_ok, Option.elim, Option.bind_some, run_need]
    refine Runs.step ?_; step as ⟨i4, h4⟩
    refine Runs.step ?_; step as ⟨i5, h5⟩
    refine Runs.step ?_; step as ⟨i6, h6⟩
    refine Runs.step ?_; step as ⟨t, ht1, ht2⟩
    have et : bytes t.val = ((bytes cms.val).drop (64 * a0.val)).take 64 := by
      rw [ht1, ← bytes_drop, ← bytes_take, List.slice, h6, h5, h4, hslot]; simp
    rw [← et, ← u4]
    obtain ⟨eq, q8, g8⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 t drawn.cm.to_slice fun x y => by simp)
    rw [q8, bind_tc_ok]
    replace g8 : eq = true ↔ t.val = drawn.cm.val := by simpa [Slice.ext_iff] using g8
    by_cases ne : t.val = drawn.cm.val
    swap
    · rw [if_neg (g8.not.2 ne), if_neg (by simpa using ne)]; exact Runs.ok ⟨_, rfl, rfl⟩
    rw [if_pos (g8.2 ne), if_pos (by simpa using ne)]
    refine Runs.some ?_
    step with sum_spec c.laws q.pid b padded sp as ⟨g, hg⟩
    step with content_spec c.laws ready.tr b mu cms g sc as ⟨ct, hct⟩
    step with gates_spec c b ct (alloc.vec.Vec.with_capacity U8 j2) rfl as ⟨out, hout, lout⟩
    simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, Nm.full_index]
    step with covers_spec c party ct ⟨drawn.sd.val⟩ hparty as ⟨sd1, hsd⟩
    step with extend_spec out sd1.val.to_slice (by simp; omega) as ⟨out2, ho2⟩
    simp only [to_vec_eq, bind_tc_ok]
    refine spec_bind (put_spec tk _) ?_
    rintro ⟨_, s2⟩ ⟨⟨w2, rfl, hw2⟩, hs2⟩
    rw [hg, hq] at hct
    exact (spec_ok _).2 ⟨out2, .Bound early drawn ⟨ct, mu, ⟨cms⟩, ⟨padded⟩⟩, w2, ⟨s2⟩, rfl, by rw [ho2, bytes_append, to_slice_val, hout, hsd, hct, u3], hw2, hs2,
      ⟨u1, u2, hct, rfl, rfl, rfl, by simpa using lc', by rw [lp, h3, h2, hl.2]⟩, by simp⟩

end Bound
end Refine.Pingo
