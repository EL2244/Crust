import Refine.Pingo.Proof.Steps
import Refine.PingoHelped.Proof.Steps.Toss
import Refine.PingoHelped.Proof.Steps.Commit
import Refine.PingoHelped.Proof.Steps.Score
import Refine.PingoHelped.Proof.Steps.Answer
import Refine.PingoHelped.Proof.Steps.Reveal
import Refine.PingoHelped.Proof.Steps.Prove
import Refine.PingoHelped.Proof.Steps.Roots
/-! # All calls of a signer -/
noncomputable section
namespace Refine.PingoHelped
open Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
variable {Γ : Family}

theorem name_step [glaze_helped.Ext] (hx : Laws) (hw : Words64) (key : alloc.sync.Arc glaze_helped.key.Key) {K : Signer Γ} (hk : IsKey key.val K) (O live)
    (x : Slice U8) (most : engine.Layout) (fresh) : Runs (glaze_helped.session.Pool.name key x most fresh)
      (K.opens (most.blocks.val, most.attempts.val) (bytes fresh.val) (bytes x.val)).run (Res fun r y => bytes r.2.val = y.1.1 ∧
        let ℓ := y.1.2.1; (0 < ℓ.1 * ℓ.2 ∧ ℓ.1 * ℓ.2 ≤ 2 ^ 16 ∧ ℓ.1 < 2 ^ 16 ∧ ℓ.2 < 2 ^ 16) ∧
          Stands { K with blocks := ℓ.1, size := ℓ.2 } O live key.val r.1 y.1.2.2) := by
  have f := hk.group.facts
  have sl := hk.group.signers_length
  have m64 := hw.max
  have len : key.val.set.val.length = Γ.row.T := by rw [← sl.1, ← hk.set.1, nats_length]
  have len' : key.val.active.val.length = K.active.length := by rw [← hk.set.2.1, nats_length]
  unfold glaze_helped.session.Pool.name Signer.opens
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, run_bind, run_get, Option.bind_eq_bind, Option.bind_some]
  refine Runs.step ?_; step with reader_new_spec as ⟨r, _, l0⟩
  refine Runs.step ?_; step as ⟨i1, h1⟩
  rw [show 2 * Γ.row.T = i1.val by simp at h1; omega]
  refine (take_reads l0 i1).bind (fun _ r2 _ s2 _ _ l2 _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine (number_reads l2).bind (fun a r4 _ s4 _ ⟨ea, la⟩ l4 _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine (number_reads l4).bind (fun b r6 _ s6 _ ⟨eb, lb⟩ l6 _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  subst ea eb
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Runs.step ?_; step as ⟨i3, h3⟩
  rw [show 2 * K.active.length = i3.val by simp at h3; omega]
  refine (take_reads l6 i3).bind (fun _ r8 _ s8 _ _ l8 _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_done]
  refine Runs.step ?_; step with done_spec l8 as ⟨d, hd⟩
  subst hd
  split
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [branch_ok, bind_tc_ok, Option.bind_some, run_need]
  have : a.val * b.val < 2 ^ 32 := by nlinarith
  refine Runs.step ?_; step as ⟨n, hn⟩
  refine Runs.step ?_
  step with own_request_spec hw key.val.set.deref key.val.active.deref ⟨a, b⟩ (by simp [len]; omega) (by simp [len']; omega) as ⟨v, hv⟩
  rw [deref_val, deref_val, hk.set.1, hk.set.2.1] at hv
  replace hv : bytes v.val = K.request a.val b.val := hv
  have ne : Shared0Slice.Insts.CoreCmpPartialEqVec.ne Global core.cmp.PartialEqU8 x v = ok (!decide (x.val = v.val)) := by
    unfold Shared0Slice.Insts.CoreCmpPartialEqVec.ne core.cmp.sameList
    split
    · rw [core.cmp.listEq_lawful _ (fun x y => by simp [core.cmp.impls.PartialEqU8.eq, liftFun2])]; simp
    · have : x.val ≠ v.val := fun e => by simp_all
      simp [this]
  have most' : params.MOST_ATTEMPTS ⦃ m => m.val = 2 ^ 16 ⦄ := by
    unfold params.MOST_ATTEMPTS
    have w : System.Platform.numBits = 64 := hw
    step as ⟨m, hm, _⟩
    rw [hm, Usize.size, Usize.numBits, UScalarTy.numBits, w]; rfl
  rw [ne, bind_tc_ok, ← hv, ← hn]
  split
  · rename_i k
    rw [if_neg fun h => by simp [bytes_inj.1 h.1] at k]; exact Runs.ok rfl
  have same : x.val = v.val := by rename_i k; simpa using k
  have on := hk.group.plan.2.1
  simp only [glaze_helped.rows.Plan.impl.forms, bind_tc_ok]
  split
  · rw [if_neg fun h => by have := on.1 h.2.1; scalar_tac]; exact Runs.ok rfl
  have on' : K.online = true := on.2 (by scalar_tac)
  split
  · rw [if_neg fun h => by scalar_tac]; exact Runs.ok rfl
  refine Runs.step ?_; step with most' as ⟨m, hm⟩
  split
  · rw [if_neg fun h => by scalar_tac]; exact Runs.ok rfl
  split
  · rw [if_neg fun h => by scalar_tac]; exact Runs.ok rfl
  split
  · rw [if_neg fun h => by scalar_tac]; exact Runs.ok rfl
  have fine : 0 < n.val ∧ n.val ≤ 2 ^ 16 ∧ a.val ≤ most.blocks.val ∧ b.val ≤ most.attempts.val := by scalar_tac
  rw [if_pos ⟨by rw [same], on', fine⟩]
  refine Runs.some ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (bytes_spec hx _ (named' "pingo/fresh" (by simp)) _ (by simp)) fun y hy => ?_
  step as ⟨z, hz⟩
  simp only [to_vec_eq, bind_tc_ok, spec_ok]
  have e : bytes z.val = read (stream cshake "pingo/fresh" [bytes fresh.val]) 0 32 := by rw [hz, hy]; simp [parts]
  refine ⟨by simpa using e, hn ▸ fine.1, hn ▸ fine.2.1, la, lb, rfl, ⟨rfl, rfl⟩, rfl, e, ?_⟩
  show (bytes x.val).length < _
  have := input_length [] K.active
  simp only [input, List.nil_append, List.length_nil] at this
  rw [same, hv, Signer.request, List.length_append, request_length]; omega

theorem approve_step [glaze_helped.Ext] {key : glaze_helped.key.Key} {K : Signer Γ} {O live} (c : Ctx key K O live) {p s} (h : Stands K O live key p s)
    (x : Slice U8) (a : glaze_helped.session.Approval) : Runs (glaze_helped.session.Pool.approve p x a) (Refine.Pingo.described (bytes key.group.val.did.val) (bytes a.did.val)
      (K.approve (bytes a.kid.val) (nats a.set.val) a.party.val (bytes a.ctx.val) (bytes a.message.val) (bytes x.val)) s) (Gave (Stands K O live key)) := by
  have hk := c.isKey
  have e : p.key.val = key := h.1
  have full (v : alloc.vec.Vec Usize) : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Usize) v () = ok (alloc.vec.Vec.deref v) := by
    simp [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice.index, alloc.vec.Vec.deref, Slice.eq_iff]; rfl
  have same (u v : Slice Usize) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqUsize u v = ok (decide (nats u.val = nats v.val)) := by
    obtain ⟨r, q, g⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqUsize u v fun x y => by simp)
    rw [q, Bool.eq_iff_iff.2 (g.trans ((Slice.eq_iff u v).trans
      (((List.map_injective_iff.2 fun _ _ h => UScalar.eq_of_val_eq h).eq_iff).symm.trans decide_eq_true_iff.symm)))]
    rfl
  have n8 (u v) := ne_of_eq (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqU8) (slice_eq u v)
  have nu (u v) := ne_of_eq (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqUsize) (same u v)
  have no (f : ¬ K.For (bytes a.kid.val) (nats a.set.val) a.party.val) : Runs (ok (.Err .Refused, p))
      (K.approve (bytes a.kid.val) (nats a.set.val) a.party.val (bytes a.ctx.val) (bytes a.message.val) (bytes x.val) s) (Gave (Stands K O live key)) := by
    rw [Signer.approve, if_neg f]; exact Runs.ok ⟨rfl, h⟩
  unfold glaze_helped.session.Pool.approve
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, Nm.full_index, full, e]
  rw [show core.cmp.PartialEq.ne.trait_default _ a.did.to_slice key.group.val.did.to_slice = _ from n8 _ _, bind_tc_ok]
  simp only [Array.val_to_slice, Bool.not_eq_true', decide_eq_false_iff_not]
  split
  · rename_i n; rw [Refine.Pingo.described, if_neg fun f => n (bytes_inj.1 f)]; exact Runs.ok ⟨rfl, h⟩
  rename_i n0
  rw [Refine.Pingo.described, if_pos (show bytes a.did.val = bytes key.group.val.did.val by rw [not_not.1 n0])]
  rw [show core.cmp.PartialEq.ne.trait_default _ a.kid.to_slice key.group.val.kid.to_slice = _ from n8 _ _, bind_tc_ok]
  simp only [Array.val_to_slice, Bool.not_eq_true', decide_eq_false_iff_not]
  split
  · rename_i n; exact no fun f => n (bytes_inj.1 (f.1.trans hk.group.names.1.symm))
  rename_i n1
  rw [show core.cmp.PartialEq.ne.trait_default _ a.set.deref key.set.deref = _ from nu _ _, bind_tc_ok]
  simp only [deref_val, hk.set.1, Bool.not_eq_true', decide_eq_false_iff_not]
  split
  · rename_i n; exact no fun f => n f.2.1
  rename_i n2
  refine Runs.step ?_; step with (Ctx.party_spec c) as ⟨i, hi⟩
  split
  · rename_i n; exact no fun f => by have := f.2.2; scalar_tac
  · rename_i n
    rw [Signer.approve, if_pos ⟨by rw [not_not.1 n1]; exact hk.group.names.1, not_not.1 n2, by scalar_tac⟩]
    refine Runs.step ?_; step with mu_spec' as ⟨mu, hmu⟩
    rw [deref_val, deref_val, hk.group.names.2] at hmu
    rw [← hmu]
    exact reveal_step c h x true mu
theorem help_step [glaze_helped.Ext] {key : glaze_helped.key.Key} {K : Signer Γ} {O live} (c : Ctx key K O live) {p s} (h : Stands K O live key p s)
    (x : Slice U8) : Runs (glaze_helped.session.Pool.help p x) (K.help (bytes x.val) s) (Gave (Stands K O live key)) :=
  reveal_step c h x false none

theorem refines : Refines := by
  intro _ hw Γ key K O live hk hm
  have hx := laws hw
  refine ⟨fun ℓ p s => (0 < ℓ.1 * ℓ.2 ∧ ℓ.1 * ℓ.2 ≤ 2 ^ 16 ∧ ℓ.1 < 2 ^ 16 ∧ ℓ.2 < 2 ^ 16) ∧
    Stands { K with blocks := ℓ.1, size := ℓ.2 } O live key.val p s, name_step hx hw key hk O live, ?_⟩
  rintro ℓ p s ⟨hℓ, h⟩
  have c : Ctx key.val { K with blocks := ℓ.1, size := ℓ.2 } O live :=
    ⟨hx, hw, ⟨⟨hk.group.row, hk.group.plan, hk.group.engine, hk.group.names⟩, hk.set, hk.seeds, hk.pairs, hk.turns⟩, hm,
      hℓ.1, hℓ.2.1, hℓ.2.2.1, hℓ.2.2.2⟩
  have g {x y} (h : Runs x y (Gave (Stands { K with blocks := ℓ.1, size := ℓ.2 } O live key.val))) :
      Runs x y (Gave fun p s => (0 < ℓ.1 * ℓ.2 ∧ ℓ.1 * ℓ.2 ≤ 2 ^ 16 ∧ ℓ.1 < 2 ^ 16 ∧ ℓ.2 < 2 ^ 16) ∧
        Stands { K with blocks := ℓ.1, size := ℓ.2 } O live key.val p s) := h.mono fun _ _ _ h => ⟨h.1, hℓ, h.2⟩
  exact ⟨fun x => ⟨g (start_step c h x), g (coins_step c h x), g (toss_step c h x), (ready_step c h x).mono fun _ _ _ h => ⟨h.1, hℓ, h.2⟩,
      fun f => ⟨g (roots_step c h x f), g (commit_step c h x f), g (score_step c h x f)⟩, fun a => g (approve_step c h x a),
      g (help_step c h x), g (prove_step c h x), g (answer_step c h x)⟩,
    fun b => ⟨spec_mono (ahead_step c h b) fun _ h => ⟨h.1, hℓ, h.2⟩, spec_mono (close_step c h b) fun _ h => ⟨hℓ, h⟩⟩,
    by have := due_step c h; cases s <;> exact this⟩

end Refine.PingoHelped
