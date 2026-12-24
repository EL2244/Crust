import Refine.PingoHelped.Proof.Dealt.Steps.Frame
import Refine.PingoHelped.Proof.Steps.Reveal
/-! # Reveal on dealt masks -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt
open dealt.engine (Engine)
open pingo (wire.Reader)
open ControlFlow

theorem approving_all {g G} (h : IsGroup g G) (V : U64) :
    (rows.Plan.all g.plan >>= fun w => rows.Plan.approving g.plan V w) ⦃ b => (b = true ↔ G.Admits V.val) ⦄ := by
  obtain ⟨t, n, -, -⟩ := h.sizes
  have base := h.row.2.1
  have op : rows.Plan.is_open g.plan = ok false := by
    unfold rows.Plan.is_open
    rw [base, if_neg (by scalar_tac)]
  unfold rows.Plan.all
  rw [base]
  simp only [bind_assoc]
  step with shl_one g.d.row.n (by omega) as ⟨a, ha⟩
  have : 1 ≤ a.val := ha ▸ Nat.one_le_two_pow
  step as ⟨s, hs⟩
  rw [ha, n] at hs
  unfold rows.Plan.approving
  simp only [op, bind_tc_ok, lift, Bool.false_eq_true, if_false]
  have sub : V &&& ~~~s = 0#u64 ↔ V.val < 2 ^ 25 := by
    have bits : ∀ i, (V &&& ~~~s).val.testBit i = (V.val.testBit i && (decide (i < 64) && !s.val.testBit i)) := fun i => by
      show (V.bv &&& ~~~s.bv).getLsbD i = (V.bv.getLsbD i && (decide (i < 64) && !s.bv.getLsbD i))
      rw [BitVec.getLsbD_and, BitVec.getLsbD_not]
    constructor
    · intro e
      refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
      have := bits i
      by_cases lt : i < 64
      · rw [e, hs, Nat.testBit_two_pow_sub_one] at this
        simpa [lt, show ¬ i < 25 by omega] using this
      · exact Nat.testBit_lt_two_pow ((show V.val < 2 ^ 64 from V.bv.isLt).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    · intro e
      refine UScalar.eq_of_val_eq (Nat.eq_of_testBit_eq fun i => ?_)
      rw [bits, hs, Nat.testBit_two_pow_sub_one]
      by_cases c : i < 25
      · simp [c]
      · simp [Nat.testBit_lt_two_pow (e.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 c)))]
  unfold Group.Admits
  split
  · rename_i c
    unfold rows.size
    step as ⟨n, hn⟩
    have : (UScalar.cast .Usize n).val = n.val := by simp
    simp only [decide_eq_true_eq, UScalar.eq_equiv, this, hn, h.plan.1]
    exact ⟨fun k => ⟨sub.1 c, k⟩, fun k => k.2⟩
  · rename_i c
    simp only [spec_ok, Bool.false_eq_true, false_iff]
    exact fun e => c (sub.2 e.1)

variable [Dealing] {key : key.dealt.Key} {S : Signer} {O : Outside} {live ℓ}
theorem approvers_reads (c : Ctx key S O live ℓ) (inside : Bool) {r s} (h : Left r s) : Reading (fun a b => a.val = b)
    (dealt.session.block.approvers key inside r) r
    (do let V ← number <$> take 8; need (S.Admits V ∧ V.testBit S.j = inside) .Refused; pure V) s := by
  unfold dealt.session.block.approvers Reading
  rw [run_bind]
  refine (read_group_reads h).bind (fun u r' v s' b1 b2 b3 _ => ?_) fun e r' b1 => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
    exact Runs.ok ⟨b1, rfl⟩
  subst b2
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_bind, run_need, Cm.arc]
  have := c.isKey.place.2.1
  refine Runs.step ?_; step with party_spec c as ⟨i, hi⟩
  refine Runs.step ?_; step as ⟨i1, h1⟩
  refine Runs.step ?_; step as ⟨i2, h2⟩
  have bit := low_bit u i1 i2 _ h1 h2
  rw [hi] at bit
  rw [← bind_assoc]
  refine Runs.step (spec_mono (approving_all c.isKey.group u) fun b hb => ?_)
  by_cases k : S.Admits u.val
  · rw [if_pos (hb.2 k)]
    by_cases k2 : u.val.testBit S.j = inside
    · rw [if_pos (by rw [bit, k2]), if_pos ⟨k, k2⟩]; exact Runs.ok (y := Except.ok _) ⟨b1, rfl, b3⟩
    · rw [if_neg (by rw [bit]; intro e; exact k2 (Bool.eq_iff_iff.2 (iff_of_eq e))), if_neg fun h => k2 h.2]
      exact Runs.ok (y := Except.error _) ⟨b1, rfl⟩
  · rw [if_neg fun h => k (hb.1 h), if_neg fun h => k h.1]; exact Runs.ok (y := Except.error _) ⟨b1, rfl⟩

/-- The last lines of Reveal. -/
def bound (S : Signer) (x : Pool) (linked : Bytes) (b V : ℕ) (mu cms padded : Bytes) (y : Block) : P (Bytes × Block) := do
  let .committed e a sd cm := y | throw .Refused
  need ((cms.drop (64 * S.j)).take 64 = cm) .Refused
  pure (sd, .bound e a (content linked b mu V cms (sumName x.pid b padded)) mu cms padded)
theorem bind_runs (c : Ctx key S O live ℓ) {p : dealt.session.Pool} {q ready x tr u} (b : Usize) (V : U64) (mu : Digest) (cms padded : Slice U8) (s : Bytes)
    (hb : b.val < S.blocks) (hu : BlockIs S O x.pid tr b.val u x.blocks[b.val]!) (hq : ReadyIs S O tr q (x.spent b.val))
    (ha : x.blocks[b.val]! ≠ .used → AheadIs S O q x b.val) (lc : cms.val.length = 64 * 25) (lp : Short padded) :
    Runs (dealt.session.block.bind key (q, ready) (b, u) (V, mu) (cms, padded) >>= fun z => ok (z.1, { p with stage := .Ready z.2 ready }))
      (bound S x (bytes ready.linked.val) b.val V.val (bytes mu.val) (bytes cms.val) (bytes padded.val) x.blocks[b.val]! s).run
      (Leaves S O p ready x tr b.val) := by
  unfold dealt.session.block.bind bound
  generalize x.blocks[b.val]! = z at hu ha
  simp only [uncurry_apply_pair]
  cases u <;> cases z <;> (try exact hu.elim) <;>
    (try (simp only [bind_tc_ok]; exact Runs.ok (Leaves.err hq)))
  rename_i early drawn e a sd cm
  obtain ⟨u1, u2, u3, u4⟩ := hu
  have := c.isKey.place.2.1
  have m64 := c.words.max
  have nq : q.blocks.val.length = S.blocks := hq.2.2.2.2.2.2.2.2.1
  simp only [bind_assoc, run_bind, run_need]
  refine Runs.step ?_; step with party_spec c as ⟨i, hi⟩
  refine Runs.step ?_; step as ⟨i1, h1⟩
  refine Runs.step ?_; step with party_spec c as ⟨i2, h2⟩
  refine Runs.step ?_; step as ⟨i3, h3⟩
  refine Runs.step ?_; step as ⟨i4, h4⟩
  refine Runs.step ?_; step as ⟨t, ht1, ht2⟩
  have et : bytes t.val = ((bytes cms.val).drop (64 * S.j)).take 64 := by
    rw [ht1, ← bytes_drop, ← bytes_take, List.slice, h4, h3, h2, h1, hi]; simp
  rw [Nm.full_index, bind_tc_ok, ne_of_eq _ (slice_eq _ _), bind_tc_ok, ← et, ← u4]
  by_cases ne : t.val = drawn.cm.val
  swap
  · rw [if_pos (by simp [ne]), if_neg (by simpa using ne), bind_tc_ok]; exact Runs.ok (Leaves.err hq)
  rw [if_neg (by simp [ne]), if_pos (by simpa using ne)]
  refine Runs.some ?_
  simp only [bind_assoc]
  step with sum_spec (laws c.words) q.pid b padded lp as ⟨g, hg⟩
  step with own_content_spec c.words ready.linked mu g b V cms (by unfold Short; simp only [Slice.length]; omega) as ⟨ct, hct⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, lift, to_vec_eq, bind_tc_ok]
  step as ⟨ob, _, hback⟩
  obtain ⟨old, back⟩ := ob
  obtain rfl : back = q.blocks.set b := hback
  simp only [uncurry_apply_pair, bind_tc_ok, spec_ok]
  have e1 : bytes q.pid.val = x.pid := hq.1
  refine Leaves.put (u := .Bound early drawn ⟨ct, mu, ⟨cms⟩, ⟨padded⟩⟩) hq hb (by simp) ?_ (ha (by simp)) (alloc.vec.Vec.set_val_eq ..) (by simpa using u3)
  exact ⟨u1, u2, by rw [hct, hg, e1], rfl, rfl, rfl, by simpa using lc⟩

theorem cells_small (c : Ctx key S O live ℓ) : S.cellsLength < 2 ^ 32 := by
  have := c.layout.2.2.2.1
  unfold Group.cellsLength
  rcases c.isKey.group.sizes.2.2.2 with e | e <;> rw [e] <;> omega

variable {p s} (c : Ctx key S O live p.layout) (h : Stands S O live key p s)
include c h
theorem help_step (x : Slice U8) : Runs (dealt.session.block.Pool.help p x) (S.blocking (fun y _ l _ b => S.reveal y l b false none) (bytes x.val) s)
    (Gave (Stands S O live key)) := by
  unfold dealt.session.block.Pool.help
  simp only [Cm.arc, bind_tc_ok]
  split <;> try exact unready h (by simp [*]) _ _
  rename_i pool ready hp
  obtain ⟨y, tr, linked, v, rfl, hs⟩ := h.ready hp
  obtain ⟨hk, hl, -⟩ := h
  obtain rfl : bytes ready.linked.val = linked := hs.2.2.1
  refine block_frame hk hl hs x _ _ (fun e q r => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]) ?_
  intro b u q r hb _ _ _ l hu hq ha
  have m64 := c.words.max
  have t25 := c.isKey.group.sizes.1
  have sm := cells_small c
  subst hk
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Signer.reveal, Bool.false_eq_true, if_false, pure_bind]
  rw [first_need, run_bind]
  refine (approvers_reads c false l).bind (fun V r3 v s3 _ eV l3 _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok (Leaves.err hq)
  subst eV
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_bind]
  refine Runs.step ?_; step as ⟨i1, h1⟩
  rw [show 64 * 25 = i1.val by omega]
  refine (take_reads l3 i1).bind (fun cms r5 v s5 _ ⟨ec, lc⟩ l5 _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok (Leaves.err hq)
  subst ec
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Runs.step (spec_mono (cells_len_is c.words c.isKey.group c.layout) fun i2 h2 => ?_)
  rw [← h2]
  refine (take_reads l5 i2).bind (fun padded r7 v s7 _ ⟨es, lp⟩ l7 _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok (Leaves.err hq)
  subst es
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine (array_reads l7 64#usize).bind (fun mu r9 v s9 _ em l9 _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok (Leaves.err hq)
  subst em
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_done]
  refine Runs.step (spec_mono (done_spec l9) ?_)
  rintro _ rfl
  split_ifs
  · simp only [branch_ok, bind_tc_ok]
    exact bind_runs c b V mu cms padded _ hb hu hq ha (by simp at lc; omega) (by simp at lp; simp only [Short, Slice.length]; omega)
  · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok (Leaves.err hq)

theorem approve_step (x : Slice U8) (a : glaze_helped.session.Approval) : Runs (dealt.session.block.Pool.approve p x a)
    (Refine.Pingo.described (bytes p.key.val.group.val.did.val) (bytes a.did.val)
      (S.approve (bytes a.kid.val) (nats a.set.val) a.party.val (bytes a.ctx.val) (bytes a.message.val) (bytes x.val)) s) (Gave (Stands S O live key)) := by
  unfold dealt.session.block.Pool.approve Refine.Pingo.described Signer.approve
  obtain rfl := h.1
  simp only [Cm.arc, bind_tc_ok, Nm.full_index]
  rw [ne_of_eq _ (slice_eq _ _), bind_tc_ok]
  by_cases k0 : a.did.val = p.key.val.group.val.did.val
  swap
  · rw [if_pos (by simp [k0]), if_neg fun e => k0 (by simpa using e)]; exact Runs.ok ⟨rfl, h⟩
  rw [if_neg (by simp [k0]), if_pos (show bytes a.did.val = bytes p.key.val.group.val.did.val by rw [k0])]
  rw [ne_of_eq _ (slice_eq _ _), bind_tc_ok, ← c.isKey.group.names.1, ← c.isKey.place.2.2]
  by_cases k1 : a.kid.val = p.key.val.group.val.kid.val
  swap
  · rw [if_pos (by simp [k1]), if_neg fun e => k1 (by simpa using e.1)]; exact Runs.ok ⟨rfl, h⟩
  rw [if_neg (by simp [k1])]
  have full (v : alloc.vec.Vec Usize) : alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFullSlice Usize) v () = ok (alloc.vec.Vec.deref v) := by
    simp [alloc.vec.Vec.index, core.slice.index.SliceIndexRangeFullSlice.index, alloc.vec.Vec.deref, Slice.eq_iff]; rfl
  have same (u v : Slice Usize) : core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqUsize u v = ok (decide (nats u.val = nats v.val)) := by
    obtain ⟨r, q, g⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqUsize u v fun x y => by simp)
    rw [q, Bool.eq_iff_iff.2 (g.trans ((Slice.eq_iff u v).trans
      (((List.map_injective_iff.2 fun _ _ h => UScalar.eq_of_val_eq h).eq_iff).symm.trans decide_eq_true_iff.symm)))]
    rfl
  rw [full, full, bind_tc_ok, bind_tc_ok, ne_of_eq (Slice.Insts.CoreCmpPartialEqSlice core.cmp.PartialEqUsize) (same _ _), bind_tc_ok]
  by_cases k2 : nats a.set.val = nats p.key.val.groups.set.val
  swap
  · rw [if_pos (by simpa using k2), if_neg fun e => k2 e.2.1]; exact Runs.ok ⟨rfl, h⟩
  rw [if_neg (by simpa using k2)]
  refine Runs.step ?_; step with party_spec c as ⟨i, hi⟩
  by_cases k3 : a.party.val = S.j
  swap
  · rw [if_pos (by scalar_tac), if_neg fun e => k3 e.2.2]; exact Runs.ok ⟨rfl, h⟩
  rw [if_neg (by scalar_tac), if_pos ⟨by rw [k1], k2, k3⟩]
  split <;> try exact unready h (by simp [*]) _ _
  rename_i pool ready hp
  obtain ⟨y, tr, linked, v, rfl, hs⟩ := h.ready hp
  obtain ⟨hk, hl, -⟩ := h
  obtain rfl : bytes ready.linked.val = linked := hs.2.2.1
  refine block_frame hk hl hs x _ _ (fun e q r => by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]) ?_
  intro b u q r hb _ _ _ l hu hq ha
  have m64 := c.words.max
  have t25 := c.isKey.group.sizes.1
  have sm := cells_small c
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, Signer.reveal, if_true, pure_bind]
  rw [first_need, run_bind]
  refine (approvers_reads c true l).bind (fun V r3 v s3 _ eV l3 _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok (Leaves.err hq)
  subst eV
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_bind, run_orElse]
  refine Runs.step (spec_mono (mu_spec' _ _ _) fun o ho => ?_)
  rw [deref_val, deref_val, c.isKey.group.names.2] at ho
  rw [← ho]
  rcases o with _ | mu
  · simp only [core.option.Option.ok_or, bind_tc_ok, branch_err, residual_err]; exact Runs.ok (Leaves.err hq)
  simp only [core.option.Option.ok_or, bind_tc_ok, branch_ok, Option.map_some, Option.elim_some, Option.bind_eq_bind, Option.bind_some]
  refine Runs.step ?_; step as ⟨i1, h1⟩
  rw [show 64 * 25 = i1.val by omega]
  refine (take_reads l3 i1).bind (fun cms r5 v s5 _ ⟨ec, lc⟩ l5 _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok (Leaves.err hq)
  subst ec
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Runs.step (spec_mono (cells_len_is c.words c.isKey.group c.layout) fun i2 h2 => ?_)
  rw [← h2]
  refine (take_reads l5 i2).bind (fun padded r7 v s7 _ ⟨es, lp⟩ l7 _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok (Leaves.err hq)
  subst es
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_done]
  refine Runs.step (spec_mono (done_spec l7) ?_)
  rintro _ rfl
  split_ifs
  · simp only [branch_ok, bind_tc_ok]
    exact bind_runs c b V mu cms padded _ hb hu hq ha (by simp at lc; omega) (by simp at lp; simp only [Short, Slice.length]; omega)
  · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok (Leaves.err hq)

end Refine.PingoHelped.Dealt
