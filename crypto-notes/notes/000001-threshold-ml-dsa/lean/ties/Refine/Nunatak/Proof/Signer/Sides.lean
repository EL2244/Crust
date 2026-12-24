import Refine.Nunatak.Proof.Signer.Loops
import Refine.Nunatak.Proof.Dealer.SidesIndex
import Refine.Nunatak.Proof.Adder
import Refine.Nunatak.Proof.Wipe
/-! # The two sides of the signer's adder -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)
variable {S : Setup} {I : In} {P : Got} {st st' : St} {x : nunatak.engine.Signer}
open Aeneas.Std.WP nunatak.engine
open _root_.Nunatak.Adder (Bit Local bit)
open nunatak.adder (Evaluator)

theorem Fixed.caps (f : Fixed S I P x) : x.plan.fresh.val = I.rq.plan.fresh ∧ I.rq.plan.fresh ≤ 64 ∧ I.rq.plan.old.length ≤ 64 ∧
    x.plan.attempts.val.length = I.rq.plan.attempts.length ∧ I.rq.plan.attempts.length ≤ 64 ∧ 0 < I.rq.plan.attempts.length :=
  ⟨f.plan.1.fresh, f.plan.2.1, f.plan.2.2.1, by simpa [nats] using congrArg List.length f.plan.1.attempts, f.plan.2.2.2.1,
    List.length_pos_iff.2 f.plan.2.2.2.2.1⟩
theorem deref_val {T : Type} (v : alloc.vec.Vec T) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
theorem words_nonce : sideWords I .nonce = 20 * I.rq.plan.fresh := Nat.mul_comm _ _
theorem words_commit : sideWords I .commit = 24 * I.rq.plan.attempts.length := Nat.mul_comm _ _
theorem split_item (s : Side) {k : ℕ} (i : Fin s.coords) : split s (k * s.coords + i.val) = (toCap k, i) := by
  have := i.isLt
  refine Prod.ext (congrArg toCap ?_) (Fin.ext ?_)
  · rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt this]; rfl
  · show _ % _ = _
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt this]
theorem small_sum (k : ℕ) (f : ℕ → Bit) : ∑ p ∈ Finset.range k, (f p).val * 2 ^ p < 2 ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := (f k).val_lt
    have : (f k).val * 2 ^ k ≤ 2 ^ k := by nlinarith [Nat.two_pow_pos k]
    rw [Finset.sum_range_succ, pow_succ]; omega
theorem outputOf_eq (side) (e : ℕ → Bit) : outputOf (shape side) e =
    ∑ p ∈ Finset.range ((shape side).n - (shape side).b), (e ((shape side).b + p)).val * 2 ^ p := by
  cases side <;> simp [outputOf, shape, Finset.sum_range_succ]
/-- The outputs of a side whose openings are done. -/
theorem outputs_spec {side e} (h : EvalAt I P st side e ((shape side).n - 3)) (pos : 0 < sideWords I (modelSide side))
    (cap : sideWords I (modelSide side) < 2 ^ 20) {β : Type} (k : alloc.vec.Vec U32 → Result β) (Q : β → Prop)
    (hk : ∀ v : alloc.vec.Vec U32, v.val.length = 64 * sideWords I (modelSide side) → (∀ c < v.val.length,
      (v.val[c]!).val = outputOf (shape side) (eBits I st (modelSide side) c) ∧
        (v.val[c]!).val < 2 ^ ((shape side).n - (shape side).b)) → k v ⦃ Q ⦄) :
    (do let o ← e.output; let v ← o.unslice; k v) ⦃ Q ⦄ := by
  obtain ⟨⟨r, -, a⟩, -, -, g⟩ := h
  have := shape_bounds side
  refine spec_bind (adds.output _ _ _ _ _ a) fun o ⟨so, ho⟩ => ?_
  refine spec_bind (adds.unslice o _ _ so pos cap (by cases side <;> decide)) fun v ⟨lv, hv⟩ => hk v lv fun c hc => ?_
  rw [lv] at hc
  rw [hv c hc, outputOf_eq]
  refine ⟨Finset.sum_congr rfl fun p hp => ?_, small_sum _ _⟩
  have hp := Finset.mem_range.1 hp
  have b : 3 ≤ (shape side).b ∧ (shape side).b ≤ (shape side).n := by cases side <;> decide
  rw [ho p hp c hc, (g c hc).2 _ (by omega), show 3 + ((shape side).b - 3 + p) = (shape side).b + p by omega]
theorem Cut.below {side : nunatak.adder.Side} {values : List U32} {k g} {m : ℕ} [NeZero m] (c : Cut values (modelSide side).coords k g)
    (hm : 2 ^ ((shape side).n - (shape side).b) = m) (hk : (k + 1) * (modelSide side).coords ≤ values.length)
    (h : ∀ c < values.length, (values[c]!).val = outputOf (shape side) (eBits I st (modelSide side) c) ∧
      (values[c]!).val < 2 ^ ((shape side).n - (shape side).b)) :
    Below m g.val fun i : Fin (modelSide side).coords =>
      (outputOf (shape side) (I.openedOn st (modelSide side) (toCap k) i) : ZMod m) := by
  refine below_iff.2 ⟨c.1, fun i => ?_⟩
  obtain ⟨a, b⟩ := h (k * (modelSide side).coords + i.val) (by have := i.isLt; rw [Nat.succ_mul] at hk; omega)
  rw [c.2 i i.isLt, ZMod.val_natCast]
  rw [eBits, split_item] at a
  rw [← a, Nat.mod_eq_of_lt (hm ▸ b)]
theorem nonce_done (a : Adding I P st x) (d : I.nonceOpenings ≤ theirsN st) {e} (o : x.nonce = some e) :
    0 < I.rq.plan.fresh ∧ EvalAt I P st .Nonce e ((shape .Nonce).n - 3) := by
  have := a.nonce
  rw [o] at this
  refine ⟨this.1, ?_⟩
  rw [Inputs.nonceOpenings, if_pos this.1] at d
  rw [min_eq_right d] at this
  exact this.2
/-- The rounding of each nonce of the plan, once the nonce side is done. -/
theorem roundings_spec (f : Fixed S I P x) (a : Adding I P st x) (d : I.nonceOpenings ≤ theirsN st) :
    Signer.roundings x ⦃ g => g.val.length = I.rq.plan.nonces ∧ ∀ j, ∀ y ∈ g.val[j]?, Below 8 y.val (I.gAt st j) ⦄ := by
  obtain ⟨c₁, c₂, c₃, -⟩ := f.caps
  have old (all r : alloc.vec.Vec (alloc.vec.Vec U8)) (l : all.val.length = I.rq.plan.fresh)
      (h : ∀ j, ∀ y ∈ all.val[j]?, Below 8 y.val (I.gFresh st (toCap j)))
      (e : r.val = all.val ++ x.old_rounding.val.take x.old_rounding.len.val) :
      r.val.length = I.rq.plan.nonces ∧ ∀ j, ∀ y ∈ r.val[j]?, Below 8 y.val (I.gAt st j) := by
    rw [e, alloc.vec.Vec.len_val, List.take_length]
    refine ⟨by rw [List.length_append, l, f.old.1]; rfl, fun j y hy => ?_⟩
    unfold Inputs.gAt
    split
    · exact h j y (by rwa [List.getElem?_append_left (by omega)] at hy)
    · rw [List.getElem?_append_right (by omega), l] at hy
      have := f.old.2 _ y hy
      rwa [show I.rq.plan.fresh + (j - I.rq.plan.fresh) = j by omega] at this
  have lo := f.old.1
  unfold Signer.roundings
  split
  · rename_i o
    have := a.nonce
    rw [o] at this
    exact spec_mono (copy_loop _ _ _ _ (fun _ _ => rfl) (by simp) (by simp; omega)) fun r => old _ r (by simpa using this.symm) (by simp)
  · rename_i e o
    obtain ⟨pos, h⟩ := nonce_done a d o
    have w : sideWords I (modelSide .Nonce) = 20 * I.rq.plan.fresh := words_nonce
    refine outputs_spec h (by omega) (by omega) _ _ fun v lv hv => ?_
    refine spec_bind (fresh_loop_spec v _ (by omega) (by omega) fun c hc => (hv c hc).2.trans (by decide)) fun all ⟨l, h⟩ => ?_
    refine spec_bind (vec_zeroize_spec _ v) fun _ _ => ?_
    refine spec_mono (copy_loop _ _ _ _ (fun _ _ => rfl) (by simp) (by simp; omega)) fun r => old _ r (l.trans c₁) fun j y hy => ?_
    have := (List.getElem?_eq_some_iff.1 hy).1
    exact Cut.below (side := .Nonce) (h j y hy) rfl (show (j + 1) * 1280 ≤ _ by omega) hv

theorem shareAt_three (side) (L : Adder.Local (shape side).n) (r e) : shareAt (shape side) L r e (3 + 0) = L.firstDigit r 3 := by
  rw [show 3 + 0 = 2 + 1 from rfl, shareAt, if_pos (shape_w side).ge, shape_w]
/-- Only the adder's fields differ. -/
def Frame (x x' : nunatak.engine.Signer) : Prop := { x' with
  nonce := x.nonce, commit_held := x.commit_held, commit := x.commit, nonce_got := x.nonce_got, commit_got := x.commit_got,
  done := x.done, sent := x.sent } = x
theorem Frame.trans {x x' x'' : nunatak.engine.Signer} (h : Frame x x') (h' : Frame x' x'') : Frame x x'' := by
  unfold Frame at *; rw [← h, ← h']
theorem Frame.fixed {x'} (h : Frame x x') (f : Fixed S I P x) : Fixed S I P x' := by
  rw [← h] at f; exact ⟨f.1, f.2, f.3, f.4, f.5, f.6, f.7, f.8, f.9, f.10, f.11⟩
theorem Frame.proving {x'} (h : Frame x x') (f : Proving S I P st x) : Proving S I P st x' := by
  rw [← h] at f; exact ⟨f.1, f.2, f.3, f.4, f.5⟩
theorem Frame.kept {x'} (h : Frame x x') : Kept x x' ∧ x'.prover = x.prover := by
  rw [← h]; exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
theorem Frame.failed {x'} (h : Frame x x') : x'.failed = x.failed := by rw [← h]
/-- The side of the opening that comes next. -/
def now (I : In) (st : St) : nunatak.adder.Side := if I.nonceOpenings ≤ theirsN st then .Commit else .Nonce
def evalOf (x : nunatak.engine.Signer) : nunatak.adder.Side → Option Evaluator 
  | .Nonce | .BandNonce => x.nonce | .Commit | .BandCommit => x.commit
/-- The sides are built, and e is the evaluator of the next opening. -/
structure Built (I : In) (P : Got) (st : St) (x : nunatak.engine.Signer) (e : Evaluator) : Prop where
  nonce : match x.nonce with
    | none => I.rq.plan.fresh = 0
    | some e => 0 < I.rq.plan.fresh ∧ EvalAt I P st .Nonce e (min (theirsN st) 16)
  commit : match x.commit with
    | none => theirsN st < I.nonceOpenings ∧
        ∃ h ∈ x.commit_held, HoldsLocal .Commit (sideWords I .commit) (ownLocals I P st .Commit) h.shares
    | some e => I.nonceOpenings ≤ theirsN st ∧ EvalAt I P st .Commit e (theirsN st - I.nonceOpenings)
  next : evalOf x (now I st) = some e ∧ EvalAt I P st (now I st) e (theirsN st - base I (now I st))
theorem one_eq (side c) : (ownLocals I P st side c).one = if decide (I.me = 0) then 1 else 0 := by
  cases side <;> simp only [ownLocals, Inputs.loc, localOf] <;> split <;> simp_all [Adder.local₁, Adder.local₂]
variable [nunatak.Ext]
theorem on_commit_spec (R : Serves S I) (f : Fixed S I P x) (a : Adding I P st x) : Signer.on_commit x ⦃ r x' =>
    r = .Ok (decide (I.nonceOpenings ≤ theirsN st)) ∧ { x' with commit_held := x.commit_held, commit := x.commit } = x ∧
      ∃ e, Built I P st x' e ⦄ := by
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆⟩ := f.caps
  have an := a.nonce
  have ac := a.commit
  have start (d : I.nonceOpenings ≤ theirsN st) (o : x.commit = none) : Signer.start_commit x ⦃ r x' => r = .Ok () ∧
      { x' with commit_held := x.commit_held, commit := x.commit } = x ∧ ∃ e, Built I P st x' e ⦄ := by
    rw [o] at ac
    obtain ⟨u, -, h, hh, hl⟩ := ac
    have w := words_commit (I := I)
    unfold Signer.start_commit
    simp only [Option.mem_def.1 hh, core.option.Option.take, Std.uncurry_apply_pair, core.option.Option.ok_or, bind_tc_ok, res_branch_ok]
    rw [show Signer.roundings { x with commit_held := none } = Signer.roundings x from rfl]
    refine spec_bind (roundings_spec f a d) fun g ⟨lg, hg⟩ => ?_
    simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    refine spec_bind (commit_indices_common ⟨f.sid, f.common ▸ R.seeds.2.1⟩ f.plan.1 f.plan.2 f.matrix g.deref (I.gAt st)
      fun j hj => ⟨_, by
        rw [deref_val]; exact List.getElem?_eq_getElem (hj.trans_eq lg.symm), hg j _ (List.getElem?_eq_getElem (hj.trans_eq lg.symm))⟩) fun r hr => ?_
    refine spec_bind (adds.new .Commit _ _ _ x.first _ r (by omega) (fun c => f.me ▸ one_eq _ c) hl (w ▸ hr))
      fun e ⟨a₁, a₂, _, _, a₃, _, a₄⟩ => (spec_ok _).2 ⟨rfl, by rw [← Option.mem_def.1 hh], e, ?_⟩
    have rb (c : ℕ) : bit (flat .commit (fun a => commitIndex I.A 2 (I.gAt st (I.rq.plan.placeOf a))
        (noncePiece I.seedC I.sid I.rq.plan (I.rq.plan.placeOf a)) ((I.seedC I.sid).attempt a) ((I.seedC I.sid).eta a)) c + 1) =
        rBits I st .commit c := by simp only [rBits, Inputs.indices, flat, commitIndex, if_true]
    have ev : EvalAt I P st .Commit e (theirsN st - I.nonceOpenings) := by
      rw [show theirsN st - I.nonceOpenings = 0 by omega]
      exact ⟨⟨_, rb, a₁⟩, a₂.trans f.me, a₃, fun c hc => ⟨by rw [a₄ c hc, rb]; exact (shareAt_three _ _ _ _).symm, fun j hj => by omega⟩⟩
    exact ⟨an, ⟨d, ev⟩, by rw [now, if_pos d]; exact ⟨rfl, ev⟩⟩
  have rest (o : Option Evaluator) (b : Bool) (ho : o = x.nonce) (hb : b = decide (I.nonceOpenings ≤ theirsN st)) :
      (if b = true then (if core.option.Option.is_none x.commit = true then do
          let (r, self1) ← Signer.start_commit { x with nonce := o }
          let cf ← core.result.Result.Insts.CoreOpsTry.branch r
          match cf with
          | .Continue _ => ok (core.result.Result.Ok true, self1)
          | .Break residual => do
            let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual Bool
              (core.convert.FromSame Abort) residual
            ok (r1, self1)
        else ok (.Ok true, { x with nonce := o })) else ok (.Ok false, { x with nonce := o })) ⦃ r x' =>
      r = .Ok (decide (I.nonceOpenings ≤ theirsN st)) ∧ { x' with commit_held := x.commit_held, commit := x.commit } = x ∧
        ∃ e, Built I P st x' e ⦄ := by
    subst ho hb
    by_cases d : I.nonceOpenings ≤ theirsN st
    · rw [if_pos (by simpa)]
      obtain o | ⟨e, o⟩ := Option.eq_none_or_eq_some x.commit
      · rw [if_pos (by rw [o]; rfl)]
        refine spec_bind (start d o) ?_
        rintro ⟨_, x'⟩ ⟨rfl, u, v⟩
        simp only [Std.uncurry_apply_pair, res_branch_ok, bind_tc_ok]
        exact (spec_ok _).2 ⟨by simp [d], u, v⟩
      · rw [if_neg (by rw [o]; simp [core.option.Option.is_none])]
        rw [o] at ac
        exact (spec_ok _).2 ⟨by simp [d], rfl, e, an, by rw [o]; exact ac, by rw [now, if_pos d]; exact ⟨o, ac.2⟩⟩
    · rw [if_neg (by simpa using d)]
      have pos : 0 < I.rq.plan.fresh := by by_contra y; simp [Inputs.nonceOpenings, y] at d
      have n : I.nonceOpenings = 16 := if_pos pos
      obtain o | ⟨e, o⟩ := Option.eq_none_or_eq_some x.nonce
      · rw [o] at an; omega
      · refine (spec_ok _).2 ⟨by simp [d], rfl, e, an, ?_, ?_⟩
        · obtain o' | ⟨e', o'⟩ := Option.eq_none_or_eq_some x.commit <;> rw [o'] at ac ⊢
          exacts [⟨by omega, ac.2.2⟩, ac]
        · rw [o, min_eq_left (by omega)] at an
          rw [now, if_neg d]; exact ⟨o, an.2⟩
  unfold Signer.on_commit
  obtain o | ⟨e, o⟩ := Option.eq_none_or_eq_some x.nonce
  · rw [o] at an
    simp only [o, bind_tc_ok, Std.uncurry_apply_pair]
    exact rest none true o.symm (by simp [Inputs.nonceOpenings, an])
  · rw [o] at an
    obtain ⟨n, en, hn⟩ := spec_imp_exists (openings_shape .Nonce)
    simp only [o, nunatak.adder.Evaluator.impl.done, en, bind_tc_ok, Std.uncurry_apply_pair]
    refine rest _ _ o.symm (decide_eq_decide.2 ?_)
    have := an.2.2.2.1
    have hn : n.val = 16 := hn
    rw [Inputs.nonceOpenings, if_pos an.1]
    exact ⟨fun y => by rw [y] at this; omega, fun y => UScalar.eq_of_val_eq (by omega)⟩

end Refine.Nunatak.Engine.Exchange
