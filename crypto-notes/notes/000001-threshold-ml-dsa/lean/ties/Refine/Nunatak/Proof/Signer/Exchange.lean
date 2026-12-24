import Refine.Nunatak.Proof.Signer.Write
/-! # Signer::answer, exchange, finished and prepared -/
noncomputable section
namespace Refine.Nunatak.Engine.Exchange
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Engine.Inputs (halvesOf coinsIn levelsIn coinsOut levelsOut otherFromPart)
open nunatak (Abort)
variable {S : Setup} {I : In} {P : Got} {st st' : St} {x : nunatak.engine.Signer}
open nunatak.engine

variable (S I P st) in
/-- step after the pad and the MAC are off. -/
def plainStep (y : Bytes) : Except Abort (Option Bytes × St) := do
  let b ← (readBody S I P st).run' y
  let st := { st with theirs := st.theirs ++ [b] }
  match ← reply S I P st with
  | none => pure (none, st)
  | some out => pure (some (sent S I P st out).1, (sent S I P st out).2)
theorem step_plain (y : Bytes) : step S I P st y = if 1024 ≤ st.theirs.length then .error .Order else
    unwrap S I I.other st.theirs.length (told S I P st) y >>= plainStep S I P st := by
  unfold step; split <;> rfl
theorem first_returns {α β : Type} {m : Result α} {k : α → Result β} {P : β → Prop} (h : (m >>= k) ⦃ P ⦄) :
    m ⦃ a => k a ⦃ P ⦄ ⦄ := by
  obtain ⟨y, e, -⟩ := WP.spec_imp_exists h
  induction m using Result.cases with
  | _ => first
    | (rw [bind_tc_ok] at h; exact (WP.spec_ok _).2 h)
    | (rw [bind_tc_vis] at e; have := congrArg Result.match e; simp [Result.match.vis, Result.match.ok] at this)
    | (rw [bind_tc_div] at e; have := congrArg Result.match e; simp [Result.match.div, Result.match.ok] at this)


theorem vec_copy {T : Type} (inst : core.clone.Clone T) (h : ∀ y, inst.clone y = ok y) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  unfold alloc.vec.CloneVec.clone
  obtain ⟨s, e, hs⟩ := WP.spec_imp_exists (Slice.clone_spec (clone := inst.clone) (s := v.slice) fun y _ => h y)
  simp [e, ← hs]
theorem plan_copy (p : nunatak.engine.Plan) : nunatak.engine.Plan.Insts.CoreCloneClone.clone p = ok p := by
  unfold nunatak.engine.Plan.Insts.CoreCloneClone.clone
  rw [vec_copy _ (fun _ => rfl), vec_copy _ (fun _ => rfl)]
  simp [nunatak.Roles.Insts.CoreCloneClone.clone, Std.lift, core.clone.impls.CloneUsize.clone]
theorem ok_then {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl
/-- A signer that is delivered takes no body. -/
theorem turn_of_read (h : SignerAt S I P st x) {y b} (E : (readBody S I P st).run' y = .ok b) :
    st.mine.length + I.me.val = st.theirs.length + 1 := by
  refine h.linked.counts.2.2.2.elim id fun ⟨d, _⟩ => ?_
  obtain ⟨-, C⟩ := readBody_iff.1 E
  obtain ⟨a₁, a₂, a₃⟩ := h.linked.flags.2.2.2 d.1
  have c := h.proving.counts
  have t := c.2.2.2.2.2.2.2.1 (by omega)
  have g := h.begun.2
  refine absurd ⟨?_, ?_, ?_, ?_, ?_⟩ C.some
  · simpa [a₃] using C.flag
  · exact List.eq_nil_of_length_eq_zero (by by_contra z; have := C.halves 0 (by omega); omega)
  · exact Option.eq_none_iff_forall_ne_some.2 fun v z => by have := (C.coin v z).1.1; omega
  · exact Option.eq_none_iff_forall_ne_some.2 fun v z => by have := (C.level v z).1.1; omega
  · exact Option.eq_none_iff_forall_ne_some.2 fun v z => (C.fin v z).1 d.2
theorem SignerAt.core (h : SignerAt S I P st x) : Core S I P st x := ⟨h.fixed, h.adding, h.proving⟩
theorem finished_eq [nunatak.Ext] (h : SignerAt S I P st x) : Signer.finished x = ok (decide st.delivered) := by
  obtain ⟨a, b, c, d⟩ := h.linked.flags
  have e := h.proving.counts.2.2.2.2.2.2.2.2.2
  unfold Signer.finished
  rw [a, b, c, e, h.run.2.2]
  by_cases m : Ended st.mine
  · by_cases t : Ended st.theirs <;> simp [m, t, d m, delivered_iff]
  · simp [m, delivered_iff]
variable [nunatak.Ext] (W : Words64) (R : Serves S I) (M : Methods S I P)
include W R M
theorem answer_spec (h : SignerAt S I P st { x with failed := false }) (few : st.theirs.length < 1024) (y : Slice U8)
    (hy : y.val.length < 2 ^ 40) : Signer.answer x y ⦃ r x' => x'.failed = x.failed ∧ match plainStep S I P st (bytes y.val) with
      | .error e => r = .Err e ∨ e = .Order ∧ r = .Ok none ∧ (x'.ended && x'.peer_ended) = false
      | .ok (out, st') => x'.tags = x.tags ∧ SignerAt S I P st' { x' with failed := false } ∧ (out = none → st'.delivered) ∧
          ∃ z, r = .Ok z ∧ z.map (bytes ·.val) = out ⦄ := by
  obtain ⟨⟨t₁, t₂⟩, normal, ⟨n₁, n₂, n₃, turn⟩, f₁, f₂, f₃, f₄⟩ := h.linked
  dsimp only at t₁ t₂ n₁ n₂ f₁ f₂ f₃
  have short : x.transcript.val.length < 2 ^ 31 := by omega
  unfold Signer.answer
  step as ⟨i, hi⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry]
  refine WP.spec_bind (read_spec W M hy (x := { x with count_got := i }) ⟨⟨t₁, short.trans (by norm_num)⟩, normal, turn.symm.imp (·.1.2) id, f₃⟩ rfl
    (h.core.relink _ _ _ _ _ _ _ _) f₁) fun ⟨r, x₁, v₁⟩ ⟨f, H⟩ => ?_
  unfold plainStep
  split at H
  · rename_i e E
    subst H
    simp only [uncurry, res_branch_err, res_back, bind_tc_ok, E]
    exact (WP.spec_ok _).2 ⟨f, .inl rfl⟩
  rename_i b E
  obtain ⟨rfl, begun, hs, s⟩ := H
  have turn := turn_of_read h E
  obtain ⟨nb, eb, lb⟩ := readBody_bytes h.fixed.plan.2 E
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇, -⟩ := s.kept
  dsimp only at k₁ k₂ k₃ k₄ k₅ k₆ k₇
  simp only [uncurry, res_branch_ok, bind_tc_ok, E]
  refine WP.spec_bind (M.append _ _ (by rw [k₁]; omega) hy) fun v hv => ?_
  obtain ⟨-, -, -, lv, -, -, -, tn⟩ := view_parts (view_take (st := st) b)
  have tn : theirsN { st with theirs := st.theirs ++ [b] } = theirsN st + b.halves.length := by rw [tn, List.length_append]; rfl
  have pend : Pending S I P { st with theirs := st.theirs ++ [b] } { x₁ with transcript := v } v₁.val hs := by
    refine ⟨by rw [view_take]; exact s.core.relink _ _ _ _ _ _ _ _, tn ▸ s.halves, fun z => begun (tn ▸ z), ⟨?_, ?_⟩,
      (normal_take normal nb turn).1 ▸ (normal_take normal nb turn).2, ⟨k₂ ▸ n₁, ?_, ?_⟩, ⟨by simp [k₄], k₅.trans f₂, ?_, fun z => ?_⟩,
      by simpa using turn, h.run.1, h.run.2.1⟩
    · exact (by rw [hv, bytes_append, k₁, t₁, eb] : bytes v.val = _).trans (told_take b turn).symm
    · rw [bytes_length] at lb; simp only [hv, k₁, List.length_append, List.length_singleton]; omega
    · simp [k₃, hi, n₂]
    · simp only [List.length_append, List.length_singleton]; omega
    · simp only [k₆, f₃, ended_snoc]; rw [Bool.eq_iff_iff]; simp
    · obtain ⟨a₁, a₂, -⟩ := f₄ z
      have : b.level = none := Option.eq_none_iff_forall_ne_some.2 fun v z => by
        have := ((readBody_iff.1 E).2.level v z).1.1; omega
      exact ⟨a₁, by rw [lv, this]; simpa [view] using a₂, by simp⟩
  refine WP.spec_bind (write_spec W R M pend) fun ⟨r, x₂, _⟩ ⟨f₂, H⟩ => ?_
  have f₂ : x₂.failed = x.failed := f₂.trans f
  simp only [ok_then]
  split at H
  · rename_i e E₂
    rw [E₂]
    rcases H with rfl | ⟨rfl, a, z, rfl, l⟩
    · simp only [uncurry, res_branch_err, res_back, bind_tc_ok]
      exact (WP.spec_ok _).2 ⟨f₂, .inl rfl⟩
    · simp only [uncurry, res_branch_ok, bind_tc_ok]
      rw [if_pos (by scalar_tac)]
      exact (WP.spec_ok _).2 ⟨f₂, .inr ⟨rfl, rfl, a⟩⟩
  · rename_i E₂
    obtain ⟨a, c, z, rfl, l⟩ := H
    have d : ({ st with theirs := st.theirs ++ [b] } : St).delivered := by
      by_contra d
      unfold reply at E₂
      dsimp only at E₂
      split_ifs at E₂ <;> cases E₂
    rw [E₂]
    simp only [uncurry, res_branch_ok, bind_tc_ok]
    rw [if_pos (by scalar_tac)]
    exact (WP.spec_ok _).2 ⟨f₂, a.trans k₇, c, fun _ => d, none, rfl, rfl⟩
  · rename_i o E₂
    obtain ⟨a, c, z, rfl, l, ez⟩ := H
    rw [E₂]
    simp only [uncurry, res_branch_ok, bind_tc_ok]
    rw [if_neg (by scalar_tac)]
    exact (WP.spec_ok _).2 ⟨f₂, a.trans k₇, c, (fun z => by cases z), some z, rfl, congrArg some ez⟩
theorem exchange_spec (h : SignerAt S I P st x) (y : Slice U8) (hy : y.val.length < 2 ^ 30) : Signer.exchange x y ⦃ r x' =>
    match step S I P st (bytes y.val) with
    | .error e => r = .Err e ∧ x'.failed = true
    | .ok (out, st') => ∃ z, r = .Ok z ∧ z.map (bytes ·.val) = out ∧ SignerAt S I P st' x' ∧ x'.tags = x.tags ⦄ := by
  obtain ⟨⟨t₁, t₂⟩, -, ⟨n₁, n₂, n₃, turn⟩, -⟩ := h.linked
  have fl := h.run.2.2
  rw [step_plain]
  unfold Signer.exchange within_bound
  rw [if_neg (by simp [fl])]
  have most : MOST_BODIES = 1024#u32 := by simp [MOST_BODIES]
  rw [most]
  split
  · rw [if_pos (by scalar_tac)]
    simp only [res_branch_err, res_back, bind_tc_ok]
    exact (WP.spec_ok _).2 ⟨rfl, rfl⟩
  have few : st.theirs.length < 1024 := by scalar_tac
  rw [if_neg (by omega)]
  simp only [res_branch_ok, bind_tc_ok]
  have other : decide (¬ x.first = true) = decide (I.other = 0) := by
    rw [h.fixed.me, Nunatak.Engine.Inputs.other]; generalize I.me = i; revert i; decide
  refine WP.spec_bind (M.unframe _ _ _ I.other _ _ y h.fixed.common h.fixed.sid other (by simp; omega) (by omega)) fun r H => ?_
  rw [deref_val, t₁, n₂] at H
  split at H
  · rename_i e E
    subst H
    simp only [res_branch_err, res_back, bind_tc_ok, E]
    exact (WP.spec_ok _).2 ⟨rfl, rfl⟩
  rename_i z E
  obtain ⟨w, rfl, ew⟩ := H
  have lw : w.val.val.length < 2 ^ 40 := by
    rw [← bytes_length, ew]
    unfold unwrap at E
    dsimp only at E
    split_ifs at E
    cases E
    simp [bytes_length]; omega
  simp only [res_branch_ok, bind_tc_ok, E, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  refine WP.spec_bind (answer_spec W R M (x := { x with failed := true }) (by rw [← fl]; exact h) few _ (by simpa using lw))
    fun ⟨r, x₁⟩ ⟨f, H⟩ => ?_
  rw [deref_val, ew] at H
  simp only [ok_then]
  split at H
  · rcases H with rfl | ⟨rfl, rfl, a⟩
    · simp only [uncurry, res_branch_err, res_back, bind_tc_ok]
      exact (WP.spec_ok _).2 ⟨rfl, f⟩
    · have : Signer.finished { x₁ with failed := false } = ok false := by
        unfold Signer.finished; cases e : x₁.ended <;> simp_all
      simp only [uncurry, res_branch_ok, bind_tc_ok, this]
      exact (WP.spec_ok _).2 ⟨rfl, rfl⟩
  · obtain ⟨a, c, d, o, rfl, rfl⟩ := H
    simp only [uncurry, res_branch_ok, bind_tc_ok, finished_eq c]
    cases o
    · rw [if_pos (by rfl), if_pos (by simpa using d rfl)]
      exact (WP.spec_ok _).2 ⟨_, rfl, rfl, c, a⟩
    · rw [if_neg (by simp)]
      exact (WP.spec_ok _).2 ⟨_, rfl, rfl, c, a⟩
theorem exchanges (h : SignerAt S I P st x) : Exchanges S I P st x := by
  refine ⟨exchange_spec W R M h, by rw [finished_eq h]; exact (WP.spec_ok _).2 rfl, ?_, ?_⟩
  · unfold Signer.awaits_reply
    rw [h.linked.flags.2.1, h.linked.flags.2.2.1]
    by_cases m : Ended st.mine <;> by_cases t : Ended st.theirs <;> simp [m, t, delivered_iff]
  unfold Signer.prepared
  rw [finished_eq h, bind_tc_ok]
  by_cases d : st.delivered
  swap
  · simp [d]
  have c := h.proving.counts
  have := h.linked.flags.2.2.2 d.1
  obtain ⟨g, e, he, m⟩ := M.values st x h.core (c.2.2.2.2.2.2.2.1 (by omega))
  obtain ⟨gv, eg, g₁, g₂⟩ := WP.spec_imp_exists g
  obtain ⟨o, eo, m⟩ := WP.spec_imp_exists (first_returns m)
  obtain ⟨v, ev, m⟩ := WP.spec_imp_exists (first_returns m)
  obtain ⟨mv, em, m₁, m₂⟩ := WP.spec_imp_exists m
  simp only [d, decide_true, if_true, Option.mem_def.1 he, core.option.Option.as_ref, core.option.Option.ok_or, res_branch_ok,
    bind_tc_ok, eo, ev, eg, em, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, plan_copy, vec_clone]
  exact (WP.spec_ok _).2 ⟨_, rfl, rfl, rfl, rfl, g₁, m₁, g₂, m₂⟩

end Refine.Nunatak.Engine.Exchange
