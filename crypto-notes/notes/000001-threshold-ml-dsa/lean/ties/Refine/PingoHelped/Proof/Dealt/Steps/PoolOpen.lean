import Refine.PingoHelped.Proof.Dealt.Steps.Base
import Refine.Pingo.Proof.Steps.Roots.Open
import Refine.Pingo.Proof.Bodies
/-! # The name of a pool on dealt masks and the steps of the engine -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt ControlFlow
open dealt.engine (Engine)

theorem gave_err {R : dealt.session.Pool → Stage → Prop} {q s} (h : R q s) (e : Abort) : Runs (ok (.Err e, q)) (some (.error e, s)) (Gave R) :=
  Runs.ok ⟨rfl, h⟩
theorem gave_ok {R : dealt.session.Pool → Stage → Prop} {q s} (h : R q s) (out : alloc.vec.Vec U8) :
    Runs (ok (.Ok out, q)) (some (.ok (bytes out.val), s)) (Gave R) := Runs.ok ⟨rfl, h⟩
theorem parts_eq [Dealing] (key : glaze_helped.key.dealt.Key) : dealt.session.parts key = ok ⟨key.group.val.d, key.groups⟩ := by
  simp only [dealt.session.parts, arc_deref, bind_tc_ok]

theorem request_any [Dealing] (hw : Words64) {g G} (h : IsGroup g G) (ℓ : pingo.engine.Layout) :
    dealt.names.request g ℓ ⦃ r => bytes r.val = Refine.Pingo.request (List.range 25) ℓ.blocks.val ℓ.attempts.val ⦄ := by
  have n := h.sizes.2.1
  have m := hw.max
  unfold dealt.names.request dealt.names.request_loop
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec Usize => nats v.val = List.range 25) ?_ fun v hv => ?_
  · refine index_loop _ (fun k (v : alloc.vec.Vec Usize) => nats v.val = List.range k) _ _ _ _ (by simp) rfl ?_ ?_
    · intro k it it' v hk e hv
      have : v.val.length = k.val := by simpa using congrArg List.length hv
      simp only [dealt.names.request_loop.body, e, bind_tc_ok]
      step as ⟨w, hw⟩
      exact ⟨_, rfl, by rw [hw, nats_append, hv, List.range_succ]; rfl⟩
    · intro it it' v e hv
      simp only [dealt.names.request_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, n ▸ hv⟩
  have : v.val.length = 25 := by simpa using congrArg List.length hv
  have := request_spec hw (alloc.vec.Vec.deref v) ℓ (by simp [this])
  rwa [deref_val, hv] at this

theorem opens' : Opens' := by
  intro _ hw key S O live x most fresh hk
  have t := hk.group.sizes.1
  have m64 := hw.max
  unfold dealt.session.Pool.name Signer.opens
  simp only [arc_deref, bind_tc_ok, run_bind, run_get, Option.bind_eq_bind, Option.bind_some]
  refine Runs.step ?_; step with reader_new_spec as ⟨r, _, l0⟩
  refine Runs.step ?_; step as ⟨i1, h1⟩
  rw [show 50 = i1.val by omega]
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
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_done]
  refine Runs.step ?_; step with done_spec l6 as ⟨d, hd⟩
  subst hd
  split
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [branch_ok, bind_tc_ok, Option.bind_some, run_need]
  have : a.val * b.val < 2 ^ 32 := by nlinarith
  refine Runs.step ?_; step as ⟨n, hn⟩
  refine Runs.step ?_
  step with request_any hw hk.group ⟨a, b⟩ as ⟨v, hv⟩
  have ne : Shared0Slice.Insts.CoreCmpPartialEqVec.ne Global core.cmp.PartialEqU8 x v = ok (!decide (x.val = v.val)) := by
    unfold Shared0Slice.Insts.CoreCmpPartialEqVec.ne core.cmp.sameList
    split
    · rw [core.cmp.listEq_lawful _ (fun x y => by simp [core.cmp.impls.PartialEqU8.eq, liftFun2])]; simp
    · have : x.val ≠ v.val := fun e => by simp_all
      simp [this]
  have most' : pingo.params.MOST_ATTEMPTS ⦃ m => m.val = 2 ^ 16 ⦄ := by
    unfold pingo.params.MOST_ATTEMPTS
    have w : System.Platform.numBits = 64 := hw
    step as ⟨m, hm, _⟩
    rw [hm, Usize.size, Usize.numBits, UScalarTy.numBits, w]; rfl
  rw [ne, bind_tc_ok, ← hv, ← hn]
  split
  · rename_i k
    rw [if_neg fun h => by simp [bytes_inj.1 h.1] at k]; exact Runs.ok rfl
  have same : x.val = v.val := by rename_i k; simpa using k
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
  rw [if_pos ⟨by rw [same], fine⟩]
  refine Runs.some ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (bytes_spec (laws hw) _ (named' "pingo/fresh" (by simp)) _ (by simp)) fun y hy => ?_
  step as ⟨z, hz⟩
  simp only [to_vec_eq, bind_tc_ok, spec_ok]
  have e : bytes z.val = read (stream cshake "pingo/fresh" [bytes fresh.val]) 0 32 := by rw [hz, hy]; simp [parts]
  refine ⟨by simpa using e, rfl, ⟨rfl, rfl, la, lb, hn ▸ fine.1, hn ▸ fine.2.1⟩, rfl, e, ?_⟩
  show (bytes x.val).length < _
  rw [same, hv]; simp [Refine.Pingo.request, two, List.length_flatMap]

section
variable [Dealing] {key : glaze_helped.key.dealt.Key} {S : Signer} {O : Outside} {live} {p : dealt.session.Pool} (c : Ctx key S O live p.layout) {s}
  (h : Stands S O live key p s)
include c h

omit h in
theorem due_step : ∀ s, Stands S O live key p s → dealt.session.Pool.roots_due p ⦃ r => r = match (generalizing := false) s with | .coins _ e => O.last e | _ => false ⦄ := by
  intro s h
  have := h.2.2
  unfold dealt.session.Pool.roots_due
  cases e : p.stage <;> rw [e] at this <;> cases s <;> first | exact this.elim | skip
  all_goals simp only [spec_ok]
  obtain ⟨-, rfl, -⟩ := this
  rw [c.meets.last, bind_tc_ok]
  split <;> simp_all

theorem coins_step (x : Slice U8) (u) :
    Runs (dealt.session.Pool.coins p x u) (Signer.pooling (S.coins O (bytes u.val)) (bytes x.val) s) (Gave (Stands S O live key)) := by
  obtain ⟨hk, hl, this⟩ := h
  have en : Stands S O live key { p with stage := .Ended } .ended := ⟨hk, hl, trivial⟩
  unfold dealt.session.Pool.coins
  cases e : p.stage <;> simp only [core.mem.replace, uncurry_apply_pair] <;> rw [e] at this <;> cases s <;>
    first | exact this.elim | exact Runs.ok ⟨rfl, en⟩ | skip
  rename_i pid e' _ _
  obtain ⟨rfl, rfl, lv⟩ := this
  simp only [c.meets.last, bind_tc_ok, Signer.pooling, Signer.coins, run_bind, run_need, arc_deref, hk, parts_eq]
  cases hv : O.last e'
  swap
  · simp only [if_true, Bool.true_eq_false, if_false]; exact gave_err en _
  simp only [Bool.false_eq_true, if_false, if_true, Option.bind_eq_bind, Option.bind_some, run_get, run_ends]
  refine Runs.step (spec_mono (pool_draws_spec c pid 11#u8 u) fun d hd => ?_)
  refine Runs.step (spec_mono (Glaze.key_spec d hd) ?_)
  rintro ⟨note, d'⟩ ⟨hn, -⟩
  simp only [uncurry_apply_pair, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  have es : bytes note.val = read (S.draws' (bytes pid.val) 11 (bytes u.val)) 0 32 := hn
  rw [← es]
  have st := c.meets.step e' _ x note lv
  rcases hy : O.step e' (bytes x.val) (bytes note.val) with _ | y <;> rw [hy] at st
  · rw [show Engine.step e' ⟨key.group.val.d, key.groups⟩ x note = div from st]; show _ = _; simp
  · refine Runs.step (spec_mono st fun r hr => ?_)
    rcases r with (⟨e2, out⟩ | cs) | a <;> rcases y with a' | (y | y) <;> first | exact hr.elim | skip
    · obtain ⟨rfl, h2, h3⟩ := hr
      have := gave_ok (R := Stands S O live key) (q := { p with stage := .Coins pid y.1 }) (s := .coins (bytes pid.val) y.1) ⟨hk, hl, rfl, rfl, h3⟩ out
      rw [h2] at this; rw [branch_ok, bind_tc_ok]; exact this
    · rw [branch_ok, bind_tc_ok]; exact gave_err en _
    · cases (show a = a' from hr)
      rw [branch_err, bind_tc_ok]
      simp only [residual_err, bind_tc_ok]
      exact gave_err en _

theorem start_step (x : Slice U8) :
    Runs (dealt.session.Pool.start p x) (Signer.pooling (S.start O) (bytes x.val) s) (Gave (Stands S O live key)) := by
  obtain ⟨hk, hl, this⟩ := h
  have en : Stands S O live key { p with stage := .Ended } .ended := ⟨hk, hl, trivial⟩
  have m := c.words.max
  have t := c.isKey.group.sizes.1
  have jT := c.isKey.place.2.1
  unfold dealt.session.Pool.start dealt.session.Pool.listed
  cases e : p.stage <;> simp only [core.mem.replace, uncurry_apply_pair] <;> rw [e] at this <;> cases s <;> first | exact this.elim | skip
  any_goals (simp only [bind_tc_ok, uncurry_apply_pair, branch_err, residual_err]; exact gave_err en _)
  rename_i req fresh _ _
  obtain ⟨rfl, rfl, lr⟩ := this
  simp only [arc_deref, bind_tc_ok, hk, Signer.pooling, Signer.start, run_bind, run_get, run_need, Option.bind_eq_bind, Option.bind_some,
    bind_assoc, bytes_length]
  refine Runs.step (spec_mono (party_spec c) fun j hj => ?_)
  refine Runs.step ?_; step as ⟨a, ha⟩
  refine Runs.step ?_; step as ⟨i, hi⟩
  by_cases q : x.val.length = 32 * 25
  swap
  · rw [if_pos (by simp; scalar_tac), if_neg q]
    simp only [bind_tc_ok, uncurry_apply_pair, branch_err, residual_err]; exact gave_err en _
  rw [if_neg (by simp; scalar_tac), if_pos q]
  simp only [bind_assoc]
  refine Runs.step ?_; step as ⟨i3, h3⟩
  refine Runs.step ?_; step as ⟨w, hw1, hw2⟩
  rw [Nm.full_index, bind_tc_ok, ne_of_eq _ (slice_eq w _), bind_tc_ok]
  have same : w.val = fresh.to_slice.val ↔ ((bytes x.val).drop (32 * S.j)).take 32 = bytes fresh.val := by
    rw [← bytes_drop, ← bytes_take, bytes_inj, hw1, h3, ha, hj, to_slice_val]; simp [List.slice]
  by_cases q2 : w.val = fresh.to_slice.val
  swap
  · simp only [q2, decide_false, Bool.not_false, if_true, if_neg (mt same.2 q2), bind_tc_ok, uncurry_apply_pair, branch_err, residual_err]
    exact gave_err en _
  simp only [q2, decide_true, Bool.not_true, Bool.false_eq_true, if_false, if_pos (same.1 q2), bind_assoc]
  refine Runs.step (spec_mono (pool_spec (laws c.words) key.group.val.kid (alloc.vec.Vec.deref req) x (by simp [Short] at lr ⊢; omega)
    (by simp [Short]; omega)) fun pid hp => ?_)
  simp only [bind_tc_ok, uncurry_apply_pair, branch_ok, hk, parts_eq]
  rw [deref_val, c.isKey.group.names.1] at hp
  have st := c.meets.start pid p.layout (by rw [hl.1, hl.2.1]; exact hl.2.2.2.2.1) (by rw [hl.1, hl.2.1]; exact hl.2.2.2.2.2)
  rw [hl.1, hl.2.1, hp] at st
  rcases hy : O.start (poolName S.kid (bytes req.val) (bytes x.val)) S.blocks S.size with _ | y <;> rw [hy] at st
  · rw [show Engine.start ⟨key.group.val.d, key.groups⟩ pid p.layout = div from st]; show _ = _; simp
  · refine Runs.step (spec_mono st ?_)
    rintro ⟨e1, out⟩ ⟨h1, h2, h3⟩
    have := gave_ok (R := Stands S O live key) (q := { p with stage := .Coins pid e1 }) (s := .coins _ y.1) ⟨hk, hl, hp, h1, h3⟩ out
    rw [show bytes out.val = y.2 from h2] at this; exact this

end

theorem coins : Coins := fun hw _ _ _ _ _ _ x hk hm h =>
  have c : Ctx _ _ _ _ _ := ⟨hw, hk, hm, h.2.1⟩
  ⟨start_step c h x, coins_step c h x, due_step c _ h⟩

end Refine.PingoHelped.Dealt
