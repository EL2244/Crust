import Refine.PingoHelped.Proof.Dealt.Steps.LinkBase
/-! # Link -/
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

theorem links : Links := by
  intro _ hw key S O live p s x hk hm ⟨h1, h2, h3⟩ u
  have c : Ctx key S O live p.layout := ⟨hw, hk, hm, h2⟩
  have big := hw.max
  unfold dealt.session.Pool.link
  simp only [core.mem.replace, uncurry_apply_pair]
  have ended : Stands S O live key { p with stage := .Ended } .ended := ⟨h1, h2, trivial⟩
  obtain ⟨k, ℓ, st⟩ := p
  cases st <;> cases s <;> first | exact h3.elim | exact Runs.ok (y := (_, _)) ⟨rfl, ended⟩ | skip
  rename_i r lst y lst'
  obtain ⟨hp, rfl⟩ := h3
  obtain rfl : k.val = key := h1
  have ⟨p1, p2, p3, p4, p5, _⟩ := hp []
  have len : r.common.val.length = 25 := by rw [← p4, ← p3]; simp
  simp only [alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, Signer.pooling, Signer.link, run_bind, run_get, run_need, Option.bind_eq_bind,
    Option.bind_some]
  refine Runs.step ?_; step with party_spec c as ⟨me, hme⟩
  refine Runs.step ?_; step as ⟨i2, hi2⟩
  by_cases l : x.length = 32 * 25
  swap
  · rw [if_pos (by scalar_tac), if_neg (by simpa using l)]
    exact Runs.ok (y := (_, _)) ⟨rfl, ended⟩
  rw [if_neg (by scalar_tac), if_pos (by simpa using l)]
  refine Runs.step ?_; step with Lk.opened_spec c (hp []) x l as ⟨b, hb⟩
  cases b
  · rw [if_neg (by simp), if_neg (by simpa using hb)]
    exact Runs.ok (y := (_, _)) ⟨rfl, ended⟩
  rw [if_pos rfl, if_pos (hb.1 rfl)]
  have j := hk.place.2.1
  obtain ⟨q1, q2, q3, q4, q5, q6, q7, -⟩ := p2
  have n := h2.2.2.2.2.2
  refine Runs.step ?_
  step with (hashes' hw lst lst x x me (alloc.vec.Vec.deref (alloc.vec.Vec.new _)) (by scalar_tac) (by scalar_tac) (by simp)).2.2.2.1 r.passed.coins
    (by have := congrArg List.length q1; simp at this; scalar_tac) as ⟨tr, htr⟩
  refine Runs.step ?_
  step with ((names' hw _ _ _ hk.group h2).2.2.2.2.2.2.2.1 r.pid me me (by omega)).2.1 as ⟨d, hd⟩
  rw [q1, q2] at htr
  rw [p1, hme] at hd
  simp only [run_ends, ← htr, Option.map_eq_bind, Option.bind_assoc, Function.comp_def, Option.bind_some]
  refine Runs.bind (hm.make d _ hd hk.group.plan.2.1.symm hk.place.1.symm) fun made z _ ⟨m1, m2, m3, m4, m5, m6, m7, m8, _⟩ => ?_
  refine Runs.step ?_; step with pool_draws_spec c as ⟨dr, hdr⟩
  refine Runs.step ?_; step with kappa_half_spec _ S.κ hk.turn.2.1 as ⟨a, ha⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  refine Runs.step ?_; step as ⟨v, hv⟩
  have g : y.common[S.j]! = bytes v.val := by rw [← p3, owned_get _ _ (by omega), hv]; simp only [hme]
  have lv : v.val.length = S.rootedLength := by
    rw [← p5 _ (by rw [← p3]; exact List.mem_map_of_mem (List.getElem_mem (l := r.common.val) (n := me.val) (by omega))), hv]
    exact (bytes_length _).symm
  refine Runs.step ?_; step with Lk.pooled_bytes_spec c v.deref (by simpa using lv) as ⟨sent, hs1, hs2⟩
  refine Runs.step ?_; step with first_twin_spec c as ⟨f, hf⟩
  have lo : r.passed.own.val.length = S.first + (S.twins + 160) := by
    have := congrArg List.length q3
    rw [nats_length, q6] at this
    rw [this]; unfold Signer.first Group.twins; ring
  refine Runs.step ?_; step as ⟨s3, h3, _⟩
  simp only [dealt.session.Pool.twins, to_vec_eq, zeroize.Zeroizing.new, bind_tc_ok]
  have own : nats s3.val = y.passed.own.drop S.first := by rw [h3, hf, ← q3, nats, nats, List.map_drop]
  have := ((provers hw dr _ 0 (alloc.vec.Vec.deref made.zero) _ hdr (by simpa using m3)).2 (S.linkOf y (bytes tr.val) S.j z.root) S.twins
    ⟨tr, me, made.root, sent⟩ a S.κ (alloc.vec.Vec.deref ⟨s3⟩) (Lk.twins_lt c) ⟨rfl, hme, m2, by rw [hs1, deref_val, ← g]; rfl, by scalar_tac⟩ ha
    (fun t => (hk.turn.2.2 t).trans_lt (by norm_num)) (by simp [h3, hf, lo]) (fun b hb => q7 _ (by
      refine List.mem_of_mem_drop (i := S.first) ?_
      rw [← own]; exact List.mem_map_of_mem (by simpa using hb))) m7)
  rw [deref_val, vec_mk_val, own, p1] at this
  refine Runs.bind this ?_
  rintro ⟨b, _⟩ ⟨w, _⟩ e ⟨hr, -⟩
  simp only [Lk.run_lifted, uncurry_apply_pair]
  rcases b with b | b <;> rcases w with w | w <;> first | exact hr.elim | skip
  · have lw := Lk.link_length (Lk.twins_lt c) e
    obtain rfl : bytes b.val = w := hr
    rw [bytes_length] at lw
    have ll := congrArg List.length m1
    rw [bytes_length] at ll
    simp only [branch_ok, bind_tc_ok, lift]
    refine Runs.some ?_
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun o1 ho1 => ?_
    step
    simp only [vec_clone, Lk.clone_fp, bind_tc_ok]
    refine spec_bind (extend_spec _ _ (by simp [ho1]; omega)) fun o2 ho2 => (spec_ok _).2 ?_
    have e1 : bytes o1.val = z.root ++ bytes b.val := by simp [ho1, m2]
    have lr : z.root.length = 64 := by simp [← m2]
    exact ⟨by show bytes o2.val = _; rw [ho2, bytes_append, e1, deref_val, m1], rfl, h2, hp _, rfl, e1, by simp [lr], by simp [lr]; omega, m4, m8⟩
  · obtain rfl : b = w := hr
    simp only [branch_err, bind_tc_ok, residual_err]
    exact Runs.ok (y := (_, _)) ⟨rfl, ended⟩

end Refine.PingoHelped.Dealt
