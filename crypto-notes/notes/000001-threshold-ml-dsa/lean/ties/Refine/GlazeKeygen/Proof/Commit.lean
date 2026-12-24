import Refine.GlazeKeygen.Proof.Commit.Check
/-! # Rounds 3 and 4 -/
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
open Refine.Pingo (run_bind run_take run_orElse run_need run_pure run_done run_ends run_map branch_ok branch_err residual_err)
open Refine.Pingo.Sto (cell cell_set vget vmut sget aget grid_spec)
open Refine.Pingo.Kg (cut_slice same_list hashed_length digest64_spec finish_spec)
open Refine.Pingo.Nm (full_index)
open ControlFlow
open Refine.Pingo (reader_new_spec done_spec)
open Refine.Pingo.Kg (take_at)

theorem agreed_length (r : Run) (f : ℕ → Bytes) (hf : ∀ j, (f j).length = 32) : (r.k.others.flatMap f).length = 32 * r.k.others.length := by
  rw [Pingo.Sto.flat_len _ _ 32 hf, mul_comm]
variable [pingo.Keys]
variable (hw : Words64)
include hw
set_option maxRecDepth 20000 in
theorem commit_runs {x r} (h : Stands x r) (h2 : r.round = 2) (msg : Slice U8) {W} {I : Workers W} {w} (hI : Returns I w) :
    Runs (x.commit I msg w) (r.commit (bytes msg.val)).run (Stepped x r) := by
  have mx := Pingo.Words64.max hw
  obtain ⟨l1, l2, l3, l4⟩ := h.known h2.ge
  obtain ⟨k1, k2, k3, k4⟩ := h.early h2.le
  have R : Rooted x r := ⟨h.setup, h.i, l4⟩
  have sz := R.size
  have lo := R.count
  have sd : text x.seeds.val = r.k.seeds := h.seeds.trans (if_pos (.inl h2.le))
  unfold run.KeyGen.commit Run.commit
  refine Runs.step ?_; step with reader_new_spec msg as ⟨d, _, hd⟩
  refine Runs.step (spec_mono R.cls.n fun N hN => ?_)
  refine Runs.step ?_; step as ⟨n, hn⟩
  rw [run_bind]
  refine (take_at hd n _ (by omega)).bind (fun a r1 a' s1 _ ha h1 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨rfl, la⟩ := ha
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Runs.step ?_; step as ⟨n1, hn1⟩
  refine Runs.step ?_; step as ⟨n2, hn2⟩
  rw [run_bind]
  refine (take_at h1 n2 _ (by omega)).bind (fun b r2 b' s2 _ hb h2' _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨rfl, lb⟩ := hb
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Runs.step ?_; step with done_spec h2' as ⟨e, he⟩
  rw [he, run_bind, run_done, Option.bind_eq_bind, Option.bind_some]
  split
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [branch_ok, bind_tc_ok]
  rw [run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
  refine Runs.step (spec_mono (coins_open_spec R ⟨l1, l2⟩ a (by simpa using la)) fun c1 e1 => ?_)
  by_cases q1 : c1 = true
  swap
  · rw [if_neg q1, if_neg fun c => q1 (e1.2 c.1)]; exact Runs.ok rfl
  rw [if_pos q1]
  refine Runs.step (spec_mono (roots_agree_spec R l3 ⟨k2, k3⟩ b (by simpa using lb)) fun c2 e2 => ?_)
  by_cases q2 : c2 = true
  swap
  · rw [if_neg q2, if_neg fun c => q2 (e2.2 c.2)]; exact Runs.ok rfl
  rw [if_pos q2, if_pos (And.intro (e1.1 q1) (e2.1 q2))]
  simp only [alloc.vec.Vec.clear, bind_tc_ok]
  refine Runs.step (spec_mono (toss_spec x.sid a) ?_)
  rintro ⟨rho, salt⟩ ⟨er, es⟩
  dsimp only at er es
  rw [l3] at er es
  rw [← er, ← es]
  simp only [uncurry_apply_pair]
  obtain ⟨s, es'⟩ : ∃ s : Run, s = { r with rho := bytes rho.val, k := { r.k with salt := bytes salt.val } } := ⟨_, rfl⟩
  have S (y : run.KeyGen) (a : y.s = x.s) (b : y.i = x.i) (c : y.roots = x.roots) : Rooted y s := by
    subst es'; exact ⟨a ▸ R.setup, b ▸ R.i, c ▸ R.roots⟩
  have s1 : bytes x.sid.val = s.k.sid := es' ▸ l3
  have s2 : bytes salt.val = s.k.salt := es' ▸ rfl
  have s3 : Seeded x.seeds.val.val s.k := es' ▸ ⟨sd, h.lengths⟩
  have s4 : bytes x.run.val.val = s.run := es' ▸ k1
  have s5 : bytes rho.val = s.rho := es' ▸ rfl
  refine Runs.step (spec_mono (check_does hw (S { x with sent := alloc.vec.Vec.new _, salt := salt, rho := rho } rfl rfl rfl) s1 s2 s3 hI) fun c hc => ?_)
  rw [run_bind, run_need, Option.bind_eq_bind, Option.bind_some, show ({ r.k with salt := bytes salt.val } : Held) = s.k from es' ▸ rfl]
  split_ifs at hc with g
  swap
  · rw [hc, if_neg g]; simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨entries, t, rfl, c1, c2⟩ := hc
  rw [if_pos g]
  simp only [branch_ok, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  refine Runs.step (spec_mono (again_spec hw (S { x with sent := alloc.vec.Vec.new _, salt := salt, rho := rho, entries := entries } rfl rfl rfl)
    s1 s2 s3 g.1 c2 _ (deref_val _)) ?_)
  rintro _ rfl
  simp only [branch_ok, bind_tc_ok]
  rw [run_bind, show ({ r with rho := bytes rho.val, k := s.k } : Run) = s from es' ▸ rfl]
  refine Runs.bind (contribution_spec hw (S { x with sent := alloc.vec.Vec.new _, salt := salt, rho := rho, entries := entries } rfl rfl rfl)
    s2 s4 s5 c2 _ (deref_val _) _) ?_
  rintro (z | e) (e' | ⟨v, m⟩) - q
  · exact q.elim
  swap
  · cases (show e = e' from q); simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  swap
  · exact q.elim
  obtain ⟨-, (hz : text z.val = pack s.k.c.centred v ++ _ ++ _)⟩ := q
  simp only [branch_ok, bind_tc_ok, run_pure]
  refine Runs.some ?_
  obtain ⟨zr, ezr⟩ := Mldsa.array_zeroize_returns (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) x.run.val
  obtain ⟨ss, b2, e3, e4, hb⟩ := empty_spec R.cls
  obtain ⟨z1, ez1, hz1⟩ : ∃ z1, (if b2 = true then ok x.seeds else zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize (alloc.vec.Vec.Insts.ZeroizeZeroize
      (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) x.seeds) = ok z1 ∧ text z1.val = if r.k.c.sets = [] then r.k.seeds else [] := by
    by_cases em : r.k.c.sets = []
    · exact ⟨_, if_pos (hb.2 em), by rw [if_pos em, sd]⟩
    · refine ⟨⟨alloc.vec.Vec.new _⟩, ?_, by rw [if_neg em]; rfl⟩
      rw [if_neg fun c => em (hb.1 c), zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize]
      show (alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize _ _ >>= _) = _
      rw [Pingo.wipe_vec _ fun _ => ⟨_, rfl⟩, bind_tc_ok]
  rw [zeroize.Zeroizing.Insts.ZeroizeZeroize.zeroize]
  simp only [ezr, e3, e4, ez1, bind_tc_ok, lift, ct.open]
  have lr : x.roots.val.val.length ≤ 25 := by have := congrArg List.length l4; simp [strs] at this; omega
  refine spec_bind (waiting_spec _ lr) fun gd hg => ?_
  step with number_spec x.i as ⟨u, hu⟩
  refine spec_bind (hash_spec "glaze/key-commit" _ (labels _ (by decide)) _) fun y hy => ?_
  step with digest64_spec hy as ⟨own, ho⟩
  step as ⟨i3, _⟩
  step as ⟨i4, _⟩
  step as ⟨i5, _⟩
  refine spec_bind R.cls.polys fun p hp => ?_
  simp only [alloc.vec.Vec.with_capacity]
  step as ⟨o1, eo1⟩
  step as ⟨i6, e6⟩
  have eown : bytes own.val = hashed "glaze/key-commit" (s.k.sid ++ two s.k.i ++ text z.val) 64 := by
    rw [ho, ← s1, ← (S x rfl rfl rfl).i.1]; simp [hu, text]
  refine spec_bind (commit_loop_spec hw (S { x with run := ⟨zr⟩, seeds := z1, sent := alloc.vec.Vec.new _, own := own, salt := salt, rho := rho, entries := entries, opening := z, guard := gd } rfl rfl rfl) s2 k4 c2 i6 p (es' ▸ by show _ = r.k.c.N - 1; omega) (es' ▸ hp) o1 (by simp [eo1])) ?_
  rintro ⟨ex, out⟩ ⟨x1, x2⟩
  refine (spec_ok _).2 ⟨out, rfl, ?_, rfl, fun n hn => ?_⟩
  · have : text o1 = bytes own.val := by simp [text, eo1]
    rw [x2, this, eown, hz]; subst es'; rfl
  subst es'
  refine ⟨⟨h.setup, h.i, h.signer, h.held, h.lengths⟩, ⟨hn, by simp, by simp [h2]⟩, eown.trans (by rw [hz]), fun c => by simp [h2] at c,
    fun c => by simp [h2] at c, hz1.trans (if_congr (by simp [h2]) rfl rfl), fun _ => ⟨l1, l2, l3, l4⟩, fun _ => ⟨rfl, rfl, hz, ?_, x1, c1, ?_⟩⟩
  · simp only [List.length_append, pack_length, Run.draw, hashed_length, Setup.opening, h.setup.2]; omega
  · rw [hg]; dsimp only; rw [l4, c1]; rfl
theorem open_runs {x r} (h : Stands x r) (h3 : r.round = 3) (msg : Slice U8) : Runs (x.open msg) (r.open (bytes msg.val)).run (Stepped x r) := by
  obtain ⟨l1, l2, l3, l4⟩ := h.known (by omega)
  obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := h.tossed h3.ge
  have le : x.expected.val.val.length = 32 * r.k.others.length := by
    rw [← bytes_length, show bytes _ = _ from t5, agreed_length r (fun j => r.agree j r.k.i j) fun _ => hashed_length ..]
  unfold run.KeyGen.open Run.open
  refine Runs.step ?_; step with reader_new_spec msg as ⟨d, _, hd⟩
  rw [run_bind]
  refine Runs.bind (list_spec h.toFixed h.own hd) ?_
  rintro ⟨u | e, y, d1⟩ (e' | ⟨l, m⟩) - ⟨-, g⟩
  · exact g.elim
  swap
  · cases (show e = e' from g); simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  swap
  · exact g.elim
  obtain ⟨hm, v, (rfl : y = _), (rfl : _ = l), lv⟩ := g
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  rw [run_bind]
  refine (take_at hm _ _ (by simpa using le)).bind (fun a r1 a' s1 _ ha h1 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨rfl, la⟩ := ha
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Runs.step ?_; step with done_spec h1 as ⟨e, he⟩
  rw [he, run_bind, run_done, Option.bind_eq_bind, Option.bind_some]
  split
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [branch_ok, bind_tc_ok]
  rw [run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
  refine Runs.step (spec_mono (same_spec _ a (by simp at la; simp [le, la])) fun b hb => ?_)
  rw [deref_val, show bytes _ = _ from t5] at hb
  by_cases g : b = true
  swap
  · rw [if_neg g, if_neg fun c => g (hb.2 c.symm)]; exact Runs.ok rfl
  rw [if_pos g, if_pos (hb.1 g).symm]
  refine Runs.step ?_; step as ⟨o, eo⟩
  refine Runs.ok ⟨o, rfl, by rw [text, eo, deref_val]; exact t3, rfl, fun n hn => ?_⟩
  exact ⟨⟨h.setup, h.i, h.signer, h.held, h.lengths⟩, ⟨hn, by simp, by simp [h3]⟩, h.own, fun c => by simp [h3] at c, fun c => by simp [h3] at c,
    h.seeds.trans (if_congr (by simp [h3]) rfl rfl), fun _ => ⟨rfl, lv, l3, l4⟩, fun _ => ⟨t1, t2, t3, t4, t5, t6, t7⟩⟩

end Refine.GlazeKeygen
