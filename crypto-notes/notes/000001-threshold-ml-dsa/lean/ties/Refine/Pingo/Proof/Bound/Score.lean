import Refine.Pingo.Proof.Bound.Score.Gated
import Refine.Pingo.Proof.Bound.Score.Open
import Refine.Pingo.Proof.Bound.Score.Loop
/-! # Score -/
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
theorem score_step (x : Slice U8) : Runs (session.bound.Pool.score p x) (blocking (fun y tr _ b => score K O y tr b) (bytes x.val) s) (Gave (Stands K O live key)) := by
  unfold session.bound.Pool.score
  rw [Cm.arc, bind_tc_ok, h.1.1]
  obtain ⟨pool, ready, e⟩ | e : (∃ a b, p.plain.stage = .Ready a b) ∨ ∀ a b, p.plain.stage ≠ .Ready a b := by
    cases p.plain.stage <;> simp
  swap
  · have := unready h e (fun y tr _ b => score K O y tr b) (bytes x.val)
    cases e' : p.plain.stage <;> first | exact this | exact (e _ _ e').elim
  obtain ⟨y, tr, m, hh, rfl⟩ := ready_of h e
  obtain ⟨hk, hl, -, rfl, -, late, -, -⟩ := parts h e
  rw [e]
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine block_frame c h e x _ _ rfl _ (fun a q s1 r => ⟨⟨s1⟩, rfl, by simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]⟩) (fun _ _ _ => by simp [score, run_throw]) ?_
  intro b u q s1 r s l tk
  have hu := tk.held
  have hq := tk.pid
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  generalize hh[b.val]! = v at hu ⊢
  cases u <;> cases v <;> first | exact hu.elim | exact Runs.ok ⟨_, rfl, rfl⟩ | skip
  rename_i early drawn bound leaves a ct mu cms padded
  obtain ⟨he, hd, rfl, rfl, rfl, rfl, lc, lp⟩ := hu
  have hw := c.words
  have row := (seats Γ K.j _ c.isKey.row.1)
  have act := c.isKey.row.1.1.active
  simp only [score, run_bind, run_orElse, Cm.arc, bind_tc_ok]
  refine Runs.step (spec_mono (turn_of_spec c b) fun r4 h4 => ?_)
  rcases hp4 : K.part (b.val % Γ.turns) with _ | part <;> rw [hp4] at h4 <;> rcases r4 with t | e4 <;> first | exact h4.elim | skip
  · cases h4
    simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨_, rfl, rfl⟩
  simp only [branch_ok, bind_tc_ok, Option.elim_some, Option.bind_eq_bind, Option.bind_some, run_bind]
  refine (act ▸ arrays_reads l 48#usize key.group.val.d.row.active).bind (fun sds r' z s' _ hz l' _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨_, rfl, rfl⟩
  obtain ⟨rfl, lz⟩ := hz
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_bind]
  have tk32 : Reading (fun (a : Slice U8) b => bytes a.val = b ∧ b.length = 32) (wire.Reader.take r' 32#usize) r' (take 32) s' := take_reads l' 32#usize
  refine tk32.bind (fun sum r6 v s6 _ es l6 _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨_, rfl, rfl⟩
  obtain ⟨rfl, lsum⟩ := es
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_bind, run_done]
  refine Runs.step (spec_mono (gated_spec c bound.ct sum (by simpa using lsum)) ?_)
  rintro _ rfl
  refine Runs.step (spec_mono (done_spec l6) ?_)
  rintro _ rfl
  by_cases hs0 : s6 = []
  swap
  · simp only [if_neg hs0, branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨_, rfl, rfl⟩
  subst hs0
  simp only [if_true, branch_ok, bind_tc_ok, Option.bind_eq_bind, Option.bind_some, run_bind, run_need, decide_eq_true_eq]
  split_ifs with gt
  swap
  · exact Runs.ok ⟨_, rfl, rfl⟩
  simp only [Option.bind_some, run_bind]
  refine Runs.step (spec_mono row.1 fun i hi => ?_)
  have pos : 0 < Γ.turns := by unfold Family.turns; split <;> [omega; exact K.j.pos]
  refine Runs.step ?_
  step as ⟨i1, hi1⟩
  rw [hi] at hi1
  refine Runs.step (spec_mono (row.2.1 i1 (hi1 ▸ Nat.mod_lt _ pos)).1 fun v hv => ?_)
  refine Runs.step (spec_mono (parties_spec c _ (List.ofFn (Γ.seat K.j b.val)) (by simpa [hi1, seat_mod, List.map_ofFn, Function.comp_def] using hv)) fun w hw1 => ?_)
  rw [List.map_ofFn] at hw1
  have lw : (alloc.vec.Vec.deref w).length = Γ.row.active := by simpa [nats] using congrArg List.length hw1
  have sz := c.size
  rw [bytes_length] at lc lp
  refine Runs.step (spec_mono (open_spec hw q.pid ready.tr b _ (alloc.vec.Vec.deref bound.cms) (alloc.vec.Vec.deref bound.padded)
    (alloc.vec.Vec.deref sds) (by simp; omega) (by rw [lw]; simpa [act] using lz.ge) (by rw [lw]; simp; omega)) fun r7 h7 => ?_)
  simp only [deref_val, hq, hw1, lw] at h7
  rw [opened_run]
  rw [show (K.party ∘ Γ.seat K.j b.val) = fun s => K.party (Γ.seat K.j b.val s) from rfl] at h7
  generalize ho : openedBy _ _ _ _ _ = ov at h7 ⊢
  rcases ov with e7 | cl <;> rcases r7 with cells | e8 <;> first | exact h7.elim | skip
  · cases h7
    simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨_, rfl, rfl⟩
  obtain ⟨sl, hsl⟩ := Option.isSome_iff_exists.1 ((c.slot_some b.val).2 he.1)
  obtain ⟨o1, o2⟩ := openedBy_ok ho
  rw [bytes_length, lp, Nat.mul_div_cancel _ (by norm_num)] at o1
  simp only [branch_ok, bind_tc_ok, hsl, Except.map, Option.bind_some, Option.elim_some]
  refine Runs.step (spec_mono (Sr.steer_all_spec c bound.mu (alloc.vec.Vec.deref cells) (alloc.vec.Vec.deref drawn.void) a
    (by rw [deref_val]; exact hd.2.2.2.1) hd.1 cl (by rw [deref_val]; exact h7) o1 o2) fun picks hpk => ?_)
  refine Runs.step (spec_mono (draws_spec c q.pid b 7#u8 bound.ct.to_slice (by simp)) fun d hd1 => ?_)
  rw [hq, to_slice_val, show byte 7#u8 = 7 from rfl] at hd1
  have na := hl.2
  have mx := hw.max
  refine Runs.step ?_
  step as ⟨i2, hi2⟩
  refine Runs.bind (scored_runs c b drawn _ t part h4 hp4 y.pid _ a hd sl hsl cl picks hpk _ d hd1 (alloc.vec.Vec.with_capacity U8 i2) rfl []) ?_
  rintro ⟨r8, _, _, out⟩ (e9 | z) - ⟨rfl, h9⟩
  · cases h9; simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨_, rfl, rfl⟩
  obtain ⟨x', rfl, a1, a2, a3, a4, a5, a6⟩ := h9
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Runs.some (spec_bind (put_spec tk _) ?_)
  rintro ⟨_, s2⟩ ⟨⟨w2, rfl, hw2⟩, hs2⟩
  refine (spec_ok _).2 ⟨out, _, w2, ⟨s2⟩, rfl, a5, hw2, hs2, ⟨he, hd, rfl, ⟨by simp [a1], by simp [a2], by simp [a3], a4, by simp [a1], fun k c' n hk => ?_⟩,
    fun k u w hk hw => ?_⟩, by simp⟩ <;> rw [List.getElem?_map, Option.map_eq_some_iff] at hk <;> obtain ⟨⟨_, o⟩, hk, rfl⟩ := hk
  swap
  · exact (a6 k u.1 u.2 o hk).2.2.2.2 w hw
  obtain ⟨b1, b2, b3, b4, -⟩ := a6 k c' n o hk
  refine ⟨b1, b2, b3, fun s' hs' => ?_⟩
  obtain rfl : sl = s' := Option.some.inj (hsl.symm.trans hs')
  rw [← b4, List.getElem!_eq_getElem?_getD, List.getElem?_map, hk]; rfl

end Bound
end Refine.Pingo
