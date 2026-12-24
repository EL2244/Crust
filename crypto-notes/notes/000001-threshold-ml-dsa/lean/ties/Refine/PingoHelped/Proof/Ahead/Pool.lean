import Refine.PingoHelped.Proof.Ahead.PoolRoot
import Refine.PingoHelped.Proof.Ahead.PoolEcho
/-! # Helpers ahead: the steps of a pool -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open Refine.Pingo.Signer (kappaWidths)
open glaze_helped.ahead
open ControlFlow
variable {Γ : Family} [glaze_helped.Ext] {key : glaze_helped.key.Key} {H : Holder Γ} {O : Outside} {live} (c : Ctx key H O live)
include c

theorem series_runs {p : pool.Pool} (hk : p.key.val = key) (hz : IsSizes p.z Γ H.Z) (q : pool.Passed) (e1 : q.series.val = []) (e2 : q.blocks.val = []) (fresh)
    (out : alloc.vec.Vec U8) (ho : out.val.length < 2 ^ 40) (m : Bytes) :
    Runs (pool.Pool.roots_loop ⟨0#usize, p.z.series⟩ p.key p.z.coin p.z.series p.z.blocks p.z.attempts p.z.holders p.z.signers p.stage fresh q out)
      ((range H.Z.series).mapM (fun s => (range H.Z.blocks).mapM fun i => H.leaves O (bytes q.pid.val) (bytes fresh.val) (s * H.Z.blocks + i)) m).run
      fun r y => ∃ ys, y = .ok (ys, m) ∧ ys.length = H.Z.series ∧ r.1.pid = q.pid ∧ r.1.coins = q.coins ∧ r.1.held = q.held ∧
        List.Forall₂ Seeded r.1.blocks.val ys.flatten ∧ ys.flatten.length = H.Z.series * H.Z.blocks ∧ r.1.series.val.length = ys.length ∧
        (∀ μ s, ∀ u ∈ r.1.series.val[s]?, SeriesIs H (bytes q.pid.val) μ s u (ys.map fun l => some (l.flatMap (·.2), false))[s]!) ∧
        bytes r.2.val = bytes out.val ++ (ys.mapIdx fun s l => ofFn (H.grove.root (input (bytes q.pid.val) [s, H.party]) (l.flatMap (·.2)))).flatten ∧
        r.2.val.length = out.val.length + 64 * ys.length := by
  have n1 := c.fine.1
  have z1 := hz.2.1
  unfold pool.Pool.roots_loop
  rw [List.range_eq_range' (n := H.Z.series)]
  refine mapM_from _ _ (fun ys (r : pool.Passed × alloc.vec.Vec U8) => r.1.pid = q.pid ∧ r.1.coins = q.coins ∧ r.1.held = q.held ∧
    List.Forall₂ Seeded r.1.blocks.val ys.flatten ∧ ys.flatten.length = ys.length * H.Z.blocks ∧ r.1.series.val.length = ys.length ∧
    (∀ μ s, ∀ u ∈ r.1.series.val[s]?, SeriesIs H (bytes q.pid.val) μ s u (ys.map fun l => some (l.flatMap (·.2), false))[s]!) ∧
    bytes r.2.val = bytes out.val ++ (ys.mapIdx fun s l => ofFn (H.grove.root (input (bytes q.pid.val) [s, H.party]) (l.flatMap (·.2)))).flatten ∧
    r.2.val.length = out.val.length + 64 * ys.length) _ 0#usize p.z.series _ (by simpa using z1.symm) _ m
    ⟨rfl, rfl, rfl, by rw [e2]; exact .nil, by simp, by simp [e1], by simp [e1], by simp, rfl⟩ ?_ ?_
  swap
  · rintro it it' ⟨r, o⟩ ys e hl ⟨g1, g2, g3, g4, g5, g6⟩
    simp only [pool.Pool.roots_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact ⟨_, rfl, hl, g1, g2, g3, g4, hl ▸ g5, g6⟩
  rintro s it it' ⟨r, o⟩ ys hs e hl ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩
  dsimp only at g1 g2 g3 g4 g6 g7 g8 g9
  have yl : ys.length = s.val := by simpa using hl
  simp only [pool.Pool.roots_loop.body, e, bind_tc_ok, uncurry_apply_pair]
  have rr := root_runs c (p := p) hk hz r s (by omega) fresh o (by omega) (by rw [g4.length_eq, g5, yl]) (g6.trans yl) m
  rw [g1] at rr
  rw [← Option.bind_fun_some (ExceptT.run _)]
  refine Runs.bind rr ?_
  rintro ⟨r', o'⟩ _ - ⟨l, w, u, rfl, f0, f1, f2, f3, f4, f5, f6, f7, f8⟩
  dsimp only at f1 f2 f3 f4 f6 f8
  refine Runs.ok ⟨_, _, rfl, rfl, f1, f2.trans g2, f3.trans g3, by rw [f4, List.flatten_append]; simpa using List.rel_append g4 f5,
    by simp only [List.flatten_append, List.length_append, g5]; simp [f0, add_one_mul], by simp [f6, g6], fun μ i v hv => ?_, ?_, ?_⟩
  · rw [f6] at hv
    rcases lt_or_ge i r.series.val.length with k | k
    · rw [List.getElem?_append_left k] at hv
      have := g7 μ i v hv
      rwa [List.map_append, getElem!_pos _ _ (by simp; omega), List.getElem_append_left (by simp; omega), ← getElem!_pos (ys.map _) i (by simp; omega)]
    · have : i = r.series.val.length := by have := (List.getElem?_eq_some_iff.1 hv).1; simp at this; omega
      subst this
      rw [List.getElem?_concat_length] at hv
      cases hv
      rw [List.map_append, getElem!_pos _ _ (by simp; omega), List.getElem_append_right (by simp; omega)]
      simpa [g6, yl] using f7 μ
  · rw [f8, g8, List.mapIdx_concat, List.flatten_concat, yl, List.append_assoc]
  · have := congrArg List.length f8
    rw [List.length_append, bytes_length, bytes_length, List.length_ofFn] at this
    rw [List.length_append, List.length_singleton]; dsimp only; omega

variable {p s} (h : Stands key H O live p s)
include h
theorem roots_step (x : Slice U8) (f) : Runs (pool.Pool.roots p x f) (Holder.pooling (H.roots O (bytes f.val)) (bytes x.val) s) (Gave (Stands key H O live)) := by
  obtain ⟨hk, hz, -⟩ := id h
  have en : Stands key H O live { p with stage := .Ended } .ended := ⟨hk, hz, trivial⟩
  unfold pool.Pool.roots Holder.pooling Holder.roots
  rw [run_bind, Option.map_eq_bind, Option.bind_eq_bind, Option.bind_assoc]
  refine Runs.bind (advance_runs c h x true) ?_
  rintro ⟨r, q⟩ y - ⟨rfl, hy⟩
  rcases r with ⟨e, out⟩ | a <;> rcases y with a' | ⟨⟨_, pid, n, cs, w⟩, m⟩ <;> first | exact hy.elim | skip
  swap
  · cases (show a = a' from hy)
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
    exact gave_err en _
  obtain ⟨-, rfl, -, -, -, g6, g7⟩ := hy
  dsimp only at g6 g7
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  rcases e1 : e.coins with _ | coins <;> rw [e1] at g6 <;> rcases cs with _ | cs <;> first | exact g6.elim | exact gave_err en _ | skip
  rcases e2 : e.powers with _ | pw <;> rw [e2] at g7 <;> rcases w with _ | μ <;> first | exact g7.elim | exact gave_err en _ | skip
  simp only [arc_deref, bind_tc_ok, hk, parts_eq']
  refine Runs.step (spec_mono (new_spec (c.rigged hz) e.pid pw g7.1 g7.2) fun held kp => ?_)
  rw [signs_spec c (q := { p with stage := .Ended }) hk hz, bind_tc_ok]
  by_cases g : Signs H.rig
  swap
  · simp only [g, decide_false, Bool.false_eq_true, if_false, vec_clone, bind_tc_ok]
    exact gave_ok (S := Stands key H O live) (q := { p with stage := .Rooted ⟨e.pid, coins, held, .new _, .new _⟩ (.new _) }) (s := .rooted ⟨_, cs.2, cs.1, μ, [], []⟩ [])
      ⟨hk, hz, fun _ _ => ⟨rfl, g6.2.1, g6.1, g6.2.2, kp, rfl, rfl, fun q => absurd q g, fun _ _ h => (by cases h), fun _ _ h => (by cases h)⟩, rfl, fun q => absurd q g⟩ _ rfl
  simp only [g, decide_true, if_true, run_bind, run_orElse, Option.bind_eq_bind, Option.bind_some]
  refine Runs.step (spec_mono (mask_spec c (p := { p with stage := .Ended }) hk e.pid) ?_)
  rintro ⟨r1, o⟩ hr
  rcases hp : H.K.part 0 with _ | part <;> rw [hp] at hr
  · cases (show r1 = .Err .Refused from hr)
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
    exact gave_err en _
  simp only [Option.elim_some, run_bind, run_need, Option.bind_eq_bind, Option.bind_some]
  dsimp only at hr
  split at hr
  swap
  · cases (show r1 = .Err .Own from hr)
    rw [if_neg ‹_›]
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
    exact gave_err en _
  obtain ⟨rfl, ho⟩ := hr
  rw [if_pos ‹_›]
  obtain ⟨_, -, l1, l2⟩ := spec_imp_exists (sizes_spec c.c.words c.row hz).2.2.2.2.2.2.1
  have lo : o.val.length = ((kappaWidths Γ).sum + 7) / 8 := by rw [← bytes_length, ho, putSigned_length]
  rw [Form.rootsLength] at l1
  obtain ⟨ℓ, eℓ, -⟩ := spec_imp_exists (sizes_spec c.c.words c.row hz).2.2.2.2.2.1
  simp only [uncurry_apply_pair, branch_ok, eℓ, bind_tc_ok, run_bind, Option.bind_eq_bind, Option.bind_assoc]
  refine Runs.bind (series_runs c (p := { p with stage := .Ended }) hk hz ⟨e.pid, coins, held, .new _, .new _⟩ rfl rfl f o (by omega) m) ?_
  rintro ⟨r, o'⟩ _ - ⟨ys, rfl, f0, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩
  dsimp only at f1 f2 f3 f4 f6 f7 f8 f9
  simp only [uncurry_apply_pair, vec_clone, bind_tc_ok]
  rw [ho] at f8
  refine gave_ok (S := Stands key H O live) (q := { p with stage := .Rooted r o' }) (s := .rooted ⟨_, cs.2, cs.1, μ, _, _⟩ _)
    ⟨hk, hz, fun _ _ => ⟨congrArg (bytes ·.val) f1, f2 ▸ g6.2.1, f2 ▸ g6.1, g6.2.2, f3 ▸ kp, by simp [f6], f4.length_eq.trans (List.length_map _).symm, fun _ => ⟨by simp [f0], (List.length_map _).trans f5⟩,
      f7 μ, fun b u hu => ?_⟩, f8, fun _ => by rw [← f8, bytes_length, f9, lo, f0, Form.rootsLength]⟩ _ f8
  obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.1 hu
  obtain ⟨z, e3, e4⟩ := f4.get hb (f4.length_eq ▸ hb)
  dsimp only
  rw [getElem!_pos _ _ (by rwa [List.length_map, ← f4.length_eq]), List.getElem_map, show r.blocks.val[b] = _ from e3]
  exact e4

end Refine.PingoHelped.Ahead
