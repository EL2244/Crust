import Refine.SeedEngine.Proof.Tree.Coins
/-! # The claims that follow from a list -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine _root_.SeedEngine Finset
open Rust hiding parts

namespace Follow
theorem parts_succ' (k : ℕ) : parts (k + 1) = parts k + k + 1 := by
  unfold parts
  have : (k + 1) * (k + 1 + 1) = k * (k + 1) + (k + 1) * 2 := by ring
  rw [this, Nat.add_mul_div_right _ _ (by norm_num)]; omega
theorem two_parts (k : ℕ) : 2 * parts k = k * (k + 1) := by
  unfold parts
  exact Nat.mul_div_cancel' (Nat.even_mul_succ_self k).two_dvd
theorem parts_le {k d : ℕ} (h : k ≤ d) : parts k ≤ parts d := by
  have := two_parts k; have := two_parts d; have := Nat.mul_le_mul h (Nat.succ_le_succ h); simp only [Nat.succ_eq_add_one] at this; omega
/-- A step in the order that puts the new coin first. -/
theorem step_first (t : Stage K) (part : K × K) (z : K) : t.stepAt first part z =
    if t.u.length ≤ t.s.length then ⟨z :: t.s, [], part.1 + z * (part.1 + part.2)⟩
    else ⟨t.u, t.s ++ [z], t.c + (t.u.getD t.s.length 0 + z) * part.1 + (t.u.getD t.s.length 0 + z ^ 2) * part.2⟩ := by
  have := (SeedEngine.Proof.orderFirst K first (fun _ => rfl) (fun _ => 0) 0).2.2.2.2 t part z
  rw [this]; unfold Stage.Ends; congr
theorem pair_slice (l : List k.K) (i : ℕ) (h : 2 * i + 2 ≤ l.length) :
    pair (elsK l) i = (elK (l.slice (2 * i) (2 * i + 2))[0]!, elK (l.slice (2 * i) (2 * i + 2))[1]!) := by
  rw [pair, elsK_get (by omega), elsK_get (by omega)]
  congr 2 <;> simp_lists
theorem pair_get (l : List k.K) (i : ℕ) (h : 2 * i + 2 ≤ l.length) : pair (elsK l) i = (elK l[2 * i]!, elK l[2 * i + 1]!) := by
  rw [pair, elsK_get (by omega), elsK_get (by omega)]

section
variable {listed points : Slice k.K} {g : Common.Bytes} {p : ℕ} {root : K}
/-- The state of the model after i parts. -/
abbrev stageOf (root : K) (listed points : Slice k.K) (g : Common.Bytes) (p i : ℕ) : Stage K :=
  Stage.afterAt first root (pair (elsK points.val)) (linkCoin g p (pair (elsK listed.val))) i

theorem follow_inner (n : Usize) (coins : link.tree.Coins) (c : k.K) (u s : alloc.vec.Vec k.K) (at' : Usize)
    (hl : 2 * parts (n.val + 1) ≤ listed.val.length) (hp : 2 * parts (n.val + 1) ≤ points.val.length)
    (hc : Chained coins g p (pair (elsK listed.val)) (parts n.val)) (ha : at'.val = 2 * parts n.val)
    (e : stageOf root listed points g p (parts n.val) = ⟨elsK u.val, [], elK c⟩) (hu : u.val.length = n.val) (hs : s.val = [k.K.ZERO]) :
    link.tree.follow_loop0_loop0 ⟨0#usize, n⟩ listed points coins c u at' s ⦃ coins' c' at'' s' =>
      Chained coins' g p (pair (elsK listed.val)) (parts n.val + n.val) ∧ at''.val = 2 * (parts n.val + n.val) ∧
      s'.val.length = n.val + 1 ∧ stageOf root listed points g p (parts n.val + n.val) = ⟨elsK u.val, elsK s'.val.tail, elK c'⟩ ⦄ := by
  unfold link.tree.follow_loop0_loop0
  have ps := parts_succ' n.val
  have big : listed.val.length ≤ Usize.max := listed.property
  refine index_loop _ (fun i (x : link.tree.Coins × k.K × Usize × alloc.vec.Vec k.K) =>
    Chained x.1 g p (pair (elsK listed.val)) (parts n.val + i) ∧ x.2.2.1.val = 2 * (parts n.val + i) ∧ x.2.2.2.val.length = i + 1 ∧
      stageOf root listed points g p (parts n.val + i) = ⟨elsK u.val, elsK x.2.2.2.val.tail, elK x.2.1⟩) _ _ _ _ (by simp)
    ⟨hc, ha, by simp [hs], by simpa [hs, elsK] using e⟩ ?_ ?_
  · rintro i it it' ⟨co, c, a, s⟩ hi en ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [link.tree.follow_loop0_loop0.body, en, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨s1, es1, ls1⟩
    step with next_spec h1 (by omega) s1 (by scalar_tac) (by rw [pair_slice _ _ (by omega), es1, e1, h2]) as ⟨z, co', hz, hco⟩
    step as ⟨i2, e2⟩
    step as ⟨s2, es2, ls2⟩
    step as ⟨k1, ek1⟩
    step with advance_spec c s2 k1 z (by scalar_tac) as ⟨c1, ec1⟩
    step as ⟨s3, es3⟩
    step as ⟨a1, ea1⟩
    refine ⟨_, rfl, hco, by dsimp only; omega, by simp [es3, h3], ?_⟩
    have ls : (elsK s.val.tail).length = i.val := by simp [h3]
    have : stageOf root listed points g p (parts n.val + (i.val + 1)) = (stageOf root listed points g p (parts n.val + i.val)).stepAt first
      (pair (elsK points.val) (parts n.val + i.val)) (linkCoin g p (pair (elsK listed.val)) (parts n.val + i.val)) := rfl
    rw [this, h4, step_first, if_neg (by simp only [ls, elsK_length]; omega), ← hz, pair_slice _ _ (by omega)]
    dsimp only
    rw [ls, elsK_get (by omega), ec1, es3, es2, e2, h2, ek1, getElem!_pos u.val i.val (by omega), List.tail_append_of_ne_nil (by
      intro h; simp [h] at h3)]
    simp [elsK]
  · rintro it it' ⟨co, c, a, s⟩ en h
    simp only [link.tree.follow_loop0_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
end
end Follow
open Follow

theorem follows_holds : Follows := by
  intro root depth listed points c g p d hl hp hc part t
  have hl : 2 * parts depth.val ≤ listed.val.length := by rw [two_parts]; exact hl
  have hp : 2 * parts depth.val ≤ points.val.length := by rw [two_parts]; exact hp
  have big : listed.val.length ≤ Usize.max := listed.property
  unfold link.tree.follow link.tree.follow_loop0
  refine spec_bind (index_loop _ (fun n (x : link.tree.Coins × alloc.vec.Vec k.K × alloc.vec.Vec k.K × alloc.vec.Vec k.K × k.K ×
      alloc.vec.Vec k.K × Usize) => Chained x.1 g p (pair (elsK listed.val)) (parts n) ∧
      elsK x.2.1.val = (List.range n).map (fun k => (part (ending k)).1) ∧
      elsK x.2.2.1.val = (List.range n).map (fun k => (part (ending k)).2) ∧
      elsK x.2.2.2.1.val = (List.range n).map (fun k => (t (ending k)).c) ∧
      t (parts n) = ⟨elsK x.2.2.2.2.2.1.val, [], elK x.2.2.2.2.1⟩ ∧ x.2.2.2.2.2.1.val.length = n ∧ x.2.2.2.2.2.2.val = 2 * parts n)
    (fun (x : link.tree.Coins × alloc.vec.Vec k.K × alloc.vec.Vec k.K × alloc.vec.Vec k.K × k.K × alloc.vec.Vec k.K) =>
      Chained x.1 g p (pair (elsK listed.val)) (parts d) ∧
      elsK x.2.1.val = (List.range d).map (fun k => (part (ending k)).1) ∧
      elsK x.2.2.1.val = (List.range d).map (fun k => (part (ending k)).2) ∧
      elsK x.2.2.2.1.val = (List.range d).map (fun k => (t (ending k)).c) ∧
      t (parts d) = ⟨elsK x.2.2.2.2.2.val, [], elK x.2.2.2.2.1⟩) _ _ _ (by simp) ⟨hc, rfl, rfl, rfl, rfl, rfl, rfl⟩ ?_ ?_) ?_
  · rintro n it it' ⟨co, left, right, claims, c, u, a⟩ hn en ⟨h1, h2, h3, h4, h5, h6, h7⟩
    dsimp only at h1 h2 h3 h4 h5 h6 h7
    have ps := parts_succ' n.val
    have pl : parts (n.val + 1) ≤ parts depth.val := parts_le hn
    have l2 : left.val.length = n.val := by simpa using congrArg List.length h2
    have l3 : right.val.length = n.val := by simpa using congrArg List.length h3
    have l4 : claims.val.length = n.val := by simpa using congrArg List.length h4
    have big' := @usize_big
    simp only [link.tree.follow_loop0.body, en, bind_tc_ok]
    step as ⟨i, ei⟩
    step with alloc.vec.Vec.push_spec (alloc.vec.Vec.with_capacity k.K i) k.K.ZERO (by simp; omega) as ⟨s1, es1⟩
    step with follow_inner (root := elK root) n co c u s1 a (by omega) (by omega) h1 h7 h5 h6 (by simpa using es1)
      as ⟨co1, c1, a1, s2, g1, g2, g3, g4⟩
    step as ⟨i1, e1⟩
    step as ⟨s3, es3, ls3⟩
    step with next_spec g1 (by omega) s3 (by scalar_tac) (by rw [pair_slice _ _ (by omega), es3, e1, g2]) as ⟨z, co2, hz, hco⟩
    step as ⟨y0, back, ey0, eb⟩
    step as ⟨k3, ek3⟩
    step as ⟨left1, el⟩
    step as ⟨i2, e2⟩
    step as ⟨k4, ek4⟩
    step as ⟨right1, er⟩
    step as ⟨claims1, ec⟩
    step as ⟨k5, ek5⟩
    step as ⟨k6, ek6⟩
    step as ⟨i3, e3⟩
    step as ⟨k7, ek7⟩
    step as ⟨k8, ek8⟩
    have es4 : (back z).val = z :: s2.val.tail := by
      rw [eb]
      cases hs : s2.val with
      | nil => simp [hs] at g3
      | cons y r => simp [hs]
    step with alloc.vec.Vec.index_usize_spec (back z) 0#usize (by simp [es4]) as ⟨k9, ek9⟩
    step as ⟨k10, ek10⟩
    step as ⟨c2, ec2⟩
    step as ⟨a2, ea2⟩
    have pe : part (ending n.val) = (elK k3, elK k4) := by
      rw [show part (ending n.val) = pair (elsK points.val) (parts n.val + n.val) from rfl, pair_get _ _ (by omega), ek3, ek4,
        getElem!_pos points.val _ (by omega), getElem!_pos points.val _ (by omega)]
      simp only [e2, g2]
    have te : t (ending n.val) = ⟨elsK u.val, elsK s2.val.tail, elK c1⟩ := g4
    have e9 : k9 = z := by simpa [es4] using ek9
    have e5 : k5 = k3 := by rw [ek5, ek3]
    have e6 : k6 = k3 := by rw [ek6, ek3]
    have e7 : k7 = k4 := by rw [ek7, ek4]; simp only [e2, e3]
    refine ⟨_, rfl, ps ▸ hco, ?_, ?_, ?_, ?_, by simp [es4, g3], by dsimp only; omega⟩
    · simp only [el, List.range_succ, List.map_append, ← h2, List.map_cons, List.map_nil, pe]; simp [elsK]
    · simp only [er, List.range_succ, List.map_append, ← h3, List.map_cons, List.map_nil, pe]; simp [elsK]
    · simp only [ec, List.range_succ, List.map_append, ← h4, List.map_cons, List.map_nil, te]; simp [elsK]
    · have : t (parts n.val + n.val + 1) = (t (ending n.val)).stepAt first (part (ending n.val))
        (linkCoin g p (pair (elsK listed.val)) (parts n.val + n.val)) := rfl
      rw [ps, this, te, pe, step_first, if_pos (by simp [g3, h6]), ← hz, es4, ec2, ek10, ek8, e9, e5, e6, e7, mul_comm (elK z)]
      rfl
  · rintro it it' ⟨co, left, right, claims, c, u, a⟩ en ⟨h1, h2, h3, h4, h5, -⟩
    simp only [link.tree.follow_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1, h2, h3, h4, h5⟩
  · rintro ⟨co, left, right, claims, c, u⟩ ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5
    refine (spec_ok _).2 ⟨h2, h3, h4, ?_, ?_, h1⟩ <;> rw [h5]

end Refine.SeedEngine.Proof
