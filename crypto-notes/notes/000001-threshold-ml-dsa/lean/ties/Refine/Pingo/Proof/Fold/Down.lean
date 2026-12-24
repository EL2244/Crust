import Refine.Pingo.Proof.Fold.Base
/-! # The prover's folding -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open field ControlFlow Folding
open Common.Threshold.Witness

/-- What the prover sends from level l on, as a list. -/
def foldL : (n l : ℕ) → (X Y : ℕ → F) → (ℕ → F × F) → Dig → List F
  | 0, _, X, _, _, _ => [X 0]
  | n + 1, l, X, Y, μ, h =>
    let v := sent (2 ^ n) X Y (μ l)
    let r := lvl l h v
    v.1 :: v.2 :: foldL n (l + 1) (halve (2 ^ n) r.2 X) (halve (2 ^ n) r.2 Y) μ r.1

theorem fixed_fold : ∀ (n l : ℕ) (X Y : ℕ → F) (μ : ℕ → F × F) (h : Dig), ∃ s a,
    Common.fixed (folds 0) ((fold n X Y fun i => μ (l + i)).serve (chain (S := shape 0)) (l, h)) = PMF.pure (s, a) ∧
    (List.ofFn s.v).flatMap (fun p => [p.1, p.2]) ++ [s.x] = foldL n l X Y μ h
  | 0, l, X, Y, μ, h => ⟨_, _, rfl, rfl⟩
  | n + 1, l, X, Y, μ, h => by
    set v := sent (2 ^ n) X Y (μ l)
    obtain ⟨s, a, e, hs⟩ := fixed_fold n (l + 1) (halve (2 ^ n) (lvl l h v).2 X) (halve (2 ^ n) (lvl l h v).2 Y) μ (lvl l h v).1
    have t : Fin.tail (fun i : Fin (n + 1) => μ (l + i)) = fun i : Fin n => μ (l + 1 + i) :=
      funext fun i => by simp only [Fin.tail, Fin.val_succ]; congr 1; omega
    refine ⟨s.cons v (lvl l h v).2, a, ?_, by simp [Shown.cons, foldL, List.ofFn_succ, ← hs, v]⟩
    have key : ∀ {α β : Type} (P : Common.Prog (F × F) (fun _ => F) α) (g : α → β) (b : ℕ × Dig),
        Common.fixed (folds 0) ((P.bind fun t => .ret (g t)).serve (chain (S := shape 0)) b) =
          (Common.fixed (folds 0) (P.serve (chain (S := shape 0)) b)).map fun r => (g r.1, r.2) := by
      intro α β P g
      induction P with
      | ret a => intro b; simp [Common.Prog.bind, Common.Prog.serve, PMF.pure_map]
      | draw p k ih => intro b; simp [Common.Prog.bind, Common.Prog.serve, ih, PMF.map_bind]
      | ask x k ih => intro b; simp [Common.Prog.bind, Common.Prog.serve, ih, PMF.map_bind]
    have := key (fold n (halve (2 ^ n) (lvl l h v).2 X) (halve (2 ^ n) (lvl l h v).2 Y) fun i => μ (l + 1 + i))
      (Shown.cons v (lvl l h v).2) (l + 1, (lvl l h v).1)
    rw [e, PMF.pure_map] at this
    rw [← this, ← t]
    rfl

/-- The upper halves turn into differences, and the two sums build up. -/
theorem sums_spec {v w : alloc.vec.Vec Fe} {X Y} (m : Usize) (hv : Upto v.val (2 * m.val) X) (hw : Upto w.val (2 * m.val) Y) :
    relation.fold_down_loop0_loop0 ⟨0#usize, m⟩ v w m Fe.ZERO Fe.ZERO ⦃ v' w' a b =>
      v'.val.length = v.val.length ∧ w'.val.length = w.val.length ∧
      Upto v'.val (2 * m.val) (fun j => if m.val ≤ j then X j - X (j - m.val) else X j) ∧
      Upto w'.val (2 * m.val) (fun j => if m.val ≤ j then Y j - Y (j - m.val) else Y j) ∧ Is a (dot m.val X Y) ∧
      Is b (dot m.val (fun i => 2 * X (m.val + i) - X i) fun i => 2 * Y (m.val + i) - Y i) ⦄ := by
  unfold relation.fold_down_loop0_loop0
  have hb : 2 * m.val ≤ Usize.max := hv.1.trans v.property
  refine index_loop _ (fun k (s : _ × _ × _ × _) => s.1.val.length = v.val.length ∧ s.2.1.val.length = w.val.length ∧
    Upto s.1.val (2 * m.val) (fun j => if m.val ≤ j ∧ j < m.val + k then X j - X (j - m.val) else X j) ∧
    Upto s.2.1.val (2 * m.val) (fun j => if m.val ≤ j ∧ j < m.val + k then Y j - Y (j - m.val) else Y j) ∧ Is s.2.2.1 (dot k X Y) ∧
    Is s.2.2.2 (dot k (fun i => 2 * X (m.val + i) - X i) fun i => 2 * Y (m.val + i) - Y i)) _ _ _ _ (by simp)
    ⟨rfl, rfl, hv.congr le_rfl fun j _ => by rw [if_neg (by simp)], hw.congr le_rfl fun j _ => by rw [if_neg (by simp)],
      zero_is, zero_is⟩ ?_ ?_
  · rintro i it it' ⟨x, y, a, b⟩ hi e ⟨l1, l2, hx, hy, ha, hb'⟩
    dsimp only at l1 l2 hx hy ha hb'
    simp only [relation.fold_down_loop0_loop0.body, e, bind_tc_ok]
    have up : ∀ {Z : ℕ → F} {j : Usize}, j.val = m.val + i.val →
        (if m.val ≤ j.val ∧ j.val < m.val + i.val then Z j.val - Z (j.val - m.val) else Z j.val) = Z (m.val + i.val) :=
      fun h => by rw [if_neg (by omega), h]
    have lo : ∀ {Z : ℕ → F}, (if m.val ≤ i.val ∧ i.val < m.val + i.val then Z i.val - Z (i.val - m.val) else Z i.val) = Z i.val :=
      if_neg (by omega)
    step as ⟨j1, e1⟩
    step with hx.read j1 (by omega) as ⟨f, hf⟩
    step with hx.read i (by omega) as ⟨f1, hf1⟩
    step with sub_is (hf.congr (up e1)) (hf1.congr lo) as ⟨dx, hdx⟩
    step as ⟨j2, e2⟩
    step with hy.read j2 (by omega) as ⟨f2, hf2⟩
    step with hy.read i (by omega) as ⟨f3, hf3⟩
    step with sub_is (hf2.congr (up e2)) (hf3.congr lo) as ⟨dy, hdy⟩
    step with hx.read i (by omega) as ⟨f4, hf4⟩
    step with hy.read i (by omega) as ⟨f5, hf5⟩
    step with mul_is (hf4.congr lo) (hf5.congr lo) as ⟨f6, hf6⟩
    step with add_is ha hf6 as ⟨a1, ha1⟩
    step as ⟨j3, e3⟩
    step with hx.read j3 (by omega) as ⟨f7, hf7⟩
    step with add_is (hf7.congr (up e3)) hdx as ⟨f8, hf8⟩
    step as ⟨j4, e4⟩
    step with hy.read j4 (by omega) as ⟨f9, hf9⟩
    step with add_is (hf9.congr (up e4)) hdy as ⟨f10, hf10⟩
    step with mul_is hf8 hf10 as ⟨f11, hf11⟩
    step with add_is hb' hf11 as ⟨b1, hb1⟩
    step as ⟨j5, e5⟩
    step with hx.write j5 (by omega) as ⟨_, bx, hbx⟩
    step as ⟨j6, e6⟩
    step with hy.write j6 (by omega) as ⟨_, by', hby⟩
    have next : ∀ {Z : ℕ → F} {j : ℕ}, j = m.val + i.val → ∀ t, Function.update (fun t => if m.val ≤ t ∧ t < m.val + i.val then
        Z t - Z (t - m.val) else Z t) j (Z (m.val + i.val) - Z i.val) t =
        if m.val ≤ t ∧ t < m.val + (i.val + 1) then Z t - Z (t - m.val) else Z t := by
      rintro Z _ rfl t
      by_cases c : t = m.val + i.val
      · subst c; simp
      · rw [Function.update_of_ne c]; exact if_congr (by omega) rfl rfl
    refine ⟨_, rfl, (hbx _ _ hdx).1.trans l1, (hby _ _ hdy).1.trans l2, (hbx _ _ hdx).2.congr le_rfl fun t _ => next e5 t,
      (hby _ _ hdy).2.congr le_rfl fun t _ => next e6 t, ha1.congr ?_, hb1.congr ?_⟩
    · simp [dot, Finset.sum_range_succ]
    · simp only [dot, Finset.sum_range_succ]; ring
  · rintro it it' ⟨x, y, a, b⟩ e ⟨l1, l2, hx, hy, ha, hb'⟩
    simp only [relation.fold_down_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l1, l2, hx.congr le_rfl fun j hj => if_congr (by omega) rfl rfl,
      hy.congr le_rfl fun j hj => if_congr (by omega) rfl rfl, ha, hb'⟩

/-- The lower halves fold at the coin. -/
theorem halves_spec {v w : alloc.vec.Vec Fe} {X Y c s} (m : Usize) (hc : Is c s)
    (hv : Upto v.val (2 * m.val) fun j => if m.val ≤ j then X j - X (j - m.val) else X j)
    (hw : Upto w.val (2 * m.val) fun j => if m.val ≤ j then Y j - Y (j - m.val) else Y j) :
    relation.fold_down_loop0_loop1 ⟨0#usize, m⟩ v w m c ⦃ v' w' => v'.val.length = v.val.length ∧ w'.val.length = w.val.length ∧
      Upto v'.val m.val (halve m.val s X) ∧ Upto w'.val m.val (halve m.val s Y) ⦄ := by
  unfold relation.fold_down_loop0_loop1
  have hb : 2 * m.val ≤ Usize.max := hv.1.trans v.property
  let G (Z : ℕ → F) (k j : ℕ) := if j < k then halve m.val s Z j else if m.val ≤ j then Z j - Z (j - m.val) else Z j
  refine index_loop _ (fun k (t : _ × _) => t.1.val.length = v.val.length ∧ t.2.val.length = w.val.length ∧
    Upto t.1.val (2 * m.val) (G X k) ∧ Upto t.2.val (2 * m.val) (G Y k)) _ _ _ _ (by simp)
    ⟨rfl, rfl, hv.congr le_rfl fun j _ => by simp [G], hw.congr le_rfl fun j _ => by simp [G]⟩ ?_ ?_
  · rintro i it it' ⟨x, y⟩ hi e ⟨l1, l2, hx, hy⟩
    dsimp only at l1 l2 hx hy
    simp only [relation.fold_down_loop0_loop1.body, e, bind_tc_ok]
    have up : ∀ {Z : ℕ → F} {j : Usize}, j.val = m.val + i.val → G Z i.val j.val = Z (m.val + i.val) - Z i.val :=
      fun h => by simp only [G]; rw [if_neg (by omega), if_pos (by omega), h, Nat.add_sub_cancel_left]
    have lo : ∀ {Z : ℕ → F}, G Z i.val i.val = Z i.val := by intro Z; simp only [G]; rw [if_neg (by omega), if_neg (by omega)]
    step with hx.read i (by omega) as ⟨f, hf⟩
    step as ⟨j1, e1⟩
    step with hx.read j1 (by omega) as ⟨f1, hf1⟩
    step with mul_is hc (hf1.congr (up e1)) as ⟨f2, hf2⟩
    step with add_is (hf.congr lo) hf2 as ⟨f3, hf3⟩
    step with hx.write i (by omega) as ⟨_, bx, hbx⟩
    step with hy.read i (by omega) as ⟨f4, hf4⟩
    step as ⟨j2, e2⟩
    step with hy.read j2 (by omega) as ⟨f5, hf5⟩
    step with mul_is hc (hf5.congr (up e2)) as ⟨f6, hf6⟩
    step with add_is (hf4.congr lo) hf6 as ⟨f7, hf7⟩
    step with hy.write i (by omega) as ⟨_, by', hby⟩
    have next : ∀ {Z : ℕ → F} t, Function.update (G Z i.val) i.val (Z i.val + s * (Z (m.val + i.val) - Z i.val)) t = G Z (i.val + 1) t := by
      intro Z t
      by_cases c : t = i.val
      · subst c; simp [G, halve]
      · rw [Function.update_of_ne c]; exact if_congr (by omega) rfl rfl
    exact ⟨_, rfl, (hbx _ _ hf3).1.trans l1, (hby _ _ hf7).1.trans l2, (hbx _ _ hf3).2.congr le_rfl fun t _ => next t,
      (hby _ _ hf7).2.congr le_rfl fun t _ => next t⟩
  · rintro it it' ⟨x, y⟩ e ⟨l1, l2, hx, hy⟩
    simp only [relation.fold_down_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l1, l2, hx.congr (by omega) fun j hj => if_pos hj, hy.congr (by omega) fun j hj => if_pos hj⟩

theorem half_width {i : Usize} (j w : Usize) (hi : i.val < 9) (hj : j.val = i.val + 1) (hw : w.val = 512) :
    w >>> j ⦃ m => m.val = 2 ^ (8 - i.val) ⦄ := by
  step as ⟨m, hm⟩
  · rcases System.Platform.numBits_eq with e | e <;> omega
  · rw [hm, hw, hj]
    generalize i.val = k at hi
    interval_cases k <;> rfl

theorem fold_down_spec (hx : Laws) {c t} (hc : IsClaim c t) (h : Digest) (fold : Slice Fe) {μ} (hμ : Holds fold.val μ)
    (hl : μ.length = 19) : relation.fold_down c h fold ⦃ r =>
      Holds r.val (foldL 9 0 t.X t.Y (fun l => (μ[2 * l]!, μ[2 * l + 1]!)) (dig h)) ⦄ := by
  obtain ⟨x, y, cx, cy, lx, ly, ex, ey, -⟩ := hc
  unfold relation.fold_down
  have nine : relation.LEVELS.val = 9 := by simp [relation.LEVELS]
  have um := hμ.upto
  rw [hl] at um
  step with WIDTH_spec as ⟨w, hw⟩
  step with alloc.vec.Vec.resize_spec Fe.Insts.CoreCloneClone c.x w Fe.ZERO rfl as ⟨v, hv⟩
  step with WIDTH_spec as ⟨w1, hw1⟩
  step with alloc.vec.Vec.resize_spec Fe.Insts.CoreCloneClone c.y w1 Fe.ZERO rfl as ⟨v1, hv1⟩
  rw [hw] at hv; rw [hw1] at hv1
  have ux := (upto_resize cx 512 (by omega)).2
  have uy := (upto_resize cy 512 (by omega)).2
  rw [← hv] at ux; rw [← hv1] at uy
  set M : ℕ → F × F := fun l => (μ[2 * l]!, μ[2 * l + 1]!)
  refine spec_bind (Pₘ := fun r => ∃ X' pre, Upto r.1.val 1 X' ∧ foldL 9 0 t.X t.Y M (dig h) = pre ++ [X' 0] ∧ pre.length = 18 ∧
    Upto r.2.val 18 (pre[·]!)) ?_ ?_
  · unfold relation.fold_down_loop0
    refine index_loop _ (fun k (s : _ × _ × Digest × _) => ∃ X' Y' pre, Upto s.1.val (2 ^ (9 - k)) X' ∧ Upto s.2.1.val (2 ^ (9 - k)) Y' ∧
      foldL 9 0 t.X t.Y M (dig h) = pre ++ foldL (9 - k) k X' Y' M (dig s.2.2.1) ∧ pre.length = 2 * k ∧
      Upto s.2.2.2.val (2 * k) (pre[·]!)) _ _ _ _ (by simp)
      ⟨t.X, t.Y, [], ux.congr le_rfl fun i _ => (ex i).symm, uy.congr le_rfl fun i _ => (ey i).symm, rfl, rfl, by simp, by simp⟩ ?_ ?_
    · rintro i it it' ⟨a, b, g, o⟩ hi e ⟨X', Y', pre, ha, hb, he, hp, ho⟩
      dsimp only at ha hb he ho
      rw [nine] at hi
      have e9 : 9 - i.val = 8 - i.val + 1 := by omega
      simp only [relation.fold_down_loop0.body, e, bind_tc_ok]
      step as ⟨j, hj⟩
      step with WIDTH_spec as ⟨w2, hw2⟩
      step with half_width j w2 hi hj hw2 as ⟨m, hm⟩
      rw [e9, pow_succ', ← hm] at ha hb
      step with sums_spec m ha hb as ⟨a2, b2, s0, s2, _, _, ha2, hb2, h0, h2⟩
      step as ⟨k2, e2⟩
      step with um.slice k2 (by omega) as ⟨f, hf⟩
      step with sub_is h0 hf as ⟨f1, hf1⟩
      step as ⟨f2, hf2⟩
      step as ⟨k3, e3⟩
      step as ⟨o1, ho1⟩
      step as ⟨k4, e4⟩
      step as ⟨k5, e5⟩
      step with um.slice k5 (by omega) as ⟨f3, hf3⟩
      step with sub_is h2 hf3 as ⟨f4, hf4⟩
      step as ⟨f5, hf5⟩
      step as ⟨k6, e6⟩
      step as ⟨k7, e7⟩
      step as ⟨o2, ho2⟩
      obtain ⟨u, hu⟩ : ∃ u, u = sent (2 ^ (8 - i.val)) X' Y' (M i.val) := ⟨_, rfl⟩
      have p1 : Is f2 u.1 := hf2 ▸ hf1.congr (by simp [hu, sent, M, hm, e2])
      have p2 : Is f5 u.2 := hf5 ▸ hf4.congr (by simp [hu, sent, M, hm, e5, e4])
      have uo : Upto o2.val (2 * (i.val + 1)) ((pre ++ [u.1, u.2])[·]!) := by
        have := (ho.snoc hp (by simp; omega) p1).snoc (by simp [hp]) (by simp; omega) p2
        simpa [ho2, ho1, e7, e6, e3, Nat.mul_succ] using this
      step as ⟨k8, e8⟩
      step with uo.array k8 (by omega) as ⟨f6, hf6⟩
      step as ⟨k9, e9'⟩
      step as ⟨k10, e10⟩
      step with uo.array k10 (by omega) as ⟨f7, hf7⟩
      have q1 : Is f6 u.1 := hf6.congr (by simp [e8, ← hp])
      have q2 : Is f7 u.2 := hf7.congr (by rw [e10, e9', ← hp]; simp)
      step with level_spec hx i (by omega) g q1 q2 as ⟨cn, g1, hcn, hg1⟩
      step with halves_spec m hcn ha2 hb2 as ⟨a4, b4, _, _, ha4, hb4⟩
      have e8' : 2 ^ (9 - (i.val + 1)) = m.val := by rw [hm]; congr 1; omega
      refine ⟨_, rfl, _, _, pre ++ [u.1, u.2], e8' ▸ ha4, e8' ▸ hb4, ?_, by simp [hp]; omega, uo⟩
      · rw [he, e9, show 9 - (i.val + 1) = 8 - i.val by omega, hg1]
        simp [foldL, hu]
    · rintro it it' ⟨a, b, g, o⟩ e ⟨X', Y', pre, ha, hb, he, hp, ho⟩
      simp only [relation.fold_down_loop0.body, e, bind_tc_ok]
      rw [nine] at ha he hp ho
      exact (spec_ok _).2 ⟨_, rfl, X', pre, ha, he, hp, ho⟩
  · rintro ⟨a, o⟩ ⟨X', pre, ha, he, hp, ho⟩
    dsimp only at ha ho ⊢
    step with ha.read 0#usize (by simp) as ⟨f, hf⟩
    step as ⟨f1, hf1⟩
    step as ⟨k, hk⟩
    step as ⟨r, hr⟩
    rw [he]
    have := ho.snoc hp (by simp) (hf1 ▸ hf)
    refine Upto.holds (X := fun n => (pre ++ [X' 0])[n]!) ?_ (by simp [hp]) fun n hn => getElem!_pos (pre ++ [X' 0]) n hn
    simpa [hr, hk, nine, hp] using this

end Refine.Pingo
