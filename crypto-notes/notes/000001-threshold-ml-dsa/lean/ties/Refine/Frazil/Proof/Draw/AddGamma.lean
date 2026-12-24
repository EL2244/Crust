import Refine.Frazil.Proof.Draw.AddKit
/-! # Gamma added to its sums -/
noncomputable section
namespace Refine.Frazil.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room IsP pointP)
open Refine.Mldsa (read)
open Add
variable [X : Ext] {aes : Cipher} {σ : Source} {p : Profile}

omit X in
theorem gamma_loop {large m : draw.Modulus} {M : ℕ} (hl : IsModulus large P) (hm : m.m.val = M) (hM : M < 2 ^ 28) (x : Slice U64) (w : draw.Weights)
    (g s : alloc.vec.Vec U128) (xl : x.val.length = 256) (gl : g.val.length = 128) (sl : s.val.length = 128) (wp : w.p.val < P) (wm : w.m.val < M)
    (hb : ∀ i < 128, nth g.val i < 2 ^ 120 ∧ nth s.val i < 2 ^ 120) :
    draw.Task.add_gamma_loop ⟨0#usize, profile.GAMMA⟩ true m large.m large.room large.shift large.«over» x w g s ⦃ g' s' =>
      g'.val.length = 128 ∧ s'.val.length = 128 ∧ ∀ i < 128, ∃ piece ≤ M,
        piece = scaled M (((nth x.val i % P : ℕ) : ZMod P), ((nth x.val (128 + i) % P : ℕ) : ZMod P)) ∧
        nth g'.val i = nth g.val i + nth x.val i % P * w.p.val ∧ nth s'.val i = nth s.val i + piece * w.m.val ⦄ := by
  have c128 : profile.GAMMA.val = 128 := by simp [profile.GAMMA]
  have big : P < 2 ^ 49 := hl.range.2
  unfold draw.Task.add_gamma_loop
  refine index_loop _ (fun k (y : alloc.vec.Vec U128 × alloc.vec.Vec U128) => y.1.val.length = 128 ∧ y.2.val.length = 128 ∧ ∀ i < 128,
    if i < k then ∃ piece ≤ M, piece = scaled M (((nth x.val i % P : ℕ) : ZMod P), ((nth x.val (128 + i) % P : ℕ) : ZMod P)) ∧
      nth y.1.val i = nth g.val i + nth x.val i % P * w.p.val ∧ nth y.2.val i = nth s.val i + piece * w.m.val
    else nth y.1.val i = nth g.val i ∧ nth y.2.val i = nth s.val i) _ _ _ _ (by simp) ⟨gl, sl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨u, v⟩ hi e ⟨ul, vl, h⟩
    dsimp only at ul vl h
    rw [c128] at hi
    have := usize_big
    simp only [draw.Task.add_gamma_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.index_slice_index,
      alloc.vec.Vec.index_mut_slice_index, lift]
    step as ⟨a, ha⟩
    step as ⟨j, hj⟩
    step as ⟨b, hb'⟩
    have ea : a.val = nth x.val i.val := by rw [ha, nth_get]
    have eb : b.val = nth x.val (128 + i.val) := by rw [hb', ← nth_get, hj, c128]
    refine spec_bind (scale_spec hl m.m a b (by omega)) fun ⟨value, piece⟩ ⟨v1, v2, v3⟩ => ?_
    step as ⟨o, ho⟩
    step as ⟨_, back, _, hback⟩
    step as ⟨o', ho'⟩
    step as ⟨_, back', _, hback'⟩
    subst hback hback'
    obtain ⟨k1, k2⟩ := (if_neg (lt_irrefl _)).mp (h i.val hi)
    have eo : o.val = nth g.val i.val := by rw [ho, ← nth_get, k1]
    have eo' : o'.val = nth s.val i.val := by rw [ho', ← nth_get, k2]
    have lv : value.val < 2 ^ 49 := by have := Nat.mod_lt a.val (show 0 < P by norm_num [P]); omega
    have p1 := Nat.mul_le_mul lv.le (wp.trans big).le
    have p2 := Nat.mul_le_mul (v3.trans (hm ▸ hM.le)) (wm.trans hM).le
    obtain ⟨b1, b2⟩ := hb i.val hi
    refine ⟨_, rfl, by simpa using ul, by simpa using vl, fun k hk => ?_⟩
    simp only [alloc.vec.Vec.set_val_eq]
    rw [nth_set (by omega), nth_set (by omega)]
    by_cases c : k = i.val
    · subst c
      rw [if_pos (Nat.lt_succ_self _), if_pos rfl, if_pos rfl]
      refine ⟨piece.val, hm ▸ v3, by rw [v2, hm, ea, eb], by rw [add_mul128 _ _ _ (by omega), eo, v1, ea], ?_⟩
      have := wmul64 piece w.m (by omega)
      rw [wadd128 _ _ (by rw [widen]; omega), widen, this, eo']
    · rw [if_neg c, if_neg c]
      have := h k hk
      split
      · rwa [if_pos (by omega)] at this
      · rwa [if_neg (by omega)] at this
  · rintro it it' ⟨u, v⟩ e ⟨ul, vl, h⟩
    simp only [draw.Task.add_gamma_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, ul, vl, fun i hi => (if_pos (c128 ▸ hi)).mp (h i hi)⟩

theorem add_gamma_spec (R : Real X aes) (ha : σ.aes = aes) (G : Good σ p) (two : ¬ Three p) (t : draw.Task) (ht : Ready σ p t) (a : Usize)
    (h : a.val < σ.keys.sets.val.length) {τ y slot count : ℕ} (hy : y < 2 ^ 20) (words : Slice U64) (w : draw.Weights) (s : draw.Sums)
    (hw : IsWeights σ p slot a.val count w) (hn : Named p τ y s) (hs : SumGamma σ p y a.val s.gamma.val s.scaled.val)
    (hx : Holds σ a.val words.val (attemptAt y + 448) 128) : draw.Task.add_gamma t a words w s ⦃ x s' => x.val.length = 256 ∧
      s' = { s with gamma := s'.gamma, scaled := s'.scaled } ∧ SumGamma σ p y (a.val + 1) s'.gamma.val s'.scaled.val ⦄ := by
  obtain ⟨-, -, -, -, -, -, -, -, few, -, -, -, -, -, m1, m2, -⟩ := G.sizes
  have e128 : ifTwo p 128 = 128 := if_neg two
  have xl : words.val.length = 256 := hx.1
  have c448 : sources.GAMMA.val = 448 := by simp [sources.GAMMA]
  have first := hn.first
  have max := Proof.usize_max G.words
  have at' : attemptAt y < 2 ^ 40 := by rw [attemptAt]; omega
  obtain ⟨⟨gl, hg⟩, sl, hs⟩ := hs
  rw [e128] at gl hg sl hs
  have wm := hw.m
  rw [two_m two] at wm
  unfold draw.Task.add_gamma
  step as ⟨b, hb⟩
  have eb : b.val = attemptAt y + 448 := by omega
  refine spec_bind (mend_spec R σ ha G.fit _ ht.pieces a b h words _ P ht.large.range ht.large.bound ⟨by omega, by omega⟩
    fun j hj => eb ▸ hx.2 j (by omega)) fun x ⟨x1, x2⟩ => ?_
  rw [xl] at x1 x2
  rw [ht.fixed.2.2.1]
  refine spec_bind (gamma_loop ht.large (ht.m.value.trans (two_m two)) m2 x w _ _ x1 gl sl hw.large.1 wm.1 fun i hi => ?_)
    fun ⟨g', s'⟩ ⟨l1, l2, k⟩ => (spec_ok _).2 ⟨x1, rfl, ⟨l1.trans e128.symm, fun i hi => ?_⟩, l2.trans e128.symm, fun i hi => ?_⟩
  · have := (hg i hi).2
    have := (hs i hi).2
    omega
  all_goals
    rw [e128] at hi
    obtain ⟨piece, le, e, k1, k2⟩ := k i hi
    rw [formTo_free]
  · obtain ⟨q1, q2⟩ := hg i hi
    have := Nat.mul_le_mul (Nat.mod_lt (nth x.val i) (show 0 < P by norm_num [P])).le hw.large.1.le
    have big : P * P ≤ 2 ^ 98 := by norm_num [P, q]
    refine ⟨?_, show nth g'.val i ≤ _ by omega⟩
    show ((nth g'.val i : ℕ) : ZMod P) = _
    rw [k1, Nat.cast_add, q1, Nat.cast_mul, x2 i (by omega), eb]
    exact congrArg _ (congrArg _ hw.large.2)
  · obtain ⟨q1, q2⟩ := hs i hi
    have := Nat.mul_le_mul (le.trans m2.le) (wm.1.trans m2).le
    refine ⟨?_, show nth s'.val i ≤ _ by omega⟩
    show ((nth s'.val i : ℕ) : ZMod (M₀ p)) = _
    rw [k2, Nat.cast_add, q1, Nat.cast_mul, wm.2, e, x2 i (by omega), x2 (128 + i) (by omega), eb,
      show 4 * (attemptAt y + 448) + 2 * (128 + i) = 4 * (attemptAt y + 512) + 2 * i by omega]
    rfl

end Refine.Frazil.Draw
