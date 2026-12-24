import Refine.MoulinHelped.Core.Proof.Gauss.ScanSizesRows
namespace Refine.Helped.Scan
open Rust hiding slice_eq array_eq
open moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core moulin_core.gauss

theorem flip_and (e b : ℕ) (l : ℕ → Bool) (m : Bool) : (flip e b l && m) = flip e b fun i => l i && m := by
  cases m
  · unfold flip; simp
  · simp
theorem flip_congr (e b : ℕ) {l l' : ℕ → Bool} (h : ∀ i < 8, l i = l' i) : flip e b l = flip e b l' := by
  unfold flip
  rw [h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide), h 6 (by decide), h 7 (by decide)]

theorem sizes_on {tab E} (f : Falls tab E) {t : scan.Table} (ht : TableOn tab E t) {below : Array U64 2176#usize} {x : ℕ → ℕ → ℕ} (h : Sorted below x)
    (hx : ∀ j d, x j d < 2 ^ 128) :
    scan.sizes t below ⦃ r => ∀ b < 8, ∀ j < 4, ∀ d < 64, rowBit r b j d = (sizeOn tab (x j d)).testBit b ⦄ := by
  unfold scan.sizes scan.sizes_loop
  refine spec_bind (ended_spec h hx) fun ended he => ?_
  have len : (alloc.vec.Vec.len t).val = E := by simpa using ht.1
  refine span_loop _ (fun e r => ∀ b < 8, ∀ j < 4, ∀ d < 64, rowBit r b j d = (min (sizeOn tab (x j d)) (8 * e)).testBit b) _ _ _ _
    (by simp) ?_ ?_ ?_
  · intro b hb j hj d hd
    rw [rowBit_repeat _ _ (by simpa using hb) hj]; simp
  · intro n it it' r _ hn e I
    simp only [scan.sizes_loop.body, e, bind_tc_ok]
    rw [len] at hn
    have t20 := ht.1
    have := f.groups
    obtain ⟨g32, top, dg⟩ := ht.2 n.val hn
    step as ⟨g, eg⟩
    rw [getElem!_pos t.val n.val (by omega), ← eg] at g32 top dg
    have dv : (alloc.vec.Vec.deref g).val = g.val := by simp [alloc.vec.Vec.deref]
    refine spec_bind (below_eight_spec h (fun i => 2 * tab (8 * n.val + i + 1)) (alloc.vec.Vec.deref g) (dv ▸ g32) (dv ▸ dg)) fun less hl => ?_
    rw [dv] at hl
    step with at_spec as ⟨l3, e3⟩
    step with at_spec as ⟨l7, e7⟩
    step as ⟨fourth, f4⟩
    step with at_spec as ⟨l1, e1⟩
    step with at_spec as ⟨l5, e5⟩
    step as ⟨a4, g4⟩
    step as ⟨second, f2⟩
    step with at_spec as ⟨l0, e0⟩
    step with at_spec as ⟨l2, e2⟩
    step as ⟨a7, g7⟩
    step with at_spec as ⟨l4, e4⟩
    step with at_spec as ⟨l6, e6⟩
    step as ⟨a10, g10⟩
    step as ⟨a11, g11⟩
    step as ⟨first, f1⟩
    step as ⟨g', eg'⟩
    obtain rfl : g = g' := eg.trans eg'.symm
    have gl : (alloc.vec.Vec.len g).val = g.val.length := by simp
    step with at_spec as ⟨en, een⟩
    step with at_spec as ⟨s0, es0⟩
    step as ⟨m0, em0⟩
    step as ⟨n0, en0⟩
    step with set_spec as ⟨r1, er1⟩
    step with at_spec as ⟨s1, es1⟩
    step as ⟨m1, em1⟩
    step as ⟨n1, en1⟩
    step with set_spec as ⟨r2, er2⟩
    step with at_spec as ⟨s2, es2⟩
    step as ⟨m2, em2⟩
    step as ⟨n2, en2⟩
    step with set_spec as ⟨r3, er3⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step with at_spec as ⟨l7', e7'⟩
    step as ⟨m3, em3⟩
    refine spec_bind (carried_spec r3 i2 m3) fun r4 er4 => (spec_ok _).2 ⟨_, rfl, fun b hb j hj d hd => ?_⟩
    have key : ∀ i < 8, (rowBit less i j d && bit en.val j d) = decide (8 * n.val + i + 1 ≤ sizeOn tab (x j d)) := by
      intro i hi
      have a := he g.val.length g32 j hj d hd
      unfold rowBit at a
      rw [hl i hi j hj d hd, een, gl, a, ← Bool.decide_and]
      have : tab (8 * n.val + i + 1) ≤ tab (8 * n.val + 1) := f.falls (by omega) (by omega)
      exact decide_eq_decide.2 ((below_entry (c := 2 * tab (8 * n.val + i + 1)) (by omega)).trans (f.le_size (by omega) _))
    rw [parity _ (sizeOn_le _ _) _ (hn.trans_le f.groups) b hb, ← I b hb j hj d hd, ← flip_congr _ _ key, ← flip_and, er4 b hb j hj d,
      rowBit_set er3, rowBit_set er2, rowBit_set er1, h2, h1]
    rw [er2, er1] at es2
    rw [er1] at es1
    subst e0 e1 e2 e3 e4 e5 e6 e7 e7' es0 es1 es2
    unfold flip rowBit
    interval_cases b <;> simp [*, Bool.and_assoc]
  · intro it it' r e I
    simp only [scan.sizes_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun b hb j hj d hd => ?_⟩
    rw [I b hb j hj d hd, len, min_eq_left (f.size_le _)]
theorem sizes_spec {t : scan.Table} (ht : TableIs t) {below : Array U64 2176#usize} {x : ℕ → ℕ → ℕ} (h : Sorted below x)
    (hx : ∀ j d, x j d < 2 ^ 128) :
    scan.sizes t below ⦃ r => ∀ b < 8, ∀ j < 4, ∀ d < 64, rowBit r b j d = (size (x j d)).testBit b ⦄ :=
  sizes_on wide_falls ht h hx
end Refine.Helped.Scan
