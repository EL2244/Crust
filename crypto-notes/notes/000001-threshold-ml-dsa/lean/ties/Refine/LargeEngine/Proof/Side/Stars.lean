import Refine.LargeEngine.Proof.Side.Stars.Runs
/-! # The stars -/
noncomputable section
namespace Refine.LargeEngine.Sides.Fold
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.program
open large_engine.check.rows (Read)
open Calls Proof
variable {Self L T S G U R : Type} {ty : UScalarTy} (C : check.ring.Check Self L T S G U R (UScalar ty)) {ρ : Ring}
  {I : Sight ρ L T S G U R} [K : CheckLaws C ρ I]
include K
variable {P : Plan} {d : Slice base.Data} {pts : List Vector} {me test : ℕ} {x : check.side.Side Self L T S G U R (UScalar ty)} {Z : Sided ρ}

/-- The sums of one block. -/
theorem cross_block_stars (c : Scene P d pts me test ρ) (h : IsSide I P me test x Z) {sent : Prop} (hs : Staged P Z 0 sent) {n b : ℕ}
    (hn : n = (layout P.steps.val ρ).stars) (each m e last : Usize) (right : alloc.vec.Vec Element) (sums : alloc.vec.Vec S) (hb : b ≤ 8)
    (hm : m.val < b) (hc : each.val < 2 ^ 35) (he : e.val = m.val * each.val) (hl : last.val = min n ((m.val + 1) * each.val))
    (hr : Are (AreValues ρ) right.val n fun e => (Z.star P pts e).2.2) (hz : Are I.sum sums.val b fun _ => 0) :
    check.side.Side.cross_stars_loop0_loop0 C x P d each right sums m e last ⦃ x' s => IsSide I P me test x' Z ∧
      Are I.sum s.val b fun o => crossing n each.val m.val o (starTerm P pts Z) ⦄ := by
  have B := bounded c.formed ρ
  have cap := B.stars
  have : m.val * each.val ≤ 8 * 2 ^ 35 := Nat.mul_le_mul (by omega) (by omega)
  rw [Nat.add_mul, Nat.one_mul] at hl
  let F := fun o r => if m.val * each.val + r < n ∧ o * each.val + r < n then
    starTerm P pts Z (m.val * each.val + r) (o * each.val + r) else 0
  unfold check.side.Side.cross_stars_loop0_loop0
  refine loop.spec_decr_nat (fun y => last.val - y.2.2.val) (fun y => IsSide I P me test y.1 Z ∧ m.val * each.val ≤ y.2.2.val ∧
    y.2.2.val ≤ m.val * each.val + each.val ∧ Are I.sum y.2.1.val b fun o => ∑ r ∈ range (y.2.2.val - m.val * each.val), F o r) _ _ _ ?_
      ⟨h, he.ge, by dsimp only; omega, by simpa [he] using hz⟩
  rintro ⟨x, s, e⟩ ⟨h, h1, h2, h3⟩
  dsimp only at h h1 h2 h3
  simp only [check.side.Side.cross_stars_loop0_loop0.body, UScalar.lt_equiv, lift, alloc.vec.Vec.deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
  split
  · refine spec_bind (mul_ok (by omega)) fun i hi => spec_bind (sub_ok (by omega)) fun a ha =>
      spec_bind (cross_run_spec C c.data c.stands (hn ▸ hasSets B h hs) h.room e last a each _ s.slice ‹_› (by omega) (by omega) (by omega) hb
        (by rwa [deref_val]) h3) ?_
    rintro ⟨len, _, s'⟩ ⟨p1, p2, ⟨m', rfl, p3⟩, p4⟩
    refine spec_bind (add_ok (by omega)) fun e' he' => (spec_ok _).2 ⟨⟨with_room h p3, by dsimp only; omega, by dsimp only; omega, ?_⟩,
      by dsimp only; omega⟩
    refine p4.congr fun o _ => ?_
    dsimp only
    rw [show e'.val - m.val * each.val = e.val - m.val * each.val + len.val by omega, sum_range_add]
    congr 1
    refine sum_congr rfl fun k hk => ?_
    have := mem_range.1 hk
    simp only [F, ha, hi, ← Nat.add_assoc, show m.val * each.val + (e.val - m.val * each.val) = e.val by omega,
      show e.val + k < n by omega, true_and]
  · refine (spec_ok _).2 ⟨h, h3.congr fun o _ => sum_subset (range_subset_range.2 (by omega)) fun r h4 h5 => if_neg ?_⟩
    simp only [mem_range] at h4 h5
    omega

theorem _root_.Refine.LargeEngine.Sides.cross_stars_spec
    (c : Scene P d pts me test ρ) (h : IsSide I P me test x Z) {sent : Prop} (hs : Staged P Z 0 sent) (cross : Slice L)
    {f : ℕ → Chk ρ} {b : ℕ} (hb : b = (layout P.steps.val ρ).blocks[0]!) (hc : Are I.one cross.val (b * b) f) :
    check.side.Side.cross_stars C x P d cross ⦃ x' r => IsSide I P me test x' Z ∧ Are I.one r.val (b * b) fun k =>
      f k + pairing ρ (atMe P me Z.values .Out) (Z.crossStars P pts (k / b) (k % b)) ⦄ := by
  have B := bounded c.formed ρ
  have cap := B.stars
  have some : 0 < (layout P.steps.val ρ).blocks.length := by have := B.stay; omega
  have hb' := B.blocks 0 some
  rw [← hb] at hb'
  have bb : b * b ≤ 8 * 8 := Nat.mul_le_mul hb'.2 hb'.2
  have hn := h.names.2.2.2.1
  unfold check.side.Side.cross_stars check.side.Side.cross_stars_loop0
  refine spec_bind (block_at h.names.2.2 _ some) fun n e => ?_
  obtain rfl : b = n.val := hb.trans e.symm
  refine spec_bind (up_ok _ _ (by omega)) fun each he => spec_bind (rights_spec C c.data c.stands (hasSets B h hs) hn) fun right hr =>
    spec_bind (zeros_spec C n (by omega)) fun sums hz => ?_
  have small := upTo_le x.layout.stars.val (show 0 < n.val by omega)
  let G := fun k => f k + pairing ρ (atMe P me Z.values .Out) (Z.crossStars P pts (k / n.val) (k % n.val))
  refine spec_bind (Pₘ := fun r : _ × Slice L => IsSide I P me test r.1 Z ∧ Are I.one r.2.val (n.val * n.val) G) (index_loop _
    (fun j (r : _ × Slice L × alloc.vec.Vec S) => IsSide I P me test r.1 Z ∧ Are I.sum r.2.2.val n.val (fun _ => 0) ∧
      Are I.one r.2.1.val (n.val * n.val) fun k => if k / n.val < j then G k else f k) _ _ _ _ (by simp) ⟨h, hz, by simpa using hc⟩ ?_ ?_) ?_
  · rintro m it it' ⟨x', cr, s⟩ hm nx ⟨p1, p2, p3⟩
    have : (m.val + 1) * each.val ≤ 8 * 2 ^ 35 := Nat.mul_le_mul (by omega) (by omega)
    have : m.val * each.val ≤ 8 * 2 ^ 35 := Nat.mul_le_mul (by omega) (by omega)
    have room := succ_mul_le (n := n.val) hm
    simp only [check.side.Side.cross_stars_loop0.body, nx, lift, alloc.vec.Vec.deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (mul_ok (by omega)) fun e1 h1 => spec_bind (add_ok (by simp; omega)) fun i hi => ?_
    have hi : i.val = m.val + 1 := hi
    refine spec_bind (mul_ok (by rw [hi]; omega)) fun i1 h2 => spec_bind (min_ok _ _) fun last hl =>
      spec_bind (cross_block_stars C c p1 hs rfl each m e1 last right s hb'.2 hm (by omega) h1 (by rw [hl, h2, hi, hn]) hr p2) ?_
    rintro ⟨x1, s1⟩ ⟨q1, q2⟩
    refine spec_bind (mul_ok (by omega)) fun i2 h3 => spec_bind (close_all_spec C q1 s1.slice cr i2 1#usize q2 p3
      (fun o ho => by simp; omega) (by omega)) ?_
    rintro ⟨x2, s2, cr2⟩ ⟨r1, r2, r3⟩
    refine (spec_ok _).2 ⟨_, rfl, r1, r2, r3.congr fun k hk => ?_⟩
    have dm := Nat.div_add_mod k n.val
    have ml := Nat.mod_lt k (show 0 < n.val by omega)
    simp only [h3, show (1#usize).val = 1 from rfl, Nat.one_mul]
    by_cases u : k / n.val = m.val
    · rw [if_neg (by omega), if_pos (by omega), sum_eq_single (k % n.val) (fun o _ ne => if_neg (by rw [u, Nat.mul_comm] at dm; omega))
        (fun z => absurd (mem_range.2 ml) z), if_pos (by rw [u, Nat.mul_comm] at dm; omega)]
      simp only [G, u, Sided.crossStars, he, hn, ← hb]
    · rw [sum_eq_zero fun o ho => if_neg fun z => u (by
        rw [z, Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (mem_range.1 ho), Nat.add_zero]), add_zero]
      simp only [show k / n.val < m.val ↔ k / n.val < m.val + 1 by omega]
  · rintro it it' ⟨x', cr, s⟩ nx ⟨p1, -, p3⟩
    simp only [check.side.Side.cross_stars_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, p1, p3.congr fun k hk => if_pos (Nat.div_lt_of_lt_mul hk)⟩
  · rintro ⟨x', cr⟩ p
    refine spec_bind (wiped_vec (fun a => ?_) right) fun _ _ => (spec_ok _).2 p
    obtain ⟨m, hm⟩ := each_ok (zeroize.Zeroize.Blanket U64.Insts.ZeroizeDefaultIsZeroes).zeroize (fun _ => ⟨_, rfl⟩) a.val
    exact ⟨_, by simp only [Array.Insts.ZeroizeZeroize.zeroize, hm, bind_tc_ok]; rfl⟩

end Refine.LargeEngine.Sides.Fold
