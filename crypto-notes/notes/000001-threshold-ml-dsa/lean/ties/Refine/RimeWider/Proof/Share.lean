import Refine.RimeWider.Proof.Share.Classes
import Refine.RimeWider.Proof.Share.Link
/-! # Shares, rests and residuals -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)

variable {φ : Fns} {x : params.Row} {ρ : Row} (hF : Fills φ ρ) (h : IsRow x ρ) (i : U16) (hi : i.val ∈ ρ.parties)
  (held : Slice U64) (pieces : Slice I32) (noises : Slice (U64 × alloc.vec.Vec SignedPoly)) {p ζ : ℕ → Pair}
/-- y holds the share and the rest in S. -/
def Both (φ : Fns) (ρ : Row) (p ζ : ℕ → Pair) (i : ℕ) (y : alloc.vec.Vec Long × alloc.vec.Vec Long) (S : Parties) : Prop :=
  IsVec y.1.val (share φ ρ p i S) ∧ IsVec y.2.val (rest φ ρ p i S ζ) ∧ Small (2 ^ 44) (share φ ρ p i S) ∧ Small (2 ^ 60) (rest φ ρ p i S ζ)
include hF h in
theorem Share.classes_of (list : Slice U64) (hp : Pieces φ ρ i.val held.val pieces.val p) (hl : list.val.length ≤ 24)
    (hq : ∀ s ∈ list.val, ρ.Quorum (setOf s.val)) : share.classes x list held pieces ⦃ v =>
      v.val.length = list.val.length * min ρ.g ρ.T * 2816 ∧ ∀ b < list.val.length, Share.Classes (min ρ.g ρ.T) held.val pieces.val
        list.val[b]! (part v.val (b * min ρ.g ρ.T * 2816) (min ρ.g ρ.T * 2816)) ⦄ := by
  have lh := (Share.held_words hp).1
  exact Share.classes_spec h list held pieces hl (lh ▸ (held_length h.listed _).trans (tame h.listed).counts.1)
    (by rw [hp.pieces.1, List.length_map, lh]) fun m hm s hs => Share.meet_range hF h.listed hp (hq s hs) m hm
include hF h hi
set_option linter.unusedSectionVars false in
theorem residuals_spec {count : ℕ} (_he : ρ.estimates = .family count) (hp : Pieces φ ρ i.val held.val pieces.val p)
    (hn : Noises φ ρ i.val noises.val ζ) (weights : Slice I64)
    (hw : ints weights.val = (ρ.held φ i.val).flatMap fun m => (ρ.own φ i.val).map (φ.weights ρ.plain.title i.val m)) :
    share.residuals held pieces noises weights
      ⦃ v => Stacked v.val ((ρ.held φ i.val).map (mean φ ρ i.val (estimate φ ρ p ζ))) ⦄ :=
  Share.residuals_of hF h i held pieces noises hp hn weights hw
variable (residuals : Slice I64) (hh : Holds φ ρ i.val held.val pieces.val noises.val residuals.val p ζ)
include hh
theorem shares_and_rests_spec (list : Slice U64) (hl : list.val.length ≤ 24)
    (hq : ∀ s ∈ list.val, ρ.Quorum (setOf s.val) ∧ i.val ∈ setOf s.val) :
    share.shares_and_rests x i list held pieces noises residuals
      ⦃ v => List.Forall₂ (fun y s => Both φ ρ p ζ i.val y (setOf s.val)) v.val list.val ⦄ := by
  have big := @usize_big
  obtain ⟨-, -, -, -, -, t9⟩ := (tame h.listed).sizes
  unfold share.shares_and_rests share.shares_and_rests_loop
  refine spec_bind (Share.classes_of hF h i held pieces list hh.toPieces hl fun s hs => (hq s hs).1) fun c ⟨c1, c2⟩ => ?_
  refine spec_bind (kinds_spec h) fun g hg => ?_
  refine index_loop _ (fun k (y : alloc.vec.Vec I64 × alloc.vec.Vec (alloc.vec.Vec Long × alloc.vec.Vec Long)) => y.1 = c ∧
    List.Forall₂ (fun y s => Both φ ρ p ζ i.val y (setOf s.val)) y.2.val (list.val.take k)) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro b it it' ⟨c', out⟩ hb e ⟨(q : c' = c), ho⟩
    subst c'
    have hb : b.val < list.val.length := by simpa using hb
    have lo : out.val.length = b.val := by rw [ho.length_eq, List.length_take]; omega
    have m1 : (b.val + 1) * g.val ≤ list.val.length * g.val := Nat.mul_le_mul_right _ hb
    have m2 : list.val.length * g.val ≤ 24 * 9 := Nat.mul_le_mul hl (by omega)
    have m3 : (b.val + 1) * g.val = b.val * g.val + g.val := Nat.succ_mul _ _
    rw [← hg] at c1 c2
    simp only [share.shares_and_rests_loop.body, e, bind_tc_ok, Share.size_eq]
    refine spec_bind (Usize.mul_spec (x := b) (y := g) (by omega)) fun i1 e1 => ?_
    refine spec_bind (Usize.mul_spec (x := i1) (y := 2816#usize) (by simp; omega)) fun i3 e3 => ?_
    step as ⟨i4, e4⟩
    refine spec_bind (Usize.mul_spec (x := i4) (y := g) (by rw [e4]; omega)) fun i5 e5 => ?_
    rw [e4] at e5
    refine spec_bind (Usize.mul_spec (x := i5) (y := 2816#usize) (by simp; omega)) fun i7 e7 => ?_
    have e3 : i3.val = b.val * g.val * 2816 := by rw [e3, e1]; rfl
    have e7 : i7.val = b.val * g.val * 2816 + g.val * 2816 := by rw [e7, e5, m3, add_mul]; rfl
    refine spec_bind (AllLive.Tie.vec_range c i3 i7 (by omega) (by omega)) fun cl hcl => ?_
    refine spec_bind (AllLive.Tie.slice_index list b hb) fun s hs => ?_
    have mem : s ∈ list.val := by rw [hs, getElem!_pos list.val b.val hb]; exact List.getElem_mem hb
    have hc : Share.Classes (min ρ.g ρ.T) held.val pieces.val s cl.val := by
      rw [hcl, e7, e3, Nat.add_sub_cancel_left, hs, ← hg]; exact c2 b.val hb
    refine spec_bind (Share.from_classes_of hF h hi (hq s mem) hc noises residuals hh) fun y hy => ?_
    step as ⟨o, eo⟩
    refine ⟨_, rfl, rfl, ?_⟩
    rw [eo, List.take_add_one, List.getElem?_eq_getElem hb, ← getElem!_pos list.val b.val hb, ← hs]
    exact List.rel_append ho (.cons hy .nil)
  · rintro it it' ⟨c', out⟩ e ⟨-, ho⟩
    simp only [share.shares_and_rests_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using ho⟩
theorem share_and_rest_spec (s : U64) (hq : ρ.Quorum (setOf s.val) ∧ i.val ∈ setOf s.val) :
    share.share_and_rest x i s held pieces noises residuals ⦃ y => Both φ ρ p ζ i.val y (setOf s.val) ⦄ := by
  unfold share.share_and_rest
  simp only [lift, bind_tc_ok]
  refine spec_bind (Share.classes_of hF h i held pieces _ hh.toPieces (by simp) fun t ht => ?_) fun c ⟨c1, c2⟩ => ?_
  · rw [show t = s by simpa using ht]; exact hq.1
  refine Share.from_classes_of hF h hi hq ?_ noises residuals hh
  have := c2 0 (by simp)
  rw [Fips204.part, zero_mul, zero_mul, List.drop_zero, List.take_of_length_le (by rw [c1]; simp)] at this
  simpa using this
end Refine.RimeWider
