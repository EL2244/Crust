import Refine.LargeEngine.Proof.Side.Terms
import Refine.LargeEngine.Proof.Side.Whole
import Refine.LargeEngine.Proof.Side.Groups
import Refine.LargeEngine.Proof.Side.Stars
/-! # A level -/
noncomputable section
namespace Refine.LargeEngine.Sides
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.program
open large_engine.check.rows (Read)
open Calls Proof
variable {Self L T S G U R : Type} {ty : UScalarTy} (C : check.ring.Check Self L T S G U R (UScalar ty)) {ρ : Ring}
  {I : Sight ρ L T S G U R} [K : CheckLaws C ρ I]
include K
variable {P : Plan} {d : Slice base.Data} {pts : List Vector} {me test : ℕ} {x : check.side.Side Self L T S G U R (UScalar ty)} {Z : Sided ρ}

theorem side_level_spec (c : Scene P d pts me test ρ) (h : IsSide I P me test x Z) (l : Usize) {sent : Prop} (hs : Staged P Z l.val sent)
    (hl : l.val < (layout P.steps.val ρ).blocks.length) : check.side.Side.level C x P d l ⦃ r x' =>
      IsData r (some (ρ, (Z.level P pts me test l.val).1)) ∧ IsSide I P me test x' (Z.level P pts me test l.val).2 ∧
      Staged P (Z.level P pts me test l.val).2 l.val True ⦄ := by
  have := w64 C
  have B := capped c.formed ρ
  have bl := B.block _ hl
  have := B.sizes
  have := degree_le ρ
  have := coords_pos ρ
  have sl := c.formed.terms.slots
  obtain ⟨n1, n2, n3⟩ := hs.entries
  have n4 : Z.s.length < 2 ^ 45 := by
    have : (layout P.steps.val ρ).each * (layout P.steps.val ρ).width ≤ 2 ^ 35 * 256 := Nat.mul_le_mul (by omega) (B.width.trans ‹_›)
    dsimp only at n3
    split at n3 <;> split at n3 <;> omega
  obtain ⟨-, -, masks, -⟩ := drawn_wires c
  have θ : ∀ a b : Ten ρ, pairing ρ (atMe P me Z.values .Out) (a + b) = _ := pairing_add_right _
  unfold check.side.Side.level
  rw [K.ring]
  simp only [bind_tc_ok]
  refine spec_bind ((IsLay.blocks h.names.2.2).at hl) fun b eb => ?_
  replace eb : b.val = (layout P.steps.val ρ).blocks[l.val]! := eb
  have b8 : b.val ≤ 8 := by omega
  have bb : b.val * b.val ≤ 64 := Nat.mul_le_mul b8 b8
  refine spec_bind (Ring.degree_spec ρ) fun n en => spec_bind (mul_is b b rfl (by omega)) fun i ei => spec_bind K.zero_one fun t ht =>
    spec_bind (Check.ones_spec C t i) fun cross ec => spec_bind (Ring.planes_spec ρ) fun w ew => spec_bind (div_is n w (by omega)) fun low el => ?_
  have A0 : Are I.one cross.val (b.val * b.val) fun _ => 0 := by rw [ec, ei]; exact Are.replicate fun _ _ => ht
  refine spec_bind (Pₘ := fun (u : check.side.Side Self L T S G U R (UScalar ty) × alloc.vec.Vec L) => IsSide I P me test u.1 Z ∧
    Are I.one u.2.val (b.val * b.val) fun k => pairing ρ (atMe P me Z.values .Out)
      (if l.val < (layout P.steps.val ρ).stay then Z.crossGroups P l.val (k / b.val) (k % b.val) else 0)) ?_ fun ⟨x1, c1⟩ ⟨h1, A1⟩ => ?_
  · have e := h.names.2.2.2.2.1
    split
    · have lt : l.val < (layout P.steps.val ρ).stay := by scalar_tac
      obtain ⟨s, back, e1, e2, e3⟩ := lend_vec cross
      simp only [e1, bind_tc_ok, Std.uncurry_apply_pair]
      exact spec_bind (cross_groups_spec C c.formed h l hs lt s eb (e2 ▸ A0)) fun ⟨y, s'⟩ ⟨p1, p2⟩ =>
        (spec_ok _).2 ⟨p1, (e3 s').symm ▸ p2.congr fun k _ => by rw [if_pos lt, zero_add]⟩
    · exact (spec_ok _).2 ⟨h, A0.congr fun k _ => by rw [if_neg (by scalar_tac), pairing_zero_right]⟩
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Pₘ := fun (u : check.side.Side Self L T S G U R (UScalar ty) × alloc.vec.Vec L) => IsSide I P me test u.1 Z ∧
    Are I.one u.2.val (b.val * b.val) fun k => pairing ρ (atMe P me Z.values .Out)
      ((if l.val < (layout P.steps.val ρ).stay then Z.crossGroups P l.val (k / b.val) (k % b.val) else 0) +
        if l.val = 0 then Z.crossStars P pts (k / b.val) (k % b.val) else 0)) ?_ fun ⟨x2, c2⟩ ⟨h2, A2⟩ => ?_
  · split
    · have z : l.val = 0 := by scalar_tac
      obtain ⟨s, back, e1, e2, e3⟩ := lend_vec c1
      simp only [e1, bind_tc_ok, Std.uncurry_apply_pair]
      exact spec_bind (cross_stars_spec C c h1 (z ▸ hs) s (z ▸ eb) (e2 ▸ A1)) fun ⟨y, s'⟩ ⟨p1, p2⟩ =>
        (spec_ok _).2 ⟨p1, (e3 s').symm ▸ p2.congr fun k _ => by rw [if_pos z, θ]⟩
    · exact (spec_ok _).2 ⟨h1, A1.congr fun k _ => by rw [if_neg (show ¬ l.val = 0 by scalar_tac), add_zero]⟩
  obtain ⟨s, back, e1, e2, e3⟩ := lend_vec c2
  simp only [e1, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (cross_whole_spec C h2 n1 n4 b s (by omega) (e2 ▸ A2)) fun ⟨x3, s'⟩ ⟨h3, A3⟩ =>
    spec_bind (wires_spec C x3 (h3.names.1 ▸ c.rows)) fun W ⟨eW, _⟩ => ?_
  rw [h3.names.1] at eW
  subst eW
  have M : Are (fun w (k : ℕ) => w = (wiresAt P test).masks.val[k]! ∧ Sourced P w ρ (degreeOf ρ / coords ρ *
      upTo (2 * (layout P.steps.val ρ).blocks[k]! - 2) P.terms.slots.val) .Whole) (wiresAt P test).masks.val
      (layout P.steps.val ρ).blocks.length id := ⟨masks.length_eq, fun k hk => ⟨(getElem!_pos _ k hk).symm, by
    have := (List.forall₂_iff_get.1 masks).2 k hk (masks.length_eq ▸ hk)
    rwa [id, getElem!_pos _ k (masks.length_eq ▸ hk)]⟩⟩
  have own := Are.of_map h3.own
  have es : (alloc.vec.Vec.len x.weights).val = P.terms.slots.val := by simpa using (Are.of_map h.own).1
  refine spec_bind (M.at hl) fun m ⟨e5, hm⟩ => spec_bind (held_source C c hm) fun mk ⟨g1, g2, g3⟩ =>
    spec_bind (Sides.denominators_spec C b (by omega)) fun below ⟨_, hd⟩ => spec_bind (mul_is 2#usize b (n := 2 * b.val) rfl (by omega)) fun i2 f2 =>
    spec_bind (sub_is i2 2#usize (by simp; omega)) fun i3 f3 => ?_
  have f3 : i3.val = 2 * b.val - 2 := by rw [f3, f2]; rfl
  have : degreeOf ρ * i3.val ≤ 256 * 14 := Nat.mul_le_mul ‹_› (by omega)
  refine spec_bind (mul_is n i3 (by rw [en]) (by omega)) fun i4 f4 => spec_bind (Calls.Planes.new_spec _ 1#usize i4 (by simp) (by omega)) fun out ho =>
    spec_bind (Check.wipe_ones_spec C x3.kept) fun v ev => spec_bind (mul_is 2#usize b (n := 2 * b.val) rfl (by omega)) fun i5 f5 =>
    spec_bind (sub_is i5 2#usize (by simp; omega)) fun i6 f6 => ?_
  have f6 : i6.val = 2 * b.val - 2 := by rw [f6, f5]; rfl
  rw [f4, f3, ← f6] at ho
  refine spec_bind (terms_loop_spec C x3.weights x3.z v (back s') below x3.room b n _ low i6 mk out _ (f := Z.cross P pts me l.val) (es ▸ own) h3.z ev
    h3.room (by omega) en (by omega) (by rw [el, en]; exact Nat.div_le_self _ _) f6 ((e3 s').symm ▸ A3.congr fun k _ => by rw [eb]; rfl) hd g1 g2
    (by rw [g3, el, en, ew, f6, eb, es]; rfl) ho) fun ⟨k', r, o⟩ ⟨p1, p2, p3⟩ => spec_bind (Check.wipe_ones_spec C _) fun _ _ => ?_
  rw [es, el, en, ew, f6, eb, e5] at p1 p3
  refine spec_bind (hold_spec' C o _ p3) fun y hy => (spec_ok _).2 ⟨?_, { h3 with kept := p1.forall, room := p2 },
    { hs with kept := fun _ _ => by simp [Sided.level] }⟩
  refine (congrArg (fun g => IsData y (some (ρ, laidOut g))) (List.map_congr_left fun i hi => ?_)).mp hy
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]
  rfl

end Refine.LargeEngine.Sides
