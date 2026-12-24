import Refine.LargeEngine.Proof.Side.Take.Fold
import Refine.LargeEngine.Proof.Side.Take.Claim
import Refine.LargeEngine.Proof.Side.Stars
import Refine.LargeEngine.Proof.Side.Take.Sizes
/-! # The sums of a level -/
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

theorem _root_.Refine.LargeEngine.Sides.take_level_spec
    (c : Scene P d pts me test ρ) (h : IsSide I P me test x Z) (l : Usize) (hs : Staged P Z l.val True)
    (hl : l.val < (layout P.steps.val ρ).blocks.length) (a : base.Data) (v : Vector) (g : Array U8 64#usize) (y : Bool × Sided ρ)
    (ha : IsData a v) (hv : Sized v ρ 1 (degreeOf ρ * (2 * (layout P.steps.val ρ).blocks[l.val]! - 2)))
    (e : Z.takeLevel P pts me l.val v.grid (bytes g.val) = some y) : check.side.Side.take_level C x P d l a g ⦃ r x' =>
      r = y.1 ∧ IsSide I P me test x' y.2 ∧ Staged P y.2 (l.val + 1) False ⦄ := by
  have B := bounded c.formed ρ
  have hb := B.blocks _ hl
  have stay := B.stay
  have stars := B.stars
  have wide : (layout P.steps.val ρ).each * (layout P.steps.val ρ).width ≤ 2 ^ 35 * 256 := Nat.mul_le_mul B.each.le (B.width.trans (degree_le ρ))
  obtain ⟨grid, rfl, g1, g2⟩ := hv
  obtain ⟨⟨u, s'⟩, drawn, rfl⟩ := Option.map_eq_some_iff.1 e
  clear e
  obtain ⟨-, -, -, basis⟩ := onRings_holds C ρ I
  have m0 : Mid P Z _ _ (l.val ≠ 0) := ⟨hs.values, hs.entries, hs.extra, hs.groups, hs.sets, hs.first⟩
  unfold check.side.Side.take_level
  refine spec_bind (block_at h.names.2.2 l hl) fun b eb => spec_bind (seen_spec C a _ ha) fun p hp =>
    spec_bind (coins_spec C _ ⟨by decide +kernel, by decide +kernel⟩ g) fun st hst => spec_bind (Check.draw_one_spec C st _ u s' hst drawn) ?_
  rintro ⟨coin, _⟩ ⟨hcoin, -⟩
  refine spec_bind (basis b (by omega)) fun v0 ⟨_, h0⟩ => spec_bind (h0 coin u hcoin) fun w hw => spec_bind (mul_ok (by simp; omega)) fun i hi => ?_
  have hi : i.val = 2 * b.val := hi
  refine spec_bind (sub_ok (by simp; omega)) fun i1 h1 => ?_
  have h1 : i1.val = 2 * b.val - 1 := hi ▸ h1
  refine spec_bind (basis i1 (by omega)) fun v1 ⟨_, h2⟩ => spec_bind (h2 coin u hcoin) fun w' hw' => ?_
  rw [h1] at hw'
  have lw : (basisAt ρ b.val u).length = b.val := by simp [basisAt]
  have hd : List.Forall₂ I.one w.deref.val (basisAt ρ b.val u) := by rwa [deref_val]
  refine spec_bind (move_claim_spec C c.formed.terms h b p _ (by omega) (eb ▸ hs.kept trivial hl) hp g1 (eb ▸ g2) (by rwa [deref_val])
    (by simp [basisAt])) fun x1 q1 => ?_
  have top := hs.entries.2
  dsimp only at top
  refine spec_bind (fold_spec C q1 _ hd (by omega) hs.entries.1 ⟨top.1, by dsimp only; split_ifs at top <;> omega⟩ hs.extra.2) fun x2 q2 => ?_
  dsimp only [Vector.grid, Option.map, Option.getD]
  rw [← eb]
  have m2 := Mid.fold (w := basisAt ρ b.val u) (Z := { Z with claim := Z.moved P me b.val grid (basisAt ρ (2 * b.val - 1) u) }) { m0 with } (by omega)
  generalize Sided.fold _ _ = Z2 at q2 m2 ⊢
  generalize basisAt ρ b.val u = W at *
  refine spec_bind (Pₘ := fun x3 => IsSide I P me test x3 (if l.val = 0 then Z2.spreadStars P pts W else Z2)) ?_ fun x3 q3 => ?_
  · simp only [UScalar.eq_equiv, show (0#usize).val = 0 from rfl]
    split
    · exact stars_step C c q2 m2 (by split_ifs <;> omega) w hw (by omega)
    · exact (spec_ok _).2 q2
  let A := fun Y : Sided ρ => fun l => Mid P Y (3 + (layout P.steps.val ρ).stars + if l < (layout P.steps.val ρ).stay then 0
    else (layout P.steps.val ρ).each * (layout P.steps.val ρ).width) (if l < (layout P.steps.val ρ).stay then groupsIn ρ P.steps.val else 0) True
  have m3 : A (if l.val = 0 then Z2.spreadStars P pts W else Z2) l.val := by
    split
    · exact (m2.spreadStars (by omega) (by rw [lw, eb, ‹l.val = 0›])).mono (by split_ifs <;> omega) rfl id
    · exact m2.mono (by split_ifs <;> omega) rfl fun _ => ‹_›
  generalize (if l.val = 0 then Z2.spreadStars P pts W else Z2) = Z3 at q3 m3 ⊢
  refine spec_bind (Pₘ := fun x4 => IsSide I P me test x4 (if l.val < (layout P.steps.val ρ).stay then Z3.weigh P l.val W else Z3)) ?_
    fun x4 q4 => ?_
  · simp only [UScalar.lt_equiv, q3.names.2.2.2.2.1]
    split
    · exact weigh_spec C B q3 l _ hd (by omega) (m3.groups.1.trans (if_pos ‹_›))
    · exact (spec_ok _).2 q3
  have m4 : A (if l.val < (layout P.steps.val ρ).stay then Z3.weigh P l.val W else Z3) l.val := by
    split
    exacts [m3.weigh _, m3]
  generalize (if l.val < (layout P.steps.val ρ).stay then Z3.weigh P l.val W else Z3) = Z4 at q4 m4 ⊢
  have len : (layout P.steps.val ρ).blocks.length < 2 ^ 64 - 1 := by
    have := (Build.layouts_holds K.words64 P ρ c.formed.toShaped c.formed.mass).2.2.2.2.2.1
    omega
  refine spec_bind (add_ok (by simp; omega)) fun i2 h3 => ?_
  have h3 : i2.val = l.val + 1 := h3
  refine spec_bind (Pₘ := fun x5 => IsSide I P me test x5 (if l.val + 1 = (layout P.steps.val ρ).stay then
    Z4.spreadGroups P (if l.val = 1 then Z4.first.flatMap fun a => W.map (a * ·) else W) else Z4)) ?_ fun x5 q5 =>
      spec_bind (Check.is_node_spec C coin u hcoin) fun n hn => (spec_ok _).2 ⟨by simp only [hn], q5, ?_⟩
  · simp only [UScalar.eq_equiv, q4.names.2.2.2.2.1, h3, show (1#usize).val = 1 from rfl]
    split
    · have zero := B.blocks 0 (by omega)
      rw [← m4.first trivial] at zero
      refine spec_bind (Pₘ := fun r : alloc.vec.Vec L => List.Forall₂ I.one r.val (if l.val = 1 then Z4.first.flatMap fun a => W.map (a * ·) else W))
        ?_ fun r hr => groups_step C B q4 m4 (by split_ifs <;> omega) _ (by rwa [deref_val]) ?_
      · split
        · exact pairs_spec C _ _ (by rw [deref_val]; exact q4.first) hd zero.2 (by omega)
        · exact (spec_ok _).2 hw
      · split
        · simpa using Nat.mul_le_mul zero.2 (show W.length ≤ 8 by omega)
        · omega
    · exact (spec_ok _).2 q4
  · suffices m : A _ (l.val + 1) from ⟨m.values, m.entries, m.extra, m.groups, m.sets, fun _ => m.first trivial, False.elim⟩
    by_cases k : l.val + 1 = (layout P.steps.val ρ).stay
    · rw [if_pos k]
      exact m4.spreadGroups.mono (by split_ifs <;> omega) (by rw [if_neg (by omega)]) id
    · rw [if_neg k]
      exact m4.mono (by split_ifs <;> omega) (by split_ifs <;> first | rfl | omega) id

end Refine.LargeEngine.Sides.Fold
