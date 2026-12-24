import Refine.GyreHelpedBatch.Statement.Joined
import Refine.GyreHelpedBatch.Proof.SoundJoin
/-! # A passed batch on the translated code -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open List (ofFn)

theorem drive_tells (hF : Follows) (hP : Prepares) (hw : Wide) {X : Streams} {O} (hX : Draws X O) {geo g} (hg : IsGeometry geo g)
    {P : Setting} {p} (hp : IsPublic p P) {B : ℕ} (hB : B < 2 ^ 32) {a : Fin g.M} {s : Given} (h : Given.Fits B a s p) :
    s.drive geo p ⦃ x => Tells O (Given.part P B a s) ((Given.part P B a s).after O (s.msgs.map fun b => bytes b.val)) groupsInst
      (fun x o => List.Forall₂ (GivesOut P.kid) x.parts.val (ofFn o)) x ⦄ := by
  obtain ⟨h1, h2, h3, ⟨x, hx, h4⟩, h5⟩ := h
  obtain ⟨⟨k1, -, k3, -⟩, -, k5⟩ := hg.valid
  have hI := hP hw P p hp g.κ _ _ k1 (by unfold Geometry.D₀ at k3; omega) h3
  rw [hx, WP.spec_ok] at hI
  refine WP.spec_bind (hI.2 B s.parts hB h4) fun m hm => ?_
  obtain ⟨R, hn, hR⟩ := hF hw X O hX geo g hg groupsInst _ (Given.part P B a s) m hm s.id s.keys p.kid s.task s.seed h1
    (List.ext_getElem (by simp [h2]) fun i hi _ => by
      simp only [List.getElem_map, List.getElem_ofFn, Given.part, getElem!_pos s.keys.val i (by simpa using hi)]) hp.kid rfl rfl
  refine WP.spec_bind hn fun x₀ r₀ => ?_
  unfold Part.after
  generalize Helper.new g = y₀ at r₀
  generalize s.msgs = l at h5
  induction l generalizing x₀ y₀ with
  | nil => exact (WP.spec_ok _).2 (hR _ _ r₀).1
  | cons b l ih =>
    exact WP.spec_bind ((hR _ _ r₀).2 b (h5 b (by simp))) fun ⟨_, _⟩ hr => ih _ _ hr.2 fun c hc => h5 c (by simp [hc])

theorem joined_of (hF : Follows) (hP : Prepares) : Joined := by
  intro hw g hg Ch hCh P B hB τ τ'
  obtain ⟨bad, hb, h⟩ := sound_holds g hg Ch hCh B P.a.2 τ τ'
  refine ⟨bad, hb, fun X O hX geo hgeo p hp s => ?_⟩
  intro w l hs
  refine ⟨fun a ha => WP.spec_mono (drive_tells hF hP hw hX hgeo hp hB (hs a ha)) fun _ _ => trivial,
    fun ht hA hC x hx j hj hpass hc => ?_⟩
  have tells (a) (ha : a ∉ Ch) := (WP.spec_ok _).1 (hx a ha ▸ drive_tells hF hP hw hX hgeo hp hB (hs a ha))
  have passed (a) (ha : a ∉ Ch) (e : (x a).step = .Passed) : ((w a).after O (l a)).stage = .passed :=
    ((WP.spec_ok _).1 (tells a ha).step).1.1 e
  have e1 : (sizes g.κ B).randoms = B * Circuit.size g.κ := (Nat.mul_add _ _ _).symm
  have e2 : (sizes g.κ B).covers = B * Circuit.shows g.κ :=
    (Nat.mul_add _ _ _).symm.trans (congrArg (B * ·) (Nat.add_sub_cancel' (Nat.le_add_left _ _)))
  obtain ⟨o, ho, ht⟩ := h O w l (fun a ha => ⟨rfl, e1, e2, rfl, ht a ha⟩) hA hC j hj (passed j hj hpass) hc
  refine ⟨o, ht, fun a ha e => WP.spec_mono (tells a ha).program fun r hr => ?_⟩
  cases r with
  | none => exact absurd (passed a ha e) hr
  | some m =>
    obtain ⟨-, -, o', hn, hY⟩ := hr
    rcases (ho a ha).1 with k | k
    · cases k.symm.trans hn
    · exact ⟨m, rfl, Plan.pass.inj (hn.symm.trans k) ▸ hY⟩
end Refine.GyreHelpedBatch
