import Refine.Yedoma.Statement.Profile
import Refine.Yedoma.Proof.Basics
/-! # The calls on seals -/
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma

theorem seals_eq (a b : sealed.Seals) : sealed.Seals.Insts.CoreCmpPartialEqSeals.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [sealed.Seals.Insts.CoreCmpPartialEqSeals.eq, read_discriminant, sealed.Seals.read_discriminant]
theorem seals_ne (a b : sealed.Seals) :
    core.cmp.PartialEq.ne.trait_default sealed.Seals.Insts.CoreCmpPartialEqSeals a b = ok (decide (a ≠ b)) := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, seals_eq]
theorem profile_sealed (c : profile.Profile) : sealed.Profile.sealed c = ok (decide (Profile.of c).Sealed) := seals_ne _ _
/-- The test that profile and keys are of one kind. -/
theorem kind_iff (p : Profile) (k : seed_engine.keys.Keys) : decide p.Sealed = k.«seal».isSome ↔ p.Kind k := by
  unfold Profile.Kind
  by_cases h : p.Sealed <;> cases k.«seal».isSome <;> simp [h]
theorem seals_fit_eq (c : profile.Profile) : sealed.Profile.seals_fit c ⦃ r => (r = true ↔
    (c.seals ≠ .None → ¬ c.approval) ∧ (c.seals = .Lean → 1 < c.slots.val)) ⦄ := by
  obtain ⟨n, f, m, t, a, s, x, y, z, u⟩ := c
  simp only [sealed.Profile.seals_fit, sealed.Profile.sealed, seals_ne, bind_tc_ok]
  cases u <;> cases z <;> simp
/-- The parties of a batch under its profile. -/
theorem guarded_eq (c : profile.Profile) (U G : U32) : sealed.Profile.guarded c ⟨U, 0#u32, U, panel U 0 (c.f.val + 1), ¬ c.flat⟩ G =
    ok ((Profile.of c).parties U G) := by
  simp only [sealed.Profile.guarded, profile_sealed, bind_tc_ok, Profile.parties]
  by_cases h : c.seals = .None <;> simp [h, Profile.of]
theorem Proof.onSeals : OnSeals := fun c => ⟨spec_of_eq (profile_sealed c) (by simp), fun _ => by simp [sealed.Profile.under, Profile.of]⟩

end Refine.Yedoma
