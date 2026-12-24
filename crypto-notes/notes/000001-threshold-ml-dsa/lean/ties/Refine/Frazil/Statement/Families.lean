import Refine.Frazil.Statement.Profile
/-! # Coverings, and arcs among fixed signers

Sections 2 and 3 of specs/moulin-on-coverings.md. The calls on families of the engine are taken as they return here, and
Refine.SeedEngine states them. That the two coverings pass the engine's test and have the stored digests is tested, and not proved. -/
noncomputable section
namespace Refine.Frazil
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open seed_engine.family (Family)

/-! ## The two coverings -/
/-- The lines of the affine plane of order three, with holder 3x + y at (x, y): three holders whose places add up to zero. -/
def lines : List ℕ := (List.range (2 ^ 9)).filter fun U =>
  (members U).card = 3 ∧ (∑ j ∈ members U, j / 3) % 3 = 0 ∧ (∑ j ∈ members U, j % 3) % 3 = 0
/-- x + 1, 2x and -1/x modulo 23, with holder 23 at infinity and holder 24 fixed. -/
def moves : List (ℕ → ℕ) := [fun x => if x < 23 then (x + 1) % 23 else x, fun x => if x < 23 then 2 * x % 23 else x,
  fun x => if x = 0 then 23 else if x < 23 then (-(x : ZMod 23)⁻¹).val else if x = 23 then 0 else x]
def imageOf (g : ℕ → ℕ) (U : ℕ) : ℕ := ∑ j ∈ (members U).image g, 2 ^ j
/-- The images of the eleven base sets under the group that these maps generate. -/
inductive Orbit : ℕ → Prop
  | base U : U ∈ [0x1bf5, 0x1ddb, 0x1e77, 0x1fa7, 0x2edd, 0x3797, 0x3eab, 0x67b3, 0x875f, 0x10014bf, 0x100159f] → Orbit U
  | move g U : g ∈ moves → Orbit U → Orbit (imageOf g U)
def coveringOf (p : Profile) : List ℕ := if p.n.val = 9 then lines else (List.range (2 ^ 25)).filter Orbit
/-- The first 32 bytes of the digest of the covering, as the crate stores them, or nothing on all sets. -/
def familyTag (p : Profile) : List ℕ := if p.seeds = .All then [] else if p.n.val = 9 then nats families.LINES.val else nats families.ORBITS.val
/-- The keys have the terms of the profile and carry these bytes at the start of the digest of their family. -/
def OnFamily (k : seed_engine.keys.Keys) (p : Profile) : Prop := Serves k.terms p ∧
  k.tag.digest.val.length = 2 * (familyTag p).length ∧ (nats k.tag.digest.val).take (familyTag p).length = familyTag p

/-- **Families.** A profile off all sets hands its covering to the engine's test, and the rule for signers is called for sets of T
holders alone. -/
def Families : Prop := ∀ p, Tabled p →
  (p.seeds = .All → families.covering p = .ok none) ∧
  (p.seeds ≠ .All → ∃ s : Slice U32, nats s.val = coveringOf p ∧ families.covering p = Family.covering p.n p.cheaters p.f s) ∧
  (∀ S : U32, families.for_signers p S = if Serving p S.val then Family.for_signers p.n p.cheaters p.f S else .ok none) ∧
  ∀ k, Profile.fits_keys p k ⦃ r => (r = true ↔ OnFamily k p) ⦄

/-! ## Arcs among signers and helpers -/
/-- **Arcs with fixed signers,** for numbers under 2^32. A panel has T_a members, of which more than f sign. -/
def Circles : Prop := Words64 → ∀ p, Tabled p → Serving p p.signers.val → ∀ a b c : Usize, a.val < 2 ^ 32 → b.val < 2 ^ 32 → c.val < 2 ^ 32 →
  Profile.arc p a b ⦃ r => r.val = arc p a.val b.val ⦄ ∧
  Profile.garblers p a b ⦃ r => r.val = signedGarblers p a.val b.val ⦄ ∧ Profile.row_panel p a b ⦃ r => r.val = signedRows p a.val b.val ⦄ ∧
  (members (signedGarblers p a.val b.val)).card = late p + 1 ∧ signedRows p a.val b.val = p.signers.val ∧
  (a.val < 2 → Profile.panel p a b c ⦃ r => r.val = signedPanel p a.val b.val c.val ⦄ ∧
    (members (signedPanel p a.val b.val c.val)).card = panelSize p a.val ∧
    p.cheaters.val < (members (signedPanel p a.val b.val c.val &&& p.signers.val)).card ∧
    Profile.piece p a b ⦃ x y => x.val = cut p (places a.val) b.val ∧ y.val = cut p (places a.val) (b.val + 1) ⦄)

/-- **No signers named.** A row for fixed signers that names none has empty panels and no garblers. -/
def Unnamed : Prop := Words64 → ∀ p, Tabled p → Fixed p → p.signers.val = 0 → ∀ a b c : Usize, a.val < 2 ^ 32 → b.val < 2 ^ 32 → c.val < 2 ^ 32 →
  Profile.panel p a b c ⦃ r => r.val = 0 ⦄ ∧ Profile.garblers p a b ⦃ r => r.val = 0 ⦄ ∧ Profile.row_panel p a b ⦃ r => r.val = 0 ⦄

/-- Rows of each new kind exist: one that folds on slots with all sets, one on a covering, and one with fixed signers that it serves. -/
def RowsMet : Prop := (∃ p, Loose p ∧ p.seeds = .All ∧ Spreads p) ∧ (∃ p, Loose p ∧ p.seeds = .Covering) ∧
  ∃ p, Tabled p ∧ Serving p p.signers.val

end Refine.Frazil
