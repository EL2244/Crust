import Refine.SeedEngine.Statement.Bundle
import Refine.SeedEngine.Statement.Draw
/-! # Keys on a family under a plan

Section 1 of specs/moulin-on-coverings.md. -/
noncomputable section
namespace Refine.SeedEngine.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Finset _root_.SeedEngine Classical
open seed_engine.program hiding Ring Unit
open Common (Bytes)

/-- **serves** accepts keys with no seal if they have the terms of the plan, on a covering just if the plan is marked as covered, never on a family
for signers, and never under guards. Guarding.Serves speaks of all keys. -/
def ServesKeys : Prop := ∀ (P : Plan) on k, FitBy on k → covering.Plan.serves P k ⦃ r =>
  (r = true ↔ P.terms = k.terms ∧ P.covered = on.isSome ∧ (∀ F ∈ on, F.signers.val = 0) ∧ P.seals = none) ⦄
/-- **On a family whose members have the size of the degree, the sums of draw are the points of the model,** on pieces that are zero
outside the members. -/
def PointedOn : Prop := ∀ F (k : keys.Keys) (rid : Bytes) (G : Region) (seed : ℕ → Bytes), FitOn F k →
  (∀ V ∈ nats F.sets.val, (members V).card = k.terms.f.val) → keyList k.seeds = (nats k.sets.val).map seed →
  ∀ (R : Type) [CommRing R] (π : Points (Fin k.terms.n.val) R) (x : ℕ → R), (∀ j, π.x j = x j) → ∀ (a : R) (piece : Bytes → R)
    (j : Fin k.terms.n.val), j.val = k.me.val →
    overSets k rid G (fun U κ => phi x a U j * piece κ) = π.point (f := k.terms.f.val) a (fun U =>
      let V := ∑ l ∈ U.1, 2 ^ l.val
      if V ∈ nats F.sets.val ∧ InFamily G.family V then piece (kappa (seed V) G.stream (bytes k.«name».val) V rid) else 0) j
/-- **The covers are those of the model** on a family too, over the sets that have keys there. -/
def CoversJoinedOn : Prop := ∀ on k, FitBy on k → ∀ (R : Type) [CommRing R] (π : Points (Fin k.terms.n.val) R)
  (S : Slots π (Fin k.terms.slots.val)) (x a v : ℕ → R) (w : Finset (Fin k.terms.n.val) → R) (j : Fin k.terms.n.val),
    (∀ j, π.x j = x j) → (∀ s, S.a s = a s) → j.val = k.me.val →
    (∀ b < k.crews.val.length, w (among _ (nats k.crews.val)[b]!) = v b) →
    ∑ b ∈ range k.crews.val.length, v b * coverWord k.terms.n.val k.terms.slots.val x a (nats k.crews.val)[b]! k.me.val =
      S.cover univ ((Kin.crewsOn k.terms on).map (among _)).toFinset w j

end Refine.SeedEngine.Batch
