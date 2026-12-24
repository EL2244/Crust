import SeedEngine.Statement.Hidden
import SeedEngine.Statement.Honest

/-! # The engine on a covering

Section 1 of `proofs/seed-engine-coverings.md`. The degree of all wires is `G.f`, which that file calls `d`. Only the members of a family
`𝒰` of sets of `d` holders have a seed. The family *covers* `c` if each set of `c` or fewer holders lies in a member. At all other sets honest
parties read a fixed public stream `z` for the program, and zero for link, check and blinds. Only the sets in `Φ` have a key for covers, and one
anchor among the honest holders serves, as in that file. The rules on programs read the degree `d`. Honest holders in `C⁺` count as corrupt for
all that they know from seeds: the functionality shows their inputs, and no claim hides their private values.

**Not covered.** Parts of a reply that some parties get as a hash, the second family for fixed signers, the step from keys to streams and the
join with a set-up. So no row of `specs/moulin-on-coverings.md` is an instance. `Setup.Realizes` holds for any family of sets. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common

namespace Setting
variable {G : Setting} [G.Chosen] (𝒰 : Finset G.Sets) (z : G.Stream) (Φ : Finset (Finset G.H))

/-- Each set of `c` or fewer holders lies in a member. -/
def IsCovering {H : Type} {d : ℕ} (𝒰 : Finset (SeedEngine.Sets H d)) (c : ℕ) : Prop := ∀ A : Finset H, #A ≤ c → ∃ U ∈ 𝒰, A ⊆ U.1

/-- The streams of members and of the keys in `Φ`, and fixed values at all other sets. -/
def Table.on (t : G.Table) : G.Table := { t with
  src := fun n U => if U ∈ 𝒰 then t.src n U else z
  side := fun n U => if U ∈ 𝒰 then t.side n U else ⟨0, 0, 0, 0, 0, 0, 0⟩
  blind := fun n U => if U ∈ 𝒰 then t.blind n U else 0
  cover := fun r g B => if B ∈ Φ then t.cover r g B else 0 }

/-- The state in which hidden and known streams stand at members only. -/
def Real.onFamily (s : G.Real) : G.Real := { s with hid := s.hid.on 𝒰 z Φ, known := s.known.map fun k P => (k P).on 𝒰 z Φ }

/-- **The engine on a family.** Honest parties run the code of `Statement.Real` on the streams of members. -/
def covered (X : G.Profile) : (c : G.Call) → G.Real → Prog G.Hash (Hash.Ans G) (Call.Ans G c × G.Real) :=
  fun c s => engine X c (s.onFamily 𝒰 z Φ)

/-- The real world with these parties. -/
def realOn (X : G.Profile) : Env G.Call (Call.Ans G) := ⟨(real X).σ, (real X).start, under G.oracle.answer (covered 𝒰 z Φ X)⟩

/-- A part of the simulator: it names the fixed values at sets that are no members, and hands all other calls on. -/
def onMembers : (c : G.Call) → Prog G.Call (Call.Ans G) (Call.Ans G c)
  | .fix k => call (R := Call.Ans G) (.fix fun P => (k P).on 𝒰 z Φ)
  | c => call c

/-- All keys for covers are there. Or all holders prepare, and an anchor of `κ` honest holders has a key in `Φ` with each other holder. Then
`G.family` serves the rules and the simulator only, and may hold all sets of `κ + 1`. -/
def Anchored (X : G.Profile) : Prop := G.family ⊆ Φ ∨ (Φ ⊆ G.family ∧ (∀ B ∈ G.family, #B = Fintype.card G.σ + 1) ∧
  (∀ x y, X.parse x = some y → y.prog.preparers = univ) ∧
  ∃ O : Finset G.H, #O = Fintype.card G.σ ∧ Disjoint O G.corrupt ∧ ∀ j ∉ O, insert j O ∈ Φ)

end Setting
open Setting

/-- **Values come from members alone.** If the pieces of a wire on the fixed stream are zero at the other sets, its value and points sum pieces over members only. -/
def MembersOnly : Prop := ∀ (G : Setting) [G.Chosen] (𝒰 : Finset G.Sets) (z : G.Stream) (Φ : Finset (Finset G.H)) (P : G.Program) (k : Kind G.H G.σ)
  (w : G.Wire k) (t : G.Table) (n : G.Dg) (h : G.Hand) (e : G.Replies), (∀ U ∉ 𝒰, ∀ x, w.piece U z x e = 0) →
  let piece (U : G.Sets) := w.piece U (t.src n U) (P.within U.1 h.vals) e
  let rest := P.wire { w with piece := 0, piece_mem := fun _ _ _ _ => zero_mem _ } none h e
  P.wire w none { h with t := (t.on 𝒰 z Φ).src n } e = ∑ U ∈ 𝒰, piece U + rest ∧
  ∀ j, P.wire w (some j) { h with t := (t.on 𝒰 z Φ).src n } e =
    ∑ U ∈ 𝒰 with j ∉ U.1, piece U * k.pts.phi (k.slot w.slot) U.1 (k.pts.x j) + rest

/-- **Theorem 1 on one family.** If `C⁺` is a member and an anchor is honest, the bound of `Realizes` holds for the engine on the family. -/
def RealizesCovered : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (𝒰 : Finset G.Sets) (z : G.Stream) (Φ : Finset (Finset G.H)), G.plus ∈ 𝒰 →
  ∀ (X : G.Profile) (M : G.Program → G.Matching), X.Ok M → Anchored Φ X →
  ∀ (k link : ℕ), 1 ≤ k → (∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) →
  (link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) →
  ∀ (α : Type) (A : Prog G.Call (Call.Ans G) α) (N : Counts), N.Bound A →
    statDist ((realOn 𝒰 z Φ X).law A) ((ideal X M).law (A.via (onMembers 𝒰 z Φ))) ≤ bound X N k link

/-- **At the sizes of `AtSize`** and the capped counts the distance is under `2⁻¹²⁰`. `MoreRings.CoveredAtSize` has Frazil's rings and two moduli or none. -/
def CoveredAtSize : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (𝒰 : Finset G.Sets) (z : G.Stream) (Φ : Finset (Finset G.H)), G.plus ∈ 𝒰 →
  ∀ (X : G.Profile) (M : G.Program → G.Matching), X.Ok M → Anchored Φ X → ∀ l, G.Sized l → G.Rings l X.used →
  ∀ (α : Type) (A : Prog G.Call (Call.Ans G) α) (N : Counts), N.Bound A → N.Capped X →
    statDist ((realOn 𝒰 z Φ X).law A) ((ideal X M).law (A.via (onMembers 𝒰 z Φ))) < 1 / 2 ^ 120

/-- **The engine on a family hides lasting and private values,** as in `HidesReal`. -/
def HidesCovered : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (𝒰 : Finset G.Sets) (z : G.Stream) (Φ : Finset (Finset G.H)), G.plus ∈ 𝒰 →
  ∀ (X : G.Profile) (M : G.Program → G.Matching), X.Ok M → Anchored Φ X →
  ∀ (k link : ℕ), 1 ≤ k → (∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) →
  (link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) →
  ∀ (α : Type) (A : G.Testing α) (N : Counts), (∀ b, N.Bound (A.via (taking X b))) → A.Careful X M →
    statDist ((realOn 𝒰 z Φ X).law (A.via (taking X false))) ((realOn 𝒰 z Φ X).law (A.via (taking X true))) ≤ 2 * bound X N k link

/-- **An honest batch runs as on all sets.** If the streams that corrupt targets use stand at members only, the batch of `Statement.Honest` has the
distribution that it has in `real`, so the claims there on passing hold. -/
def PassesCovered : Prop := ∀ (G : Setting) [G.Chosen] (𝒰 : Finset G.Sets) (z : G.Stream) (Φ : Finset (Finset G.H)), G.plus ∈ 𝒰 →
  ∀ (X : G.Profile), Anchored Φ X → ∀ p : G.Plan, p.known.on 𝒰 z Φ = p.known → (realOn 𝒰 z Φ X).law (p.run X) = (real X).law (p.run X)

end SeedEngine
