import Gyre.Async.Proof.Model.BasicStep
import Gyre.Async.Proof.Model.LuckDeal
import Gyre.Async.Proof.Model.WholeProofDeal
/-! # Claims of rule D5, one per coordinate

Rule D5 asks the dealer's proof for x y = z with r (r - 1) = 0 on each coordinate of an opening, and 0 0 = each
coordinate of Com(chunk; opening) less its commitment at position i. `dealClaims`
(Gyre.Async.Statement.Sumcheck.Boxes) has one claim per value of A. This module writes one claim per coordinate, in
the order of bytes A7, each with its own weight w_s. An algebra map from A to A over the scalars K reads a coordinate.
On vectors of N values of a ring R over K, `inAll` puts that coordinate in all places. The counts draw challenges in a
finite field L that acts on A; L is the field K of rule R10. L acts on these vectors when R is L or a ring over L. So
the coordinate claims and the counts at rate 1/|L| hold together, even when L is larger than the scalars.

`coordClaims_fit` shows that the claims meet `ClaimsFit`, so the counts of Gyre.Async.Proof.Model.LuckDeal hold on
`Ctx.withBoxPOn`. `coord_good` shows that the parameters with these claims meet `Good`.

Omissions: the game keeps an opening, each half of Com and a share in one ring A. A chunk therefore has 10,752 claims
at N = 3,584, where the specification has 5,120. This means c may exceed the specification's c. No statement
here covers the counts for rules K6 and M3, the joint view, the specification's plan, or a run. -/

set_option linter.unusedSectionVars false

namespace Gyre.Async.Luck.Deal

open Gyre.Async.Whole

section Coord

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A]
  [DecidableEq P] {N : ℕ}

def Apart (π : Fin N → A →ₐ[K] A) : Prop := ∀ a, (∀ q, π q a = 0) → a = 0

/-- On vectors of `N` values of `R`, this is the `K`-algebra map that reads coordinate `q` and puts it in all places. -/
def inAll (K R : Type) [CommRing K] [CommRing R] [Algebra K R] (q : Fin N) : (Fin N → R) →ₐ[K] (Fin N → R) :=
  (Pi.constAlgHom K (Fin N) R).comp (Pi.evalAlgHom K (fun _ => R) q)

theorem vectors_apart (R : Type) [CommRing R] [Algebra K R] : Apart (inAll (N := N) K R) :=
  fun _ h => funext fun q => congrFun (h q) q

/-- This is the form that applies the coordinate map `τ` to the value of `φ`, on both its linear part and its constant. -/
def coordF (τ : A →ₐ[K] A) (φ : AForm K A Val) : AForm K A Val := (τ.toLinearMap ∘ₗ φ.1, τ φ.2)

theorem evL_coordF (τ : A →ₐ[K] A) (φ : AForm K A Val) (x : Val → A) : evL x (coordF τ φ) = τ (evL x φ) := by
  simp [coordF, evL_apply]

theorem linL_coordF (τ : A →ₐ[K] A) (φ : AForm K A Val) (x : Val → A) : linL x (coordF τ φ) = τ (linL x φ) := rfl

/-- This is the claim `p` read on the coordinate `τ`: each of its three forms passes through `coordF τ`. -/
def onCoord (τ : A →ₐ[K] A) (p : Triple K A Val) : Triple K A Val := (coordF τ p.1, coordF τ p.2.1, coordF τ p.2.2)

variable (c : Ctx K A P) (π : Fin N → A →ₐ[K] A)

/-- This is the claim `p` on each coordinate in turn, for `q` from 0 to `N - 1`, each read by `π q`. -/
def eachCoord (p : Triple K A Val) : List (Triple K A Val) := (List.finRange N).map fun q => onCoord (π q) p

/-- These are the claims of bytes A7 for the dealer's proof at position `i`, one per coordinate and in index order. The
first run takes each chunk `k` in turn, chunk 0 first, and states x = r, y = r - 1, z = 0 on each coordinate of
opening `k`. The second run takes each chunk `k` in turn and states x = y = 0 in two parts. In the first part, z is a
coordinate of `c.b1` applied to the opening, less the first half of the commitment. In the second part, z is a
coordinate of `c.b2` applied to the opening plus share `k`, less the second half of the commitment. A missing
commitment counts as 0. When `prev` is not empty, the list is empty. -/
def coordClaims : DealClaims K A P := fun s i prev =>
    if prev = [] then
      ((List.range s.chunks).flatMap fun k => eachCoord π (projF (.opn k), projF (.opn k) - constF 1, 0)) ++
        (List.range s.chunks).flatMap fun k =>
          eachCoord π (0, 0, (c.b1 ∘ₗ (projF (.opn k) : AForm K A Val).1, -((Ctx.comOf s i k).getD 0).1)) ++
            eachCoord π (0, 0, (c.b2 ∘ₗ (projF (.opn k) : AForm K A Val).1, -((Ctx.comOf s i k).getD 0).2) +
              projF (.share k))
    else []

theorem coordClaims_length (s : Sid P A) (i : ℕ) (prev : List Shape) :
    (coordClaims c π s i prev).length = if prev = [] then 3 * N * s.chunks else 0 := by
  unfold coordClaims
  split_ifs
  · simp [List.length_flatMap, eachCoord]
    ring
  · simp

variable {c π} {s : Sid P A} {i : ℕ} {prev : List Shape}

theorem mem_coordClaims {p : Triple K A Val} (hp : p ∈ dealClaims c s i prev) :
    p ∈ coordClaims c π s i prev ∨ ∀ q, onCoord (π q) p ∈ coordClaims c π s i prev := by
  · refine Or.inr fun q => ?_
    unfold dealClaims at hp
    unfold coordClaims
    have he : ∀ p, onCoord (π q) p ∈ eachCoord π p := fun p => List.mem_map.2 ⟨q, List.mem_finRange q, rfl⟩
    split_ifs at hp ⊢
    · obtain ⟨k, hk, hp⟩ := List.mem_flatMap.1 hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl
      · exact List.mem_append_left _ (List.mem_flatMap.2 ⟨k, hk, he _⟩)
      · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨k, hk, List.mem_append_left _ (he _)⟩)
      · exact List.mem_append_right _ (List.mem_flatMap.2 ⟨k, hk, List.mem_append_right _ (he _)⟩)
    · cases hp

theorem of_coordClaims {p : Triple K A Val} (hp : p ∈ coordClaims c π s i prev) :
    p ∈ dealClaims c s i prev ∨ ∃ q, ∃ p' ∈ dealClaims c s i prev, p = onCoord (π q) p' := by
  · refine Or.inr ?_
    unfold coordClaims at hp
    split_ifs at hp with h0
    · have he : ∀ {p'}, p ∈ eachCoord π p' → p' ∈ dealClaims c s i prev →
          ∃ q, ∃ p' ∈ dealClaims c s i prev, p = onCoord (π q) p' := fun h h' => by
        obtain ⟨q, -, rfl⟩ := List.mem_map.1 h
        exact ⟨q, _, h', rfl⟩
      rcases List.mem_append.1 hp with hp | hp <;> obtain ⟨k, hk, hp⟩ := List.mem_flatMap.1 hp
      · exact he hp (by rw [dealClaims, if_pos h0]; exact List.mem_flatMap.2 ⟨k, hk, by simp⟩)
      · rcases List.mem_append.1 hp with hp | hp <;>
          exact he hp (by rw [dealClaims, if_pos h0]; exact List.mem_flatMap.2 ⟨k, hk, by simp⟩)
    · cases hp

theorem coordClaims_fit (c : Ctx K A P) (h : Apart π) : ClaimsFit c (coordClaims c π) := by
  refine ⟨fun s i prev x hcom hx => claims_of_hold c hcom fun p hp => ?_⟩
  · rcases mem_coordClaims (π := π) hp with hm | hm
    · exact hx p hm
    · refine sub_eq_zero.1 (h _ fun q => ?_)
      have e := hx _ (hm q)
      simp only [onCoord, evL_coordF] at e
      simp only [map_sub, map_mul, e, sub_self]

theorem coord_good {B : BoxP A P} (hG : c.Good) (hI : 2 ≤ c.I.N) (hF : B.Fits c)
    (hlen : ∀ s i prev, (coordClaims c π s i prev).length ≤ 2 ^ B.dealRounds s prev) :
    (c.withBoxPOn B (coordClaims c π)).Good := by
  refine withBoxPOn_good c B hG hI hF hlen (fun s i prev x hc p hp => ?_) fun s i prev x y hxy p hp => ?_
  · rcases of_coordClaims hp with h | ⟨q, p', h, rfl⟩
    · exact claims_hold c hc p h
    · simp only [onCoord, evL_coordF, ← map_mul, claims_hold c hc p' h]
  · rcases of_coordClaims hp with h | ⟨q, p', h, rfl⟩
    · exact claims_dealt c hxy p h
    · obtain ⟨e1, e2, e3⟩ := claims_dealt c hxy p' h
      simp only [onCoord, linL_coordF, e1, e2, e3, and_self]

end Coord

namespace CoordWit

instance : _root_.Fact (Nat.Prime 101) := ⟨by norm_num⟩

end CoordWit

end Gyre.Async.Luck.Deal
