import SeedEngine.Statement.Slots

/-! # The engine on seeds: packed places modulo `2ⁿ`, a direct simulation, and the test across slots with weights

These claims add to `Statement.Slots`. The simulation of covers is written as one Lagrange sum. For values modulo `2ⁿ` a message
and its cover are reduced modulo `2ⁿ`, which is a map `ρ` from the ring `R` of points onto a ring `R'`, and the simulation reads
only the reduced slots. This file follows `proofs/seed-engine-packed.md`. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common
open scoped Polynomial ENNReal

/-- The value at `z` of the polynomial through the values `v` at the points `x u`, for `u` in `T`. -/
def lagrange {ι R : Type} [CommRing R] (x : ι → R) (T : Finset ι) (v : ι → R) (z : R) : R :=
  ∑ u ∈ T, v u * ∏ u' ∈ T.erase u, (z - x u') * Ring.inverse (x u - x u')

namespace Covering
variable {H R R' σ : Type} [Fintype H] [CommRing R] [Fintype R] [CommRing R'] [Fintype R'] [Fintype σ] (S : Covering H R' σ)

/-- The simulation with no search. The first `n_h - κ` messages under a label are uniform. A later one is a Lagrange sum over the
slots, the corrupt preparers and the earlier senders under this label. -/
def direct (τ : S.Place → S.Label → σ → R') (y : S.Place → S.Label → S.corrupt → R') : Env S.Send fun _ => Option R' where
  σ := S.Log
  start := .pure fun _ _ => none
  answer c s := if s.Open c then
      if #(s.earlier c) < #S.corruptᶜ - Fintype.card σ then (unif R').map fun m => (some m, s.note c m)
      else
        let known (l : H) : R' := if h : l ∈ S.corrupt then y c.p c.g ⟨l, h⟩ else ((s c.p l).map Prod.snd).getD 0
        let m := lagrange (Sum.elim S.slots.a S.pts.x) (univ.disjSum (S.corrupt ∪ s.earlier c)) (Sum.elim (τ c.p c.g) known)
          (S.pts.x c.j)
        .pure (some m, s.note c m)
    else .pure (none, s)

/-- The protocol with points, slots and values of keys in `R`, where each message is reduced by `ρ` before it is sent. -/
def reduced {π : Points H R} (T : Slots π σ) (ρ : R →+* R') (P : S.Place → S.Label → H → R) : Env S.Send fun _ => Option R' where
  σ := (S.Place → S.Label → Finset H → R) × S.Log
  start := (unif _).map (·, fun _ _ => none)
  answer c s := .pure <| if s.2.Open c then
      let m := ρ (P c.p c.g c.j + T.cover univ {B ∈ S.family | Disjoint B S.corrupt} (s.1 c.p c.g) c.j)
      (some m, s.1, s.2.note c m)
    else (none, s)
end Covering

/-- **Covers, with the direct simulation.** Each program gets one distribution from the protocol and from the simulation by
Lagrange sums. -/
def CoversDirect : Prop := ∀ (H R σ : Type) [Fintype H] [CommRing R] [Fintype R] [Fintype σ] (S : Covering H R σ) (f : ℕ), S.Ok f →
  ∀ (P : S.Place → S.Label → H → R) (α : Type) (A : Prog S.Send (fun _ => Option R) α),
    (S.real P).law A = (S.direct (fun p g => S.slots.decode univ (P p g)) fun p g l => P p g l).law A

/-- **Covers modulo `2ⁿ`.** Let `ρ` map `R` onto `R'` and keep points and slots. The reduced messages have the distribution of the
simulation that reads only the reduced slots and the reduced points of corrupt preparers. -/
def CoversReduced : Prop := ∀ (H R R' σ : Type) [Fintype H] [CommRing R] [Fintype R] [CommRing R'] [Fintype R'] [Fintype σ]
  (S : Covering H R' σ) (f : ℕ), S.Ok f → ∀ (π : Points H R) (T : Slots π σ) (ρ : R →+* R'), Surjective ρ →
    (∀ j, ρ (π.x j) = S.pts.x j) → (∀ s, ρ (T.a s) = S.slots.a s) →
    ∀ (P : S.Place → S.Label → H → R) (α : Type) (A : Prog S.Send (fun _ => Option R') α),
      (S.reduced T ρ P).law A = (S.direct (fun p g s => ρ (T.decode univ (P p g) s)) fun p g l => ρ (P p g l)).law A

/-- **A packed place modulo `2ⁿ`.** Under the premises of `Packed` in `R`, the reduced messages decode in `R'` to the reduced
values. -/
def PackedReduced : Prop := ∀ (H R R' σ : Type) [CommRing R] [CommRing R'] [Fintype σ] (π : Points H R) (S : Slots π σ)
  (π' : Points H R') (S' : Slots π' σ) (ρ : R →+* R'), (∀ j, ρ (π.x j) = π'.x j) → (∀ s, ρ (S.a s) = S'.a s) →
  ∀ (f : ℕ) (M : Finset H) (family : Finset (Finset H)) (w : Finset H → R) (y : σ → H → R) (τ : σ → R),
    2 * f + Fintype.card σ ≤ #M → (∀ B ∈ family, B ⊆ M ∧ #B = Fintype.card σ + 1) →
    (∀ s, π.Shares (S.a s) M (2 * f) (y s) (τ s)) →
      S'.decode M (fun j => ρ (∑ s, S.basis s (π.x j) * y s j + S.cover M family w j)) = fun s => ρ (τ s)

/-- **The test across slots, with weights.** Let `p s i` share the error `δ s i` in slot `s` with degree `f ≥ 1`, and let each
value have a uniform weight of its own in a finite local ring. If an error is not zero, the values of a set `T` of `f + 1` holders
fit degree `f - 1` with chance at most `1 / k`. If all errors are zero, they fit for all weights. -/
def SlotWeights : Prop := ∀ (H R σ I : Type) [CommRing R] [IsLocalRing R] [Fintype R] [Fintype σ] [Fintype I] (π : Points H R)
  (S : Slots π σ) (f : ℕ) (T : Finset H) (p : σ → I → H → R) (δ : σ → I → R), 1 ≤ f →
    (∀ s i, π.Shares (S.a s) T f (p s i) (δ s i)) →
    let Fits (χ : σ → I → R) := ∃ g : R[X], g.natDegree ≤ f - 1 ∧
      ∀ j ∈ T, g.eval (π.x j) = ∑ s, (∑ i, χ s i * p s i j) * Ring.inverse (π.x j - S.a s)
    (#T = f + 1 → δ ≠ 0 → mean (unif (σ → I → R)) (fun χ => ind (Fits χ)) ≤ 1 / residues R) ∧ (δ = 0 → ∀ χ, Fits χ)

end SeedEngine
