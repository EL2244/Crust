import SeedEngine.Statement.Points
import Common.Tools.Law
import Common.Tools.Mean

/-! # The engine on seeds: slots as transport

With `M ≥ 2f + κ` preparers, one message carries values for `κ` slots. Each wire keeps degree `f` and stands in one slot. A
preparer sends a point of one polynomial of degree under `M`, whose values on the slots are the replies, plus a *cover*. Covers
come from keys of sets of `κ + 1` preparers, vanish on all slots, and read the digest of the view as pads do. Here `H` is the
type of preparers. This file follows `proofs/seed-engine-packed.md`. A label stands for one view, so it fixes the polynomial, and the
step from digests to views is not in these claims. All claims here are in one ring. `Statement.Spare` adds the reduction modulo
`2ⁿ`, a simulation by Lagrange sums, and the weights of the test across slots. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common
open scoped Polynomial ENNReal

/-- Slots with unit differences, apart from all points. -/
structure Slots {H R : Type} [CommRing R] (π : Points H R) (σ : Type) where
  a : σ → R
  slot : ∀ s, π.Slot (a s)
  apart : ∀ s t, s ≠ t → IsUnit (a s - a t)

namespace Slots
variable {H R σ : Type} [CommRing R] [Fintype σ] {π : Points H R} (S : Slots π σ)

/-- `I_s(z)`, of degree `κ - 1`, with the value 1 at slot `s` and zeros at the other slots. -/
def basis (s : σ) (z : R) : R := ∏ t ∈ univ.erase s, (z - S.a t) * Ring.inverse (S.a s - S.a t)

/-- `z_B` at the point of `j`, among the preparers `M`. -/
def word (M B : Finset H) (j : H) : R := (∏ s, (π.x j - S.a s)) * ∏ l ∈ M \ B, (π.x j - π.x l)

/-- The cover of `j`, from a value `w B` for each set `B` of a family. -/
def cover (M : Finset H) (family : Finset (Finset H)) (w : Finset H → R) (j : H) : R :=
  ∑ B ∈ family with j ∈ B, w B * S.word M B j

/-- The value at slot `s` of the polynomial of degree under `#M` through the messages `m`. -/
def decode (M : Finset H) (m : H → R) (s : σ) : R := ∑ j ∈ M, π.weight (S.a s) M j * m j
end Slots

/-- **A packed place.** Let `y s` share `τ s` in slot `s` with degree `2f`, where `y s j` joins the forms less the masks of that slot
on a basis. With `2f + κ ≤ M`, the messages `Σ_s I_s(x_j) y_s(j)` plus covers from sets of `κ + 1` preparers decode to `τ`. -/
def Packed : Prop := ∀ (H R σ : Type) [CommRing R] [Fintype σ] (π : Points H R) (S : Slots π σ) (f : ℕ) (M : Finset H)
  (family : Finset (Finset H)) (w : Finset H → R) (y : σ → H → R) (τ : σ → R), 2 * f + Fintype.card σ ≤ #M →
  (∀ B ∈ family, B ⊆ M ∧ #B = Fintype.card σ + 1) → (∀ s, π.Shares (S.a s) M (2 * f) (y s) (τ s)) →
    S.decode M (fun j => ∑ s, S.basis s (π.x j) * y s j + S.cover M family w j) = τ

/-- **Coordinates.** On a basis of the points over the values, the joined element gives back each of its values. -/
def Coordinates : Prop := ∀ (V R B : Type) [CommRing V] [CommRing R] [Algebra V R] [Fintype B] (θ : Module.Basis B V R)
  (τ : B → V) (b : B), θ.repr (∑ c, θ c * algebraMap V R (τ c)) b = τ b

/-- Packed places among the preparers `H`, with labels, the corrupt preparers, and the family of sets that have keys. -/
structure Covering (H R σ : Type) [CommRing R] where
  Place : Type
  Label : Type
  [places : Fintype Place] [labels : Fintype Label]
  pts : Points H R
  slots : Slots pts σ
  corrupt : Finset H
  family : Finset (Finset H)

attribute [instance] Covering.places Covering.labels

namespace Covering
variable {H R σ : Type} [Fintype H] [CommRing R] [Fintype R] [Fintype σ] (S : Covering H R σ)

/-- At most `f` are corrupt, `1 ≤ κ ≤ min(M - 2f, f + 1)`, each set has `κ + 1` members, and an *anchor* `O` of `κ` honest
preparers has a key with each other preparer. -/
def Ok (f : ℕ) : Prop := #S.corrupt ≤ f ∧ 1 ≤ Fintype.card σ ∧ 2 * f + Fintype.card σ ≤ Fintype.card H ∧
  Fintype.card σ ≤ f + 1 ∧ (∀ B ∈ S.family, #B = Fintype.card σ + 1) ∧
  ∃ O : Finset H, #O = Fintype.card σ ∧ Disjoint O S.corrupt ∧ ∀ j ∉ O, insert j O ∈ S.family

/-- Preparer `j` sends at `p` under the label `g`. -/
structure Send where
  p : S.Place
  j : H
  g : S.Label

/-- For each place and preparer the label and the message, once it has sent. -/
abbrev Log := S.Place → H → Option (S.Label × R)

variable {S}

/-- An honest preparer that has not sent. -/
def Log.Open (s : S.Log) (c : S.Send) : Prop := c.j ∉ S.corrupt ∧ s c.p c.j = none

/-- The preparers that have sent at this place under this label. -/
def Log.earlier (s : S.Log) (c : S.Send) : Finset H := {l | ∃ m, s c.p l = some (c.g, m)}

/-- The log after a message. -/
def Log.note (s : S.Log) (c : S.Send) (m : R) : S.Log := update s c.p (update (s c.p) c.j (some (c.g, m)))

variable (S)

/-- The protocol. A view fixes the points `P p g` of a polynomial of degree under `M`, and the sender adds its cover. Keys with a
corrupt member are known, and their part of the covers counts in `P`. -/
def real (P : S.Place → S.Label → H → R) : Env S.Send fun _ => Option R where
  σ := (S.Place → S.Label → Finset H → R) × S.Log
  start := (unif _).map (·, fun _ _ => none)
  answer c s := .pure <| if s.2.Open c then
      let m := P c.p c.g c.j + S.slots.cover univ {B ∈ S.family | Disjoint B S.corrupt} (s.1 c.p c.g) c.j
      (some m, s.1, s.2.note c m)
    else (none, s)

/-- The simulation, from the slots `τ` and the points `y` of corrupt preparers alone. The first `n_h - κ` messages under a label
are uniform. A later one is the point of the polynomial of degree under `M` with these slots, points and earlier messages. -/
def ideal (τ : S.Place → S.Label → σ → R) (y : S.Place → S.Label → S.corrupt → R) : Env S.Send fun _ => Option R where
  σ := S.Log
  start := .pure fun _ _ => none
  answer c s := if s.Open c then
      if #(s.earlier c) < #S.corruptᶜ - Fintype.card σ then (unif R).map fun m => (some m, s.note c m)
      else
        let m := (Classical.epsilon fun m : H → R => S.slots.decode univ m = τ c.p c.g ∧ (∀ l : S.corrupt, m l = y c.p c.g l) ∧
          ∀ l z, s c.p l = some (c.g, z) → m l = z) c.j
        .pure (some m, s.note c m)
    else .pure (none, s)
end Covering

/-- **Covers** (Lemma 1 (a) and (b) on spare parties). Each program gets one distribution from the protocol and from the
simulation. -/
def Covers : Prop := ∀ (H R σ : Type) [Fintype H] [CommRing R] [Fintype R] [Fintype σ] (S : Covering H R σ) (f : ℕ), S.Ok f →
  ∀ (P : S.Place → S.Label → H → R) (α : Type) (A : Prog S.Send (fun _ => Option R) α),
    (S.real P).law A = (S.ideal (fun p g => S.slots.decode univ (P p g)) fun p g l => P p g l).law A

/-- **One label at most** (Lemma 1 (c)). Two disjoint sets of honest preparers do not both exceed `n_h - κ` members. -/
def OneLabel : Prop := ∀ (H R σ : Type) [Fintype H] [CommRing R] [Fintype σ] (S : Covering H R σ) (f : ℕ), S.Ok f →
  ∀ A B : Finset H, Disjoint A B → Disjoint A S.corrupt → Disjoint B S.corrupt →
    #A ≤ #S.corruptᶜ - Fintype.card σ ∨ #B ≤ #S.corruptᶜ - Fintype.card σ

/-- **Anchors exist by counting.** Cut some holders into `n` groups. A set that misses at most `m` holders meets a group in `κ`
members if the groups hold more than `m + n (κ - 1)` holders. -/
def Anchors : Prop := ∀ (H : Type) [Fintype H] (n κ m : ℕ) (G A : Finset H) (group : H → Fin n), #Aᶜ ≤ m →
  m + n * (κ - 1) < #G → ∃ O : Finset H, #O = κ ∧ O ⊆ A ∩ G ∧ ∃ i, ∀ j ∈ O, group j = i

/-- **A test by points across slots.** Let `p s` share `δ s` in slot `s` with degree `f ≥ 1`. If the values
`Σ_s p_s(j) / (x_j - a_s)` of a set `T` of `f + 1` holders lie on a polynomial of degree under `f`, then
`Σ_s δ_s / ∏_j (a_s - x_j) = 0`. If all `δ s` are zero, they do lie on one. -/
def SlotTest : Prop := ∀ (H R σ : Type) [CommRing R] [Fintype σ] (π : Points H R) (S : Slots π σ) (f : ℕ) (T : Finset H)
  (p : σ → H → R) (δ : σ → R), 1 ≤ f → (∀ s, π.Shares (S.a s) T f (p s) (δ s)) →
    let Fits := ∃ g : R[X], g.natDegree ≤ f - 1 ∧ ∀ j ∈ T, g.eval (π.x j) = ∑ s, p s j * Ring.inverse (π.x j - S.a s)
    (#T = f + 1 → Fits → ∑ s, δ s * ∏ j ∈ T, Ring.inverse (S.a s - π.x j) = 0) ∧ (δ = 0 → Fits)

end SeedEngine
