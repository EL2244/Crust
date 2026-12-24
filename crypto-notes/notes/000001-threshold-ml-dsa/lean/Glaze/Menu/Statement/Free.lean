import Common.Dist
import Glaze.Samples.Statement

/-!
# Free places

The step of Lemma E1 of proofs/glaze-menu.md that is new. A prover commits to a value `w` modulo `p` by
`cm = u + ce · w` modulo `Q₂ = p · ce`, where the *mask* `u` is `[os] + er`, and it sends the top bits of `cm`. At a *free* place
it writes `u = ce · w' + x` with `0 ≤ x < ce` and takes `w = -w'`. At each other place it picks `w`.

The model starts after the hop on module-LWE: each mask is uniform, given all that came before it. There are three claims.
* `StepClaim` lets each place follow the whole past, values among it. It says that a free value is drawn fresh, apart from
  the number `cm` of its place. Later numbers `cm` may then depend on it, through the choice of their places.
* `UntilClaim` lets places follow all that shows, later free values among it. It says that one free value is independent
  of all that shows, as long as no message reads this value or a pick that may hold it.
* `FreeClaim` fixes `n` places ahead, and says that the free values are independent of all numbers `cm`. A value `ω` holds
  digits, long keys, hints, labels, lists of verifiers and all other draws, and it is independent of the masks. A picked
  value may read `ω` and all earlier masks. A *view* is any function of `ω` and the numbers `cm`. Samples, counters and the
  numbers `ky*` are such functions by Lemma X3 of proofs/glaze-lasting-samples.md. Picked values, tags, differences, claims and all other messages that read a
  value are no part of a view. This claim is false if places or `ω` follow such a message.

Not in Lean: the hop, that counters and `ky*` read no value, Lemmas X2 and X3, and any join with Lemmas X4 to X7, which `Glaze.Samples` holds.
-/

noncomputable section

namespace Glaze.Menu

open Common

section
variable {Q₂ n : ℕ} (p ce : Fin n → ℕ) (free : Fin n → Bool)

/-- A rule that picks values from masks. -/
abbrev Picks (Q₂ : ℕ) (p : Fin n → ℕ) : Type := (k : Fin n) → (Fin n → ZMod Q₂) → ZMod (p k)

/-- The rule reads earlier masks only. -/
def Earlier (σ : Picks Q₂ p) : Prop := ∀ k u u', (∀ i < k, u i = u' i) → σ k u = σ k u'

/-- The value at place `k`: less the quotient of the mask by `ce` at a free place, and else the pick. -/
def value (σ : Picks Q₂ p) (u : Fin n → ZMod Q₂) (k : Fin n) : ZMod (p k) :=
  if free k then -((u k).val / ce k : ℕ) else σ k u

/-- The number `cm` in `[0, Q₂)`, by one formula at all places. -/
def cm (σ : Picks Q₂ p) (u : Fin n → ZMod Q₂) (k : Fin n) : ℤ :=
  (u k + ce k * (value p ce free σ u k).val : ZMod Q₂).val

/-- The values at the free places. -/
abbrev FreeValues : Type := (k : {k // free k}) → ZMod (p k)

end

/-- **Lemma E1, on places fixed ahead.** Let `p k · ce k = Q₂` at each place.
(a) At a free place `cm` is the remainder `x` of the mask by `ce`.
(b) The free values and the view have the distribution on the right: the free values are uniform and drawn apart from all
else, `cm` is uniform below `ce` at a free place and below `Q₂` at each other, and all these are independent. -/
def FreeClaim : Prop :=
  ∀ (Q₂ n : ℕ) [NeZero Q₂] (p ce : Fin n → ℕ) [∀ k, NeZero (p k)] (free : Fin n → Bool), (∀ k, p k * ce k = Q₂) →
    (∀ (σ : Picks Q₂ p) u k, free k → cm p ce free σ u k = ((u k).val % ce k : ℕ)) ∧
    ∀ (Ω V : Type) (side : PMF Ω) (σ : Ω → Picks Q₂ p) (view : Ω → (Fin n → ℤ) → V), (∀ ω, Earlier p (σ ω)) →
      (do
        let ω ← side
        let u ← unif (Fin n → ZMod Q₂)
        pure ((fun k => value p ce free (σ ω) u k : FreeValues p free), view ω (cm p ce free (σ ω) u))) =
      (do
        let w ← unif (FreeValues p free)
        let ω ← side
        let c ← each n fun k => interval 0 ((if free k then ce k else Q₂) - 1)
        pure (w, view ω c) : PMF (FreeValues p free × V))

/-- One place: its modulus, its `ce`, and the picked value, or `none` at a free place. -/
structure Place where
  p : ℕ
  ce : ℕ
  pick : Option (ZMod p)

/-- The value at a place with the mask `u`. -/
def Place.value {Q₂ : ℕ} (π : Place) (u : ZMod Q₂) : ZMod π.p := π.pick.getD (-(u.val / π.ce : ℕ))

/-- The number `cm` at a place with the mask `u`. -/
def Place.cm {Q₂ : ℕ} (π : Place) (u : ZMod Q₂) : ℤ := (u + π.ce * (π.value u).val : ZMod Q₂).val

/-- The value and `cm` from a uniform mask. -/
def Place.real (Q₂ : ℕ) [NeZero Q₂] (π : Place) : PMF (ℤ × ℤ) := do
  let u ← unif (ZMod Q₂)
  pure ((π.value u).val, π.cm u)

/-- The value and `cm` with no mask. -/
def Place.ideal (Q₂ : ℕ) (π : Place) : PMF (ℤ × ℤ) :=
  match π.pick with
  | none => do pure (← interval 0 (π.p - 1), ← interval 0 (π.ce - 1))
  | some w => do pure (w.val, ← interval 0 (Q₂ - 1))

/-- A run of `n` places. The state holds the past and names the next place. It then takes the value and `cm`, and may draw. -/
def run {S : Type} (place : S → Place) (next : S → ℤ × ℤ → PMF S) (draw : Place → PMF (ℤ × ℤ)) : ℕ → S → PMF S
  | 0, s => pure s
  | n + 1, s => do run place next draw n (← next s (← draw (place s)))

/-- **Lemma E1, place by place.** Let `p · ce = Q₂` at each place. Then a run on masks has the distribution of a run in which
a free value and its `cm` are drawn apart, uniform below `p` and below `ce`, and each other `cm` is uniform below `Q₂`. -/
def StepClaim : Prop :=
  ∀ (Q₂ : ℕ) [NeZero Q₂] (S : Type) (place : S → Place) (next : S → ℤ × ℤ → PMF S),
    (∀ s, (place s).p * (place s).ce = Q₂) →
    ∀ n s, run place next (Place.real Q₂) n s = run place next (Place.ideal Q₂) n s

/-- **Lemma E1, while no message reads the value or a pick.** Split the state into a part in `S` that shows and a part in `H` that is kept.
Start with a free place `π`, of which the shown part takes `cm` alone. Of later places it takes each `cm` and each free value,
and no picked value. It fixes `ce`, so `p`, and whether the next place is free, while a pick may read both parts. Then the
value at `π` is uniform and independent of the shown part after `n` more places. -/
def UntilClaim : Prop :=
  ∀ (Q₂ : ℕ) [NeZero Q₂] (S H : Type) (place : S × H → Place) (first : S → ℤ → PMF S) (shown : S → Option ℤ × ℤ → PMF S)
    (kept : S × H → ℤ × ℤ → H)
    (π : Place) (x : S × H) (n : ℕ), π.p * π.ce = Q₂ → π.pick = none → (∀ x, (place x).p * (place x).ce = Q₂) →
    (∀ s h h', (place (s, h)).ce = (place (s, h')).ce ∧ (place (s, h)).pick.isNone = (place (s, h')).pick.isNone) →
    let next := fun (x : S × H) (d : ℤ × ℤ) =>
      (·, kept x d) <$> shown x.1 (if (place x).pick.isNone then some d.1 else none, d.2)
    let after := fun d : ℤ × ℤ => Prod.fst <$> (((·, kept x d) <$> first x.1 d.2) >>= run place next (Place.real Q₂) n)
    (do let d ← π.real Q₂; pure (d.1, ← after d)) =
      (do let w ← interval 0 (π.p - 1); let d ← π.real Q₂; pure (w, ← after d) : PMF (ℤ × S))

/-- The samples at `π`, which drop `cut` bits of `cm`, fit `b` bits, and some sample needs them all. -/
def Place.Bits (Q₂ : ℕ) (π : Place) (cut b : ℕ) : Prop :=
  (∀ u : ZMod Q₂, π.cm u / 2 ^ cut < 2 ^ b) ∧ ∃ u : ZMod Q₂, 2 ^ (b - 1) ≤ π.cm u / 2 ^ cut

/-- **The lengths.** Take the prime `P` of 44 bits, `Q = 2^132 - 10239` and `Q₂ = P Q`. A sample drops 117 bits of `cm` at `P`,
where `ce = Q`, and 28 at `Q`, where `ce = P`. A free sample has 15 and 16 bits, in place of 59 and 148. -/
def FreeLengths : Prop :=
  let P := Samples.P
  let Q := Samples.Q
  Place.Bits (P * Q) ⟨P, Q, none⟩ 117 15 ∧ Place.Bits (P * Q) ⟨Q, P, none⟩ 28 16 ∧
  (∀ w, Place.Bits (P * Q) ⟨P, Q, some w⟩ 117 59) ∧ ∀ w, Place.Bits (P * Q) ⟨Q, P, some w⟩ 28 148

end Glaze.Menu

end
