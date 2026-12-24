import LowerBounds.Rounds.Statement.Search
import LowerBounds.Copies.Statement.Paths
/-! # An honest process asks the point of each signature on a path

This is the omitted query of `LowerBounds.Rounds`, carried to certificate paths. The challenge hash is a random oracle `H` on points
`(μ, w₁)`, drawn whole. The digest `μ` of a key and a string is a fixed function. A run is one query tree, with all coins
fixed, and it ends when the attacker holds a signature under some key of a path. A query is tagged `none` if an honest
process makes it, and a secure computation of `H` in which an honest process takes part counts as one. A query of the
attacker is tagged with what the attacker then takes the point for: the signer's key, and the fields if the string is a
certificate. The verifier reads no answers on status. -/
noncomputable section
namespace LowerBounds.Copies
open Classical Finset LowerBounds.Oracle LowerBounds.Rounds

/-- Paths of signatures in a format of Fiat and Shamir, such as `LowerBounds.Rounds.stockFin` for ML-DSA. -/
structure PathFormat (Fld K Str M W Y C Z : Type) where
  fmt : K → Format W Y C Z
  digest : K → Str → M
  signed : Fld → K → Str
  tests : List Fld → Prop

/-- What the attacker holds at the end. The signature `sig` is on `string`, under the last key of the path `above`. If that key may
issue a certificate, `plan` names fields for it and for certificates below it. Honest parties approved the listed messages. -/
structure InHand (Fld K Str Sig : Type) where
  anchor : K
  above : List (Cert Fld K Sig Unit)
  string : Str
  sig : Sig
  plan : Option (Fld × List Fld)
  approved : List Str

variable {Fld K Str M W Y C Z O R Sig : Type}
/-- The key under which the held signature stands, with the fields of its certificate if there is a plan. -/
def InHand.known (o : InHand Fld K Str Sig) : K × Option Fld := (lastKey o.anchor o.above, o.plan.map Prod.fst)
/-- The fields of the certificates that the plan names. -/
def InHand.planned (o : InHand Fld K Str Sig) : List Fld := o.plan.elim [] fun p => p.1 :: p.2

/-- The run in which the attacker follows its code for `t` queries. At the point `(μ, w₁)` of its next query, and at each repeat,
it feeds its code the value at `(alt κ, w₁)`, where `κ` is the tag of that query. -/
def reroute {L : Type} (H : M × W → Y) (alt : L → M) : ℕ → Tree (Option L) (M × W) Y O → O
  | _, .ret o => o
  | t, .ask none x k => reroute H alt t (k (H x))
  | 0, .ask (some κ) x k => pinned (· = none) H x (H (alt κ, x.2)) (k (H (alt κ, x.2)))
  | t + 1, .ask (some _) x k => reroute H alt t (k (H x))

namespace PathFormat
variable (S : PathFormat Fld K Str M W Y C Z)

/-- Path validation under the oracle `H`. -/
def paths (H : M × W → Y) : Validation Fld K Str (Y × Z) Unit :=
  ⟨fun k s σ => (S.fmt k).Valid (fun w => H (S.digest k s, w)) (some σ), S.signed, S.tests, fun _ _ _ => True,
    fun k x => S.signed x k, fun _ _ _ => (), fun _ _ _ _ => trivial⟩

/-- A forger's own material, made from its coin `r`: keys under which it signs, and a message. -/
structure Own (R : Type) where
  key : R → ℕ → K
  sign : R → (M × W → Y) → ℕ → Str → Y × Z
  valid : ∀ r H j s, (S.paths H).verify (key r j) s (sign r H j s)
  message : R → Str

/-- The fields of `above` and of the plan pass all tests, and each certificate of `above` verifies and appears once. -/
def Ready (H : M × W → Y) (o : InHand Fld K Str (Y × Z)) : Prop :=
  S.tests (o.above.map (·.fields) ++ o.planned) ∧ (o.above.map fun c => (c.fields, c.key)).Nodup ∧
    ∀ p ∈ issued o.anchor o.above, (S.paths H).verify p.1 (S.signed p.2.fields p.2.key) p.2.sig

/-- The held signature verifies at a point that no honest process asked. The attacker asked it, and knew key and fields when
it first did. No certificate above has the same digest. -/
def Omitted (P : Tree (Option (K × Option Fld)) (M × W) Y (InHand Fld K Str (Y × Z))) (H : M × W → Y) : Prop :=
  let o := P.run H
  let μ := S.digest o.known.1 o.string
  ∃ w, (S.fmt o.known.1).Lands (fun w => H (μ, w)) (some o.sig) w ∧ S.Ready H o ∧ ((μ, w), none) ∉ P.tr H ∧
    (P.tr H).find? (·.1 = (μ, w)) = some ((μ, w), some o.known) ∧
    ∀ p ∈ issued o.anchor o.above, S.digest p.1 (S.signed p.2.fields p.2.key) ≠ μ

namespace Own
variable {S} (A : S.Own R)

/-- The digest that the forger puts in place: that of a twin with its own first key, or that of its message. -/
def alt (r : R) : K × Option Fld → M
  | (k, some x) => S.digest k (S.signed x (A.key r 0))
  | (k, none) => S.digest k (A.message r)

/-- The forger's path and its signature on its message. With a plan it issues the twins and signs under its last key. -/
def forged (r : R) (H : M × W → Y) (o : InHand Fld K Str (Y × Z)) : List (Cert Fld K (Y × Z) Unit) × Y × Z :=
  match o.plan with
  | some (x, lower) =>
    (Chooser.twins ⟨A.key r, A.sign r H, A.valid r H⟩ o.above ⟨x, o.anchor, o.sig, ()⟩
      (lower.map fun x => ⟨x, o.anchor, o.sig, ()⟩) o.sig, A.sign r H lower.length (A.message r))
  | none => (o.above, o.sig)

/-- The forger with guess `t` wins: its message passes on a path under the anchor, and nobody approved it. -/
def Wins (P : Tree (Option (K × Option Fld)) (M × W) Y (InHand Fld K Str (Y × Z))) (t : ℕ) (z : R × (M × W → Y)) : Prop :=
  let o := reroute z.2 (A.alt z.1) t P
  let f := A.forged z.1 z.2 o
  (S.paths z.2).Passes o.anchor f.1 ∧ (S.paths z.2).verify (lastKey o.anchor f.1) (A.message z.1) f.2 ∧
    A.message z.1 ∉ o.approved

/-- The forger's material is fresh: no digest, message or key has a chance above `δ`, and its first `n + 1` keys differ. -/
structure Fresh [Fintype R] (δ : ℝ) (n : ℕ) : Prop where
  digest : ∀ κ μ, pr (A.alt · κ = μ) ≤ δ
  message : ∀ s, pr (A.message · = s) ≤ δ
  key : ∀ j k, pr (A.key · j = k) ≤ δ
  distinct : ∀ r, Set.InjOn (A.key r) (Set.Iic n)
end Own
end PathFormat

/-- **An honest process asks the point.** Let the attacker make at most `q` queries, let the run make at most `Q` and approve at
most `Q` messages, and let at most `n` certificates stand above the signature and `n` below its own. The chance that no honest
process asks the point is at most the sum of the `q` forgers' chances and `(2 Q + n (n + 2)) δ`. So if no unapproved message
passes with a chance above `ε`, an honest process asks the point but for `q ε` and that term. -/
def HonestAsks : Prop :=
  ∀ (Fld K Str M W Y C Z R : Type) [Fintype M] [Fintype W] [Fintype Y] [Nonempty Y] [Fintype R] [Nonempty R]
    (S : PathFormat Fld K Str M W Y C Z) (A : S.Own R) (P : Tree (Option (K × Option Fld)) (M × W) Y (InHand Fld K Str (Y × Z)))
    (q Q n : ℕ) (δ : ℝ), A.Fresh δ n → (∀ H, (P.tr H).countP (·.2 ≠ none) ≤ q) →
    (∀ H, (P.tr H).length ≤ Q ∧ (P.run H).approved.length ≤ Q ∧ (P.run H).above.length ≤ n ∧
      (P.run H).planned.length ≤ n + 1) →
    pr (S.Omitted P) ≤ ∑ t ∈ range q, pr (A.Wins P t) + (2 * Q + n * (n + 2)) * δ
end LowerBounds.Copies
