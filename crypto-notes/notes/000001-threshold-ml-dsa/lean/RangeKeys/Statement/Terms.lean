import RangeKeys.Statement.Claims
/-! # Range keys: a card binds its terms

The terms say for which heights or dates a key counts. An honest party vouches for the terms that its application gives.
A card that passes names a key and terms for which each of its honest signers vouched, and it has such a signer. -/
noncomputable section
namespace RangeKeys
open Common ShortLived Finset
variable {G : Setting}

/-- The card passes, and an honest signer of it did not vouch for its string. The list of signatures may be empty. -/
def Ending.Unvouched (e : Ending G) : Prop :=
  e.ok ∧ ∃ i, e.f.who i ∉ G.C ∧ (e.f.who i, G.str e.f.pk e.f.terms) ∉ e.s.vouched
/-- A forged signature or a forged card. -/
def Ending.Broken (e : Ending G) : Prop := e.Forged ∨ e.Unvouched
/-- The string of a vouch names its terms. -/
def Setting.Termed (G : Setting) : Prop := ∀ pk terms pk' terms', G.str pk terms = G.str pk' terms' → terms = terms'
/-- **The terms are bound.** A string joins the vouches of a party only by a request to vouch with its terms. A forged card
costs the identity keys alone, and the bound of `Unforgeable` covers forged cards and forged signatures together. A string
of the form prefix, key, terms names its terms. -/
def Binds : Prop :=
  (∀ G : Setting, G.Termed → ∀ a (x : Move G) (s : State G), Leaves (fun r => ∀ l pk terms, (l, G.str pk terms) ∈ r.2.vouched →
    (l, G.str pk terms) ∈ s.vouched ∨ ∃ κ ops, x = .ask κ l (.vouch ops terms)) (host a x s)) ∧
  (∀ (G : Setting) E w, G.Fit E w → ∀ 𝒜 : Adversary G,
    chance 𝒜 Ending.Unvouched ≤ ∑ i ∈ G.Cᶜ, G.Γ.euf World.rom.env (toEuf 𝒜 i) ∧
    ∀ W eS μ, G.signer.Fit W eS μ → ∀ n m (v : Rules), Asks 𝒜 n m → v.Bounds Move.isHash 𝒜 →
      chance 𝒜 Ending.Broken ≤ bound E 𝒜 W eS μ w n m v) ∧
  ∀ (G : Setting) (pre : Bytes), (G.str = fun pk terms => pre ++ pk.encode ++ terms) → G.Termed
end RangeKeys
