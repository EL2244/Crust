import RangeKeys.Statement.Shapes
import RangeKeys.Witness.ListsStatement
/-! # Shapes: witnesses and a control

The premises of the bound at the rows hold at 128 parties with two shapes, and keys that bind nothing lose the game for sure.
No honest run to a signature is shown in this game. `RangeKeys.Witness.HashedShapesStatement` has one with digests as names. -/
noncomputable section
namespace RangeKeys.Shapes
open Common ShortLived RangeKeys.Lists Classical Finset Function

/-- At 128 parties on the row for up to 67 signers, a pool of 1,024 identities with sound lists and two shapes, one of 250 lots
and one of 48, meets the premises of `AtRows` at `2^128` calls, and each session has a deal that passes. -/
def Met : Prop := ∀ C : Finset (Fin 128), #C = 42 →
  let row : Row := ⟨67, [1, 7], [1, 3], [1, 7, 49, 346], [1, 7, 49, 85], 12, 27100, 553, 48537⟩
  let G := Witness.committee 128 2 553 C row []
  ∃ (Y : Pool G) (sh : Fin G.U → Shape G) (Z : Kinds) (E : _), Y.Fit E 2002 ∧ (Z.dealing G).Fit ∧ G.OnRow row ∧
    Y.most = 2 ^ 40 ∧ Y.n = 1024 ∧ Y.calls 2002 (2 ^ 128) (2 ^ 90) 2 ≤ 2 ^ 130 ∧
    (sh (0 : Fin 2)).Λ = 250 ∧ (sh (1 : Fin 2)).Λ = 4 + 34 + 10 ∧ (sh (1 : Fin 2)).L = 100 ∧
    ∀ κ, (list Y κ).Sound ∧ ∃ d : Deal (small Y sh κ), d.Ok
/-- Under identity keys that bind nothing, the game with shapes is won for sure, by three calls of `H` and no move. -/
def Unbound : Prop := ∀ (G : Setting) (Y : Pool G) (sh : Fin G.U → Shape G) (Z : Kinds) (L : Listing Y), 1 ≤ G.N → L.Sound →
  Nonempty G.Γ.Sig → (∀ k m σ, G.Γ.verify k m σ = pure True) → 
  ∃ 𝒜 : Adversary Y sh Z, Asks 𝒜 0 1 ∧ (∀ i, (𝒜 i).Calls Move.isHash 3) ∧ chance 𝒜 = 1
end RangeKeys.Shapes
