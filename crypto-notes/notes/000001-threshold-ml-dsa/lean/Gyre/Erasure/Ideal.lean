import Gyre.Reshare.Statement
/-! # Erasure in the game on ideal links

`Statement.lean` takes true key generation and true gifts as premises. In the game of `Gyre.Reshare` true shares are proved, but for the
soundness error, under static corruption and classical queries. No claim links this game to the histories on bytes. The game erases nothing,
so the claim lays erasures over the last state: any list of pairs of a party and a name, each allowed by a move that all honest newcomers
have stored. Shares that are gone stay usable in the game, which only helps the adversary. A name holds its old name and its committee, so
the parent and the record in receipts are built in. That the move is to a fit committee is a premise here, so the givers' signatures play no part. -/
noncomputable section
namespace Gyre.Erasure
open Common Gyre.Circuit Gyre.Reshare Classical
open Gyre.Engine (Setup Party Poly gyre)
variable {p : Setup}

/-- The move to `y` lets a share under `x` go: `x` is its old name, or a name from the same old name under a lower label. -/
def Frees (label : Name p → ℕ) (x : Name p) : Name p → Prop
  | y@(.moved old ..) => x = old ∨ (∃ c r M V, x = .moved old c r M V) ∧ label x < label y
  | _ => False
/-- Each erasure has a valid and fit name that frees it, and under which all honest members have stored. -/
def Proved (s : State p) (label : Name p → ℕ) (gone : List (Party p × Name p)) : Prop :=
  ∀ g ∈ gone, ∃ y : Name p, y.Fit ∧ y.com.Ok ∧ Frees label g.2 y ∧ ∀ j ∈ y.com.members \ p.C, (s.stored j y).isSome
/-- But for luck, whatever erasures the rules allow under any labels: if a share under a fit name is gone, then all honest members of
a fit committee still hold shares of the short secret of the same key. -/
def Lasts : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (qG a : ℕ), Bounded 𝒜 qG a → (World.plain H E).Pr (do
    let (_, s, _) ← play gyre H E (fun _ _ _ _ _ _ v z => pure (v, z)) () 𝒜
    pure (∃ label gone, Proved s label gone ∧ ∃ x ∈ s.disk, x.2.1.Fit ∧ (x.1, x.2.1) ∈ gone ∧
      ¬ ∃ key : Pair, Short key ∧ x.2.1.key.2 = image (E x.2.1.key.1) key ∧ ∃ y : Name p, y.Fit ∧ y.com.Ok ∧ y.root = x.2.1.root ∧
        ∃ P : Fin (5 * 256) → Poly p, (∀ k, y.com.cut (P k) = P k ∧ P k 0 = modq key.1 k) ∧
          ∀ j ∈ y.com.members \ p.C, (j, y) ∉ gone ∧ s.stored j y = some fun k => y.com.at (P k) j)) ≤ (qG + p.T * a) * luck p
end Gyre.Erasure
