import Graupel.Keygen.Joins.Statement.Own
import Graupel.Keygen.Links.Statement.Prices
/-! # The calls and the prices of the solvers of key generation, before any later game

Each solver for the KEM, the PRF or the hash of key generation runs the later game. So its calls are counted from the calls of that
game: k for a message and l for the last step. All counts, also those of the adversary in all rounds, are on all paths, so Bounded does
not give them. The units and limits are those of Graupel.Keygen.Links.Statement.Claim and Prices. No
claim prices the terms under keys of coins or the collisions, and none counts work or the engine's solvers. -/
noncomputable section
namespace Graupel.Keygen.Joins.Later
open Common
variable {O D α : Type} {RO : O → Type} (F : Later O RO D α)
/-- On all paths, a move costs one call of an oracle if it is marked as one, and else k calls at most. -/
def Moves (k : ℕ) : Prop := ∀ x s, (F.answer x s).Calls (fun _ => true) (if F.isOracle x then 1 else k)
/-- On all paths, the last step costs l calls at most. -/
def Ends (l : ℕ) : Prop := ∀ a s, (F.last a s).Calls (fun _ => true) l
/-- A count on all paths is a count on the paths that can occur. -/
def Counts : Prop := ∀ (O D α : Type) (RO : O → Type) (F : Later O RO D α) k, F.Moves k → F.Calls k
end Graupel.Keygen.Joins.Later

namespace Graupel.Keygen.Links.Joins
open Classical Finset Function Common Common.Channels Whole MoulinUnaided _root_.Graupel.Keygen.Joins
open OnKem (format half)
/-- **Calls of the solvers for the PRF and the hash in rounds 23 to 32.** An order to a party calls the public oracles 132 times at
most, and it reads 384 streams of pairs and one of coins at most. -/
def Solvers : Prop := Always fun _ _ _ _ _ _ F A qH q M => ∀ k l, 132 ≤ k → F.Moves k → F.Ends l →
  let X := opened A; let c := qH + q + k * M + l
  Makes (toPair X) c (384 * M) ∧ Makes (toOwn X) c M ∧ Makes (toErrors X) c M ∧ Law.Calls (fun _ => true) (toHash X) c
namespace Own
abbrev Keyed (p : ∀ T N C R (J : Joint (Program.setup T N C R)) loads (α : Type) (F : After J.late.Hist α) Q (_ : EngineWire.Limits) (_ : ℕ)
    (K₀ : Type) (κ : Capsule K₀) (σ : Slots) [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] (_ : Fin σ.U → Fin N)
    (_ : K₀ → Written.Input (format J) κ → Key) (_ : Player J loads F Q (Crossed.Asks.Ans J.plan κ σ (Written.Sender (format J) κ) Key)), Prop) : Prop :=
  ∀ T N C R J loads α F Q L n K₀ κ σ [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] party G A, p T N C R J loads α F Q L n K₀ κ σ party G A
/-- **The terms for the KEM and the PRF under keys of pairs are at most σ.n (ε + 3 ε')** for σ.n capsules, if each host is an honest party
of its own, each solver against IND-CCA gains ε at most, and each solver against G or the PRF under one key gains ε' at most. -/
def Priced : Prop := Keyed fun T N C R J _ _ _ _ L n _ κ σ _ _ _ party G A => Injective party →
  (∀ u, party u ∉ (Program.setup T N C R).C) → ∀ ε ε', let D := reading L n A; let E := Env.random Outer.dist
  (∀ a, κ.kem.cca E (toCca (half party G) (Crossed.network party J.prf J.flat D) a) ≤ ε) →
  Written.Random (format J) party G J.prf J.flat D E ε' → Crossed.terms party (half party G) J.prf J.flat D E ≤ σ.n * (ε + 3 * ε')
/-- **The solvers are counted**, for caps as in Bounded that hold on all paths, and d capsules that each host decapsulates. The last line
gives the counts that Derives asks, so it also counts the four solvers of rootTerms. -/
def Solvers : Prop := Keyed fun _ _ _ _ J _ _ F _ L n _ _ _ _ _ _ party G A => ∀ qH q₂ M m d k l, 132 ≤ k → F.Moves k → F.Ends l →
  let Cap (c) (b) (j) := ∀ y, (A y).Calls (Sum.elim (Program.wireMark (among' c ∘ .inl) b) fun _ => false) j
  Cap isOracle false qH → Cap isHash false q₂ → Cap isMessage true M →
  (∀ y, (A y).Calls (· matches .inl (.inl (.begin ..)) | .inl (.inl (.reply ..)) | .inl (.inl (.pass ..))) m) →
  (∀ y j, (A y).Calls (Sum.elim (fun _ => false) (Crossed.Asks.opens j)) d) → let c := qH + q₂ + k * M + l
  Crossed.Counted party (half party G) J.prf J.flat (reading L n A) (.random Outer.dist) (c + M) (384 * M + 1280 * m) d ∧
  Law.Calls Sum.isLeft (real L n party G A) c ∧ Law.Calls Sum.isRight (real L n party G A) M
end Own
end Graupel.Keygen.Links.Joins
