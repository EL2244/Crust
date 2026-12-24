import MoulinHelped.Adaptive.Statement
import MoulinHelped.Adaptive.Proof.Static
/-! # The counts of calls that the reductions need -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive
open Classical Shared.Games Moulin.Proof Common MoulinMajority.IdealSigner

/-- An answer to a message makes at most w calls beyond the reserve φ of its state, and leaves the reserve of the next state. The first
and the last step make at most w₀ calls. -/
structure Reserve {I Q α I' Q' α' : Type} {R : Q → Type} {R' : Q' → Type} (L : Layer I R α I' R' α') (o : Q → Bool) (c : Q' ⊕ L.Z → Bool)
    (Inv : L.σ → Prop) (φ : L.σ → ℕ) (w₀ w : ℕ) : Prop where
  first : ∀ i, Law.Spends c (L.first i) w₀ fun y r => Inv y.2 ∧ φ y.2 ≤ r
  host : ∀ x s, ¬ o x → Inv s → Law.Spends c (L.host x s) (w + φ s) fun y r => Inv y.2 ∧ φ y.2 ≤ r
  last : ∀ a s, Inv s → Law.Calls c (L.last a s) w₀
/-- The simulator forwards oracle calls. For each other move it makes at most 1,025 oracle calls and 32 other calls, where the calls of
a round that closes at a fall are charged to the move that opened the round. -/
def ProfilesFalls : Prop := ∀ G : Setup, (∃ ans, (simulatorFalls G).Reads Act.isOra Call.isOra (fun _ => ()) ans id) ∧
  ∃ Inv φ φ', Reserve (simulatorFalls G) Act.isOra (Sum.elim Call.isOra fun _ => true) Inv φ 1 1025 ∧
    Reserve (simulatorFalls G) Act.isOra (onBelow (!Call.isOra ·)) Inv φ' 0 32
/-- A win on a new message is a win on a new μ, or two messages have one μ. -/
def ClashesFalls : Prop := ∀ (G : Setup) (A : Attacker G Win) (v : Gains) (M : ℕ), v.Bounds Act.isOra A → Sends Act.isOra A M →
  (gameFalls (Stand.wins false)).chance A ≤ (gameFalls (Stand.wins true)).chance A + v.collide 1 (1024 * (M + 2)) (1 / 2 ^ 512)
end MoulinHelped.Adaptive
