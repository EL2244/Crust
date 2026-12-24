import Common.Hops.Gains
import Common.OracleGames.Statement.TellBoth
import Quantum.Statement.Model
/-! # The way back in the game Hide

Gains.Bounds keeps the chance in world true near that in world false. A proof that needs the other direction, with the
set still hidden in world false, takes Gains.Back as a second premise. It holds at the same values. -/
noncomputable section
namespace Common
open Classical
variable {I Q α : Type} {R : Q → Type}
/-- Each relay that fits keeps the chance in world false near that in world true. -/
def Hide.ReturnsBy (o : Q → Bool) (p : Prog Q R α) (k n : ℕ) (μ x e : ℝ) : Prop := ∀ (Q' X : Type) (R' : Q' → Type) (Y : X → Type)
  (W : Relay R (Call.Reply R' Y)), W.Fits o (· matches .ask _) (fun c => !c matches .send _) p k n → Returns id (W.run p) μ x e
def Gains.Back (v : Gains) (o : Q → Bool) (A : I → Prog Q R α) : Prop := ∀ (k n : ℕ) (μ : ℝ), 0 ≤ μ →
  Hide.ReturnsBy (Frame.mark o) (framed A) k n μ (v.hideX k n μ) (v.hideE k n μ)
/-- The premise passes through a layer, as Gains.Bounds does. -/
def Hop.BackPasses : Prop := ∀ (I Q α I' Q' α' : Type) (R : Q → Type) (R' : Q' → Type) (L : Layer I R α I' R' α') o o' c A
  (v : Gains) n₀, L.Profile o o' c → Nonempty L.σ → L.Own o (onBelow o') A n₀ → v.Back o A → (v.under c n₀).Back o' (L.run A)
/-- Programs with q calls and quantum adversaries meet it. -/
def Hop.BackMeets : Prop := ∀ (I Q α : Type) (R : Q → Type) (o : Q → Bool),
  (∀ (A : I → Prog Q R α) q, (∀ i, Law.Calls o (A i) q) → (Gains.counted q).Back o A) ∧
  ∀ (A : Quantum.Attacker I Q R α) q d h, A.Caps o 1 q d h → (Gains.quantum q d h).Back o A.shadow
/-- The game Hide itself, for a caller with at most n looks. -/
def Hop.BackHides : Prop := ∀ (Q X : Type) (R : Q → Type) (Y : X → Type) (B : Hop.Caller (Hide.Call.Reply R Y)) (v : Gains) n μ,
  0 ≤ μ → v.Back (· matches .ask _) B → Law.Calls (· matches .look _) (B ()) n →
  Hide.Returns id (B ()) μ (v.hideX 1 n μ) (v.hideE 1 n μ)
end Common
