import Common.OracleGames.Statement.HashChain
import Common.Prog
import Common.Oracle
/-! # The game HashChain with a closed part: a narrower rule

The game has one part. HashChain.Resists ranges over relays that pass an adversary's calls into the part. An adversary
can then search the part, so that rule holds at no useful number where the share ε is large. The rule here ranges over
fewer relays. No answer to a call reaches the part, and only points of the part name heads. So a value in the part is a
coin that the relay draws by a classical call of its own, at a point that names the heads. -/
noncomputable section
namespace Common.HashChain.Closed
open Classical
variable {Q α : Type} {R : Q → Type}

/-- The rule on an adversary whose calls of oracles o marks. A point names at most ν heads, a witness has at most ν entries
off the part, a head has chance γ, and a share ε of values ends a witness. A relay answers a call that k marks too by at
most one call, off the part or of a side oracle, and another call by none. It makes at most n calls of the game on its
own, and at most m of them in the part. -/
def Resists (o k : Q → Bool) (p : Prog Q R α) (ν n m : ℕ) (γ ε e : ℝ) : Prop :=
  ∀ (W X Y T : Type) [Fintype Y] [Nonempty Y] (Γ : Game W X Y T) (H : W → Relay R fun _ : Probe X => Y),
    Γ.Ok ⟨1, ν, ν, γ, fun _ => ε⟩ → (∀ w x, Γ.part w x = none → Γ.names w x = ∅) →
    (∀ w, let off (c : Probe X) := c matches .ask _ && (Γ.part w c.point).isNone
      (H w).Fits o off (fun _ => true) p 1 n ∧ (H w).Fits o off (fun c => (Γ.part w c.point).isSome) p 1 m ∧
      ∀ x s, o x → ¬ k x → Law.Calls (fun _ => true) ((H w).answer x s) 0) →
    chance Γ (fun w => (fun _ => ()) <$> (H w).run p) ≤ e
/-- The rule for a program with at most q calls of oracles that k marks, where N = q + n. -/
def Counted : Prop := ∀ (Q α : Type) (R : Q → Type) o k (p : Prog Q R α) (q ν n m : ℕ) (γ ε : ℝ),
  Law.Calls (fun x => o x && k x) p q → 0 ≤ γ → 0 ≤ ε → let N : ℝ := q + n
  Resists o k p ν n m γ ε (m * ε + (N / 2 + ν * m) * N * γ)
/-- An adversary that meets the rule of Common.OracleGames.Statement.HashChain meets this rule. -/
def Narrower : Prop := ∀ (Q α : Type) (R : Q → Type) o k (p : Prog Q R α) ν n m γ ε e,
  HashChain.Resists o k p ⟨1, ν, ν, γ, fun _ => ε⟩ n m e → Resists o k p ν n m γ ε e
end Common.HashChain.Closed
