import Ml87.Glaze.Joined.Statement.Programmed
import Ml87.Glaze.Pins.Statement
/-! # The joined form: the games are pinned

The bounds on forgery would hold as well in a weaker game. These claims fix the win on each log, the steps that the caps let through, the calls of the session and what the counts count, over each session:
the ideal one, the engine, the engine on a pool of squares, and these on real messages. A probe plays one step, one approval and one forgery through the whole game, at no deal, where the key is zero. `Refused.Swaps` and `SwapsDrawn`
tie the stricter wins to these games. -/
noncomputable section
namespace Glaze.Game.Joined.Pinned
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Pins Classical
open Finset hiding image
variable {Γ : Setting} {O : Type} {RO : O → Type} {𝒮 : Scheme (types Γ) O RO} {P : Below Γ}

/-- In each state with fewer than `T` corrupt parties and no command to move the key, the win is the stock verifier's verdict on a message that no honest party approved. -/
def Wins (M : Model 𝒮) (hash : Bytes → Prog O RO Out) : Prop := ∀ (g : Config 𝒮) (C : Finset (Party Γ.ρ)) m σ, let k := g.log.pub.1
  (∀ j, g.log.Corrupt j ↔ j ∈ C) → #C < Γ.ρ.T → Unmoved g.log → M.unapproved 0 ⟨holding k, m, σ⟩ g = (· ∧ Unasked g.log (holding k) m) <$> accepts hash 75 k.pk m σ
/-- Sends `x` to party `i`, has it approve `m'`, and signs `m` if `x` was served. -/
def probe (hash : Bytes → Prog O RO Out) (i : Party Γ.ρ) (x : 𝒮.In) (m' m : Bytes) : Adversary 𝒮 (Forgery (types Γ)) :=
  probing i x (fun pub => ⟨holding pub.1, univ, m', ()⟩) m fun pub m => (⟨holding pub.1, m, ·⟩) <$> zeroSigned hash pub.1.pk m

/-- The attempts that a request asks for, and requests to answer, where `read` gives the message below. -/
def attempts : In₇ P → ℕ | .request _ _ b sn => b * (Γ.line sn.1).K | _ => 0
def replies (read : P.In → In₂ Γ) : In₇ P → ℕ | .other x => if read x matches .answer .. then 1 else 0 | _ => 0
/-- The caps leave room for a message, where `sent f` sums `f` over the messages before it. -/
def Room (read : P.In → In₂ Γ) (n : Numbers) (sent : (In₇ P → ℕ) → ℕ) : In₇ P → Prop
  | .install .. => True
  | .request id S b sn => attempts (P := P) (.request id S b sn) + sent attempts ≤ n.Qa
  | .other x => read x matches .answer .. → sent (replies read) < n.Qs
/-- The claim for a protocol `P` under the layer of names, its start `B`, and the chance `forgery d` at `d` deals. -/
def Fixes (P : Below Γ) (B : Begins (scheme₇ P)) (read : P.In → In₂ Γ) (n : Numbers) (oneKey : Bool)
    (forgery : ∀ d, Finset (Party Γ.ρ) → Adversary (B.seeded oneKey d) (Forgery (types Γ)) → ℝ) : Prop :=
  let M d : Model (B.seeded oneKey d) := sameModel (model₇ P n.Qa n.Qs); let chance p := (Env.random (laws₇ P)).Pr (aside (Ora₄.law (ρ := Γ.ρ)) p)
  let hash (y : Bytes) := call (R := Two (Hashes₇ P) (Ora₄.Ans (ρ := Γ.ρ))) (.inl (.inl (.inl y)))
  (∀ d, (∀ C A, forgery d C A = chance ((M d).game C ((M d).unapproved 0) A)) ∧ Wins (M d) hash ∧
    (∀ w i run, (∀ t, (M d).allows w i run (.inl t)) ∧ ∀ x, Room read n (asked · w) x → (M d).allows w i run (.inr x)) ∧
    ∀ f l, Moves (𝒮 := B.seeded oneKey d) (α := Forgery (types Γ)) n (fun _ => making f l) ↔ l.countP (· matches .oracle _) ≤ n.q ∧ l.countP (! · matches .oracle _) ≤ n.qM) ∧
  ∀ C i x m' m, #C < Γ.ρ.T → i ∉ C → forgery 0 C (probe hash i x m' m) = if Room read n (fun _ => 0) x ∧ m' ≠ m then 1 else 0
/-- **The games of `OverSession`, `Closed`, `InNumbers`, `OnEngine.Secure` and `Wire.Secure`**, and with other draws those of `WithCode` in its three forms. -/
def Games : Prop := ∀ (Γ : Setting) (S : Session Γ) (n : Numbers) oneKey, Fixes (argued Γ S) (begins Γ S) (·.1) n oneKey (fun _ => forgery n) ∧
  ∀ D : Draws Γ.R, Fixes (D.argued S) (D.begins S) (·.1) n oneKey fun _ => Draws.forgery n
/-- **The network reaches the session.** Its calls in its own name and in the name of a corrupt member are answered by the session, in both games. -/
def Reaches : Prop := ∀ (Γ : Setting) (S : Session Γ) (D : Draws Γ.R) oneKey d bad z,
  (∀ c x, (protocol Γ S oneKey d).ideal bad c (.inl x) z = sample (S.net bad x z) ∧ (D.protocol S oneKey d).ideal bad c (.inl x) z = sample (S.net bad x z)) ∧
  ∀ i x, (protocol Γ S oneKey d).ideal bad (some i) (.inr x) z = sample (S.own bad i x z) ∧ (D.protocol S oneKey d).ideal bad (some i) (.inr x) z = sample (S.own bad i x z)

end Glaze.Game.Joined.Pinned
