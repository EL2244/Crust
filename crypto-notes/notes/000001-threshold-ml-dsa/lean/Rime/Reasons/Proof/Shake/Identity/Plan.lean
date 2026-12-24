import Rime.Proof.Identity.Game.ShakePlan
import Rime.Reasons.Proof.Shake.Plan
import Rime.Reasons.Statement.Shake.Identity
open Rime.Identity Rime.Model Rime.Reasons
noncomputable section
namespace Rime.Shake.Identity
open Rime.Reasons (secrets)
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Tool Rime.Shake.Swing
variable {ρ : Row} {σ α VK Z : Type} {V : Z → Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
variable (C : Whole.Coding (signer ρ (marked W₀ lab σ))) (S : Coded C.L VK σ) (use : Bool) (i : HonestParty (setting ρ (marked W₀ lab σ)))
namespace Shown
def moving (y : Model.Move ρ (marked W₀ lab σ)) (s : (Shown.chain C use).σ) : Prog Ground (GroundAns C) (Told ShownValues y × (Shown.chain C use).σ) :=
  (((Shown.chain C use).host (.inr y) s).via (routed C use (runOf C use y s))).via (ground C)
def lowProbe : Game (Keys ρ (marked W₀ lab σ)) (Rime.Reasons.Replies (full C) ShownValues) (Model.Output ρ (marked W₀ lab σ)) :=
  .on (groundLaw C) (σ := (Shown.chain C use).σ)
    (do let xi ← sample (unif (Fin ρ.n → Key)); Shown.grounded C use ((Shown.chain C use).first fun j => lab (xi j.1)))
    (fun | .inl z, s => (·, s) <$> call (Sum.inl z) | .inr y, s => moving C use y s)
    (Shown.found C use i)
def probe (new : Bool) : Game (Keys ρ (marked W₀ lab σ)) (Shown.Mid ρ (marked W₀ lab σ) σ C.L) (Model.Output ρ (marked W₀ lab σ)) :=
  .on (groundLaw C) (σ := (Fin ρ.n → Key) × (Shown.chain C use).σ)
    (do let xi ← sample (unif (Fin ρ.n → Key))
        let vks ← hashes C (each ρ.n fun j => if j ∈ W₀.C then pure (lab 0) else S.key (xi j))
        (fun y => (y.1, xi, y.2)) <$> Shown.grounded C use ((Shown.chain C use).first fun j => vks j.1))
    (fun | .inl (.inl z), s => (·, s) <$> call (Sum.inl z)
         | .inl (.inr y), s => (fun r => (r.1, s.1, r.2)) <$> moving C use y s.2
         | .inr c, s => (·, s) <$> want C S new s.1 c)
    fun f s => Shown.found C use i f s.2
def flatBy {W : World ρ.n} (L : ℕ) (K : Shake.Swing.Reading (signer ρ W) V) (y : Model.Move ρ W) (s : All ρ W) : Prog Z V (Told ShownValues y × All ρ W) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (Reasons.relay (Rep := Whole.Hash.Ans L) y s.1).serve (stepBy K) s.2
end Shown
namespace Plan
namespace Shown
def Grounds : Prop := Always fun ρ W₀ _ σ lab w _ _ => ∀ A i, let T := signer ρ (marked W₀ lab σ); let B := Shown.typedOf (w := w) A
  euf (marks lab σ) ((toSigner _ i).run ((toFresh T).run B)) ≤ (Shown.lowProbe (code w) false i).chance A ∧
  euf (marks lab σ) ((toSigner _ i).run ((toFresh T).run ((Whole.toRec T).run B))) ≤ (Shown.lowProbe (code w) true i).chance A
def Swings : Prop := Always fun _ _ _ _ _ w S _ => ∀ use i X,
  (Shown.lowProbe (code w) use i).chance ((Shown.rekey (code w) S).run X) ≤ (Shown.probe (code w) S use i false).chance X
def Tokens : Prop := Always fun _ _ _ _ _ w S _ => ∀ use i A,
  (Shown.probe (code w) S use i false).chance ((Shown.marker (code w) S).run A) ≤ (Shown.probe (code w) S use i true).chance ((Shown.marker (code w) S).run A)
def Forges : Prop := Always fun _ _ _ _ _ w S _ => ∀ use i A,
  (Shown.probe (code w) S use i true).chance ((Shown.marker (code w) S).run A) ≤
    (asking S).chance ((Shown.forger (code w) S use i).run ((Shown.marker (code w) S).run A))
end Shown
end Plan
end Rime.Shake.Identity
