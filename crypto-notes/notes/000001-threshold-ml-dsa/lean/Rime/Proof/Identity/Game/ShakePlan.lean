import Rime.Proof.Identity.Game.ShakeSpec
import Rime.Proof.Identity.Plan
import Rime.Proof.Shake.SwingMove
open Rime.Identity Rime.Model
noncomputable section
namespace Rime.Shake.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Tool Rime.Shake.Swing
variable {ρ : Row} {σ α VK Z : Type} {V : Z → Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
variable (C : Whole.Coding (signer ρ (marked W₀ lab σ))) (S : Coded C.L VK σ) (use : Bool) (i : HonestParty (setting ρ (marked W₀ lab σ)))
def moving (y : Model.Move ρ (marked W₀ lab σ)) (s : (chain C use).σ) : Prog Ground (GroundAns C) (y.Reply × (chain C use).σ) :=
  (((chain C use).host (.inr y) s).via (routed C use (runOf C use y s))).via (ground C)
def lowProbe : Game (Keys ρ (marked W₀ lab σ)) (Model.Replies (full C)) (Model.Output ρ (marked W₀ lab σ)) :=
  .on (groundLaw C) (σ := (chain C use).σ)
    (do let xi ← sample (unif (Fin ρ.n → Key)); grounded C use ((chain C use).first fun j => lab (xi j.1)))
    (fun | .inl z, s => (·, s) <$> call (Sum.inl z) | .inr y, s => moving C use y s)
    (found C use i)
def want (new : Bool) (xi : Fin ρ.n → Key) : Want ρ.n → Prog Ground (GroundAns C) (Option σ)
  | (j, y, rnd) => if j ∈ W₀.C ∨ new ∧ 256 ≤ y.1.length then pure none else
      hashes C (if new then do S.sign (xi j) y.1 y.2 (← sample (unif Key)) else S.sign (xi j) y.1 y.2 rnd)
def probe (new : Bool) : Game (Keys ρ (marked W₀ lab σ)) (Mid ρ (marked W₀ lab σ) σ C.L) (Model.Output ρ (marked W₀ lab σ)) :=
  .on (groundLaw C) (σ := (Fin ρ.n → Key) × (chain C use).σ)
    (do let xi ← sample (unif (Fin ρ.n → Key))
        let vks ← hashes C (each ρ.n fun j => if j ∈ W₀.C then pure (lab 0) else S.key (xi j))
        (fun y => (y.1, xi, y.2)) <$> grounded C use ((chain C use).first fun j => vks j.1))
    (fun | .inl (.inl z), s => (·, s) <$> call (Sum.inl z)
         | .inl (.inr y), s => (fun r => (r.1, s.1, r.2)) <$> moving C use y s.2
         | .inr c, s => (·, s) <$> want C S new s.1 c)
    fun f s => found C use i f s.2
def asking {L : ℕ} (S : Coded L VK σ) : Game VK (Signs L σ) (Option (Rime.Signed × σ)) :=
  .on (lawU L) (do let xi ← sample (unif Key); let vk ← S.key xi; pure (vk, xi, vk, ([] : List Rime.Signed)))
    (fun | .inl z, s => (·, s) <$> call z
         | .inr (y, _), s => if 256 ≤ y.1.length then pure (none, s) else
             (fun o => (o, s.1, s.2.1, y :: s.2.2)) <$> do S.sign s.1 y.1 y.2 (← sample (unif Key)))
    fun a s => a.elim (pure false) fun y =>
      (fun b => b && decide (y.1.1.length < 256 ∧ y.1 ∉ s.2.2)) <$> S.verify s.2.1 y.1.1 y.1.2 y.2

def readingAt (m : ℕ) : Shake.Swing.Reading (signer ρ (marked W₀ lab σ)) (GroundAns C) := fun c => (Identity.lift (Identity.fresh m) c).via (reading C)
def stepBy {W : World ρ.n} {L : ℕ} (K : Shake.Swing.Reading (signer ρ W) V) : (c : (Whole.Hash ⊕ Send ρ W) ⊕ _root_.Empty) → Rest ρ W →
    Prog Z V (Two (Lower ρ W (Whole.Hash.Ans L)) Nothing c × Rest ρ W)
  | .inl (.inr y), s => (fun r => (r.1, (), (), kept y r.1 s.2.2.1, r.2)) <$> (Shell.serve y.call s.2.2.2).via K
  | .inl (.inl (.o _)), s => pure (0, s)
  | .inl (.inl (.a _)), s => pure (0, s)
  | .inr e, _ => e.elim
def flatBy {W : World ρ.n} (L : ℕ) (K : Shake.Swing.Reading (signer ρ W) V) (y : Model.Move ρ W) (s : All ρ W) : Prog Z V (y.Reply × All ρ W) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (Model.relay (Rep := Whole.Hash.Ans L) y s.1).serve (stepBy K) s.2

namespace Plan
def Grounds : Prop := Always fun ρ W₀ _ σ lab w _ _ => ∀ A i, let T := signer ρ (marked W₀ lab σ); let B := typedOf (w := w) A
  euf (marks lab σ) ((toSigner _ i).run ((toFresh T).run B)) ≤ (lowProbe (code w) false i).chance A ∧
  euf (marks lab σ) ((toSigner _ i).run ((toFresh T).run ((Whole.toRec T).run B))) ≤ (lowProbe (code w) true i).chance A
def Swings : Prop := Always fun _ _ _ _ _ w S _ => ∀ use i X,
  (lowProbe (code w) use i).chance ((rekey (code w) S).run X) ≤ (probe (code w) S use i false).chance X
def Tokens : Prop := Always fun _ _ _ _ _ w S _ => ∀ use i A,
  (probe (code w) S use i false).chance ((marker (code w) S).run A) ≤ (probe (code w) S use i true).chance ((marker (code w) S).run A)
def Forges : Prop := Always fun _ _ _ _ _ w S _ => ∀ use i A,
  (probe (code w) S use i true).chance ((marker (code w) S).run A) ≤
    (asking S).chance ((forger (code w) S use i).run ((marker (code w) S).run A))
def Formats : Prop := ∀ (L : ℕ) (VK σ : Type) (S : Coded L VK σ) d X, (asking S).chance X ≤ hedged S ((strip L VK d).run X)
end Plan
end Rime.Shake.Identity
