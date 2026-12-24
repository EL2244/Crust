import Rime.Proof.Shake.Plan
import Rime.Reasons.Statement.Shake.Shown
open Rime.Model Rime.Reasons
noncomputable section
namespace Rime.Shake
open Rime.Reasons (secrets)
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Keygen
variable {ρ : Row} {σ α VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
variable (x : Tests) (C : Whole.Coding (signer ρ (marked W₀ lab σ))) (S : Coded C.L VK σ)
namespace Shown
def middle (t : (z : Ora (signer ρ (marked W₀ lab σ))) → Code C.L z.Ans) (k : Model.Counts) (least : Prop) (weak : Bool) :
    Game (Keys ρ (marked W₀ lab σ)) (Mid ρ (marked W₀ lab σ) σ C.L) (Model.Output ρ (marked W₀ lab σ)) :=
  .on (law C.L) (σ := Model.State ρ (marked W₀ lab σ))
    ((fun y => (y.1, y.2.base)) <$> opening C S)
    (fun | .inl (.inl z), s => (·, s) <$> call z
         | .inl (.inr y), s => (_root_.Rime.Reasons.answer (secrets _) x y s).via t
         | .inr (j, y, rnd), s => (·, s) <$> if j ∈ W₀.C then pure none else
             text C (.h (.identity (s.seed j))) >>= fun xi => S.sign xi y.1 y.2 rnd)
    fun f s => (Model.final k least weak (f, 0) s).via t
def grounded (use : Bool) (p : Prog (Shell.Sg (setting ρ (marked W₀ lab σ)) ⊕ (chain C use).Z)
    (Two (Signing (marks lab σ) (HonestParty (setting ρ (marked W₀ lab σ)))) (chain C use).V) α) : Prog Ground (GroundAns C) α :=
  (p.via (route C use)).via (ground C)
end Shown
variable (use : Bool) (i : HonestParty (setting ρ (marked W₀ lab σ)))
namespace Shown
def found (f : Model.Output ρ (marked W₀ lab σ)) (s : (chain C use).σ) : Prog Ground (GroundAns C) Bool :=
  (fun o => decide (∃ y ∈ o, y.1 = i)) <$> grounded C use ((chain C use).last f s)
def lowProbe : Game (Keys ρ (marked W₀ lab σ)) (_root_.Rime.Reasons.Replies (full C) ShownValues) (Model.Output ρ (marked W₀ lab σ)) :=
  .on (groundLaw C) (σ := (chain C use).σ)
    (do let xi ← sample (unif (Fin ρ.n → Key)); grounded C use ((chain C use).first fun j => lab (xi j.1)))
    (fun | .inl z, s => (·, s) <$> call (Sum.inl z) | .inr y, s => grounded C use ((chain C use).host (.inr y) s))
    (found C use i)
def probe : Game (Keys ρ (marked W₀ lab σ)) (Mid ρ (marked W₀ lab σ) σ C.L) (Model.Output ρ (marked W₀ lab σ)) :=
  .on (groundLaw C) (σ := (Fin ρ.n → Key) × (chain C use).σ)
    (do let xi ← sample (unif (Fin ρ.n → Key))
        let vks ← hashes C (each ρ.n fun j => if j ∈ W₀.C then pure (lab 0) else S.key (xi j))
        (fun y => (y.1, xi, y.2)) <$> grounded C use ((chain C use).first fun j => vks j.1))
    (fun | .inl (.inl z), s => (·, s) <$> call (Sum.inl z)
         | .inl (.inr y), s => (fun r => (r.1, s.1, r.2)) <$> grounded C use ((chain C use).host (.inr y) s.2)
         | .inr (j, y, rnd), s => (·, s) <$> if j ∈ W₀.C then pure none else hashes C (S.sign (s.1 j) y.1 y.2 rnd))
    fun f s => found C use i f s.2
end Shown
namespace Plan
namespace Shown
def Marks : Prop := Always fun _ _ _ _ _ w S _ => ∀ x k least weak A,
  (Shown.game x (code w) S k least weak).chance A ≤ (Shown.middle x (code w) S (text _) k least weak).chance ((Shown.marker (code w) S).run A)
def PassedUp : Prop := Always fun ρ _ _ _ _ w S c => ∀ A (v : Gains) N, Sends Sum.isLeft A N →
  (v.Bounds Sum.isLeft A → (v.under id (own ρ c N)).Bounds onHash ((Shown.marker (code w) S).run A)) ∧
  Sends onHash ((Shown.marker (code w) S).run A) (2 * N)
def GuardUp : Prop := Always fun _ W₀ _ σ lab w S c => ∀ x k least weak X (v : Gains) M, v.Bounds onHash X → Sends onHash X M →
  (Shown.middle x (code w) S (text _) k least weak).chance X ≤ (Shown.middle x (code w) S (guarded _) k least weak).chance X +
    seldom (marked W₀ lab σ) c v M
def Turns : Prop := Always fun _ _ _ _ _ w S _ => ∀ x k least weak X,
  (Shown.middle x (code w) S (guarded _) k least weak).chance X ≤ Reasons.chance (secrets _) x (guard (code w)) k least weak ((Shown.rekey (code w) S).run X)
def GuardDown : Prop := Always fun _ W₀ _ σ lab w _ c => ∀ x k least weak (Y : _root_.Rime.Reasons.Player (full (code w)) ShownValues _) (v : Gains) M,
  v.Bounds Sum.isLeft Y → Sends Sum.isLeft Y M →
  Reasons.chance (secrets _) x (guard (code w)) k least weak Y ≤ Reasons.chance (secrets _) x (full (code w)) k least weak Y + seldom (marked W₀ lab σ) c v M
def Grounds : Prop := Always fun ρ W₀ _ σ lab w _ _ => ∀ A i, let T := signer ρ (marked W₀ lab σ); let B := Shown.typedOf (w := w) A
  euf (marks lab σ) ((toSigner _ i).run ((Shell.toEuf T).run B)) ≤ (Shown.lowProbe (code w) false i).chance A ∧
  euf (marks lab σ) ((toSigner _ i).run ((Shell.toEuf T).run ((Whole.toRec T).run B))) ≤ (Shown.lowProbe (code w) true i).chance A
def Swings : Prop := Always fun _ _ _ _ _ w S _ => ∀ use i X,
  (Shown.lowProbe (code w) use i).chance ((Shown.rekey (code w) S).run X) ≤ (Shown.probe (code w) S use i).chance X
def Forges : Prop := Always fun _ _ _ _ _ w S _ => ∀ use i A,
  (Shown.probe (code w) S use i).chance ((Shown.marker (code w) S).run A) ≤ Shown.forges S use i A
end Shown
end Plan
end Rime.Shake
