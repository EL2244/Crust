import Rime.Proof.Shake.Spec
open Rime.Model
noncomputable section
namespace Rime.Shake
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Keygen
variable {ρ : Row} {σ α VK : Type} {W₀ : World ρ.n} {lab : Key ↪ VK}
variable (x : Tests) (C : Whole.Coding (signer ρ (marked W₀ lab σ))) (S : Coded C.L VK σ)

def Described {G : Setting} {T : Signer G} (C : Whole.Coding T) (y : Bytes) : Prop :=
  ∃ name keys, name.length < 256 ∧ keys.length = G.n ∧ (∀ k ∈ keys, k.length = 2592) ∧ describe C name keys = y
def guarded {G : Setting} {T : Signer G} (C : Whole.Coding T) : (z : Ora T) → Code C.L z.Ans
  | .f y => if Described C y then pure 0 else text C (.f y) | z => text C z
def guard {G : Setting} {T : Signer G} (C : Whole.Coding T) : Face T :=
  ⟨Hash, Ans C.L, law C.L, Hash, Ans C.L, fun z => call z, guarded C⟩
def middle (t : (z : Ora (signer ρ (marked W₀ lab σ))) → Code C.L z.Ans) (k : Model.Counts) (least : Prop) (weak : Bool) :
    Game (Keys ρ (marked W₀ lab σ)) (Mid ρ (marked W₀ lab σ) σ C.L) (Model.Output ρ (marked W₀ lab σ)) :=
  .on (law C.L) (σ := Model.State ρ (marked W₀ lab σ))
    ((fun y => (y.1, y.2.base)) <$> opening C S)
    (fun | .inl (.inl z), s => (·, s) <$> call z
         | .inl (.inr y), s => (Model.answer x y s).via t
         | .inr (j, y, rnd), s => (·, s) <$> if j ∈ W₀.C then pure none else
             text C (.h (.identity (s.seed j))) >>= fun xi => S.sign xi y.1 y.2 rnd)
    fun f s => (Model.final k least weak (f, 0) s).via t

abbrev Ground := Hash ⊕ Ora (signer ρ (marked W₀ lab σ)) ⊕ Cell (setting ρ (marked W₀ lab σ))
abbrev GroundAns : Ground (W₀ := W₀) (lab := lab) (σ := σ) → Type := Two (Ans C.L) (Keygen.Below (signer ρ (marked W₀ lab σ)))
def groundLaw : (z : Ground) → PMF (GroundAns C z) := laws (lawU C.L) (laws Ora.law Cell.law)
def ground : (c : (Hash ⊕ Rime.Signed × Key) ⊕ Ora (signer ρ (marked W₀ lab σ)) ⊕ Cell (setting ρ (marked W₀ lab σ))) →
    Prog Ground (GroundAns C) (Two (Signs C.L σ) (Keygen.Below (signer ρ (marked W₀ lab σ))) c)
  | .inl (.inl z) => .ask (.inl z) .ret | .inl (.inr _) => .ret none | .inr z => .ask (.inr z) .ret
def grounded (use : Bool) (p : Prog (Shell.Sg (setting ρ (marked W₀ lab σ)) ⊕ (chain C use).Z)
    (Two (Signing (marks lab σ) (HonestParty (setting ρ (marked W₀ lab σ)))) (chain C use).V) α) : Prog Ground (GroundAns C) α :=
  (p.via (route C use)).via (ground C)
def hashes (p : Code C.L α) : Prog Ground (GroundAns C) α := p.via fun z => .ask (.inl z) .ret
variable (use : Bool) (i : HonestParty (setting ρ (marked W₀ lab σ)))
def found (f : Model.Output ρ (marked W₀ lab σ)) (s : (chain C use).σ) : Prog Ground (GroundAns C) Bool :=
  (fun o => decide (∃ y ∈ o, y.1 = i)) <$> grounded C use ((chain C use).last f s)
def lowProbe : Game (Keys ρ (marked W₀ lab σ)) (Model.Replies (full C)) (Model.Output ρ (marked W₀ lab σ)) :=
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

namespace Plan
def Marks : Prop := Always fun _ _ _ _ _ w S _ => ∀ x k least weak A,
  (game x (code w) S k least weak).chance A ≤ (middle x (code w) S (text _) k least weak).chance ((marker (code w) S).run A)
abbrev onHash {Q Q' : Type} : (Hash ⊕ Q) ⊕ Q' → Bool := Sum.elim Sum.isLeft fun _ => false
def seldom (W : World ρ.n) (c : ℕ) (v : Gains) (M : ℕ) : ℝ :=
  max 0 (v.search 1 ((work (setting ρ W) (Share.work ρ) + ρ.n * c) * (M + 2)) (1 / 2 ^ 512))
def PassedUp : Prop := Always fun ρ _ _ _ _ w S c => ∀ A (v : Gains) N, Sends Sum.isLeft A N →
  (v.Bounds Sum.isLeft A → (v.under id (own ρ c N)).Bounds onHash ((marker (code w) S).run A)) ∧
  Sends onHash ((marker (code w) S).run A) (2 * N)
def GuardUp : Prop := Always fun _ W₀ _ σ lab w S c => ∀ x k least weak X (v : Gains) M, v.Bounds onHash X → Sends onHash X M →
  (middle x (code w) S (text _) k least weak).chance X ≤ (middle x (code w) S (guarded _) k least weak).chance X +
    seldom (marked W₀ lab σ) c v M
def Turns : Prop := Always fun _ _ _ _ _ w S _ => ∀ x k least weak X,
  (middle x (code w) S (guarded _) k least weak).chance X ≤ chance x (guard (code w)) k least weak ((rekey (code w) S).run X)
def GuardDown : Prop := Always fun _ W₀ _ σ lab w _ c => ∀ x k least weak (Y : Model.Player (full (code w)) _) (v : Gains) M,
  v.Bounds Sum.isLeft Y → Sends Sum.isLeft Y M →
  chance x (guard (code w)) k least weak Y ≤ chance x (full (code w)) k least weak Y + seldom (marked W₀ lab σ) c v M
def Grounds : Prop := Always fun ρ W₀ _ σ lab w _ _ => ∀ A i, let T := signer ρ (marked W₀ lab σ); let B := typedOf (w := w) A
  euf (marks lab σ) ((toSigner _ i).run ((Shell.toEuf T).run B)) ≤ (lowProbe (code w) false i).chance A ∧
  euf (marks lab σ) ((toSigner _ i).run ((Shell.toEuf T).run ((Whole.toRec T).run B))) ≤ (lowProbe (code w) true i).chance A
def Swings : Prop := Always fun _ _ _ _ _ w S _ => ∀ use i X,
  (lowProbe (code w) use i).chance ((rekey (code w) S).run X) ≤ (probe (code w) S use i).chance X
def Forges : Prop := Always fun _ _ _ _ _ w S _ => ∀ use i A,
  (probe (code w) S use i).chance ((marker (code w) S).run A) ≤ forges S use i A
def Rename : Prop := ∀ (Z α β : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (P : Z → Bool) (f : Prog Z V α) (k : α → Prog Z V β)
  (e : α → Z → Z) (m : (a : α) → (z : Z) → V (e a z) → V z), Law.Calls P f 0 → (∀ a, Injective (e a)) →
  (∀ a z, P (e a z) = P z) → (∀ a z, ¬ P z → ∃ h : e a z = z, ∀ v, m a z v = h ▸ v) → (∀ a z, (ν (e a z)).map (m a z) = ν z) →
  lazy ν (f >>= fun a => (k a).via fun z => m a z <$> call (e a z)) (fun _ => none) = lazy ν (f >>= k) fun _ => none
end Plan
end Rime.Shake
