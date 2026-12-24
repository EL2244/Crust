import Graupel.Proof.LastMessage.SignLabel
import Graupel.Proof.LastMessage.SignLock
import Graupel.Proof.LastMessage.SignSet
import Graupel.Proof.LastMessage.SignShape
import Graupel.Proof.LastMessage.SignTable
import Graupel.Turns.Whole.Proof.SignPlan
/-! # Graupel with tokens: the last step that counts the flag as a win -/
noncomputable section
namespace Graupel.Proof.Sign.Tokens
open Classical Function Common Common.Hop
open Graupel.Lock (told told_via fixed_told)
variable {Q Q' Z Z' β β' γ γ' ρ ρ' σ σ' τ : Type} {X : Type*} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}
  {c : Code R V β γ ρ σ} {c' : Code R' V' β' γ' ρ' σ'} {pk pk' : PK} {o : Output} {s : Tries β × σ} {s' : Tries β' × σ'}
theorem wins_ind (P : Prog Q R Bool → Prop) (a : P (pure true)) (b : P (c.forges pk o (blank s))) : P (wins c pk o s) := by
  unfold wins; split_ifs; exacts [a, b]
theorem wins_eq (f : Prog Q R Bool → X) (f' : Prog Q' R' Bool → X) (a : f (pure true) = f' (pure true))
    (b : f (c.forges pk o (blank s)) = f' (c'.forges pk' o (blank s'))) : f (wins c pk o s) = f' (wins c' pk' o s') := by
  unfold wins; split_ifs; exacts [a, b]
theorem calls_wins {mark : Q → Bool} {n} (h : Law.Calls mark (c.forges pk o (blank s)) n) : Law.Calls mark (wins c pk o s) n :=
  wins_ind (Law.Calls mark · n) trivial h
theorem via_wins (r : (x : Q) → Prog Q' R' (R x)) (c : Code R V β γ ρ σ) (pk : PK) (o : Output) (s : Tries β × σ) :
    (wins c pk o s).via r = wins (Table.routed r c) pk o s :=
  wins_eq (·.via r) id rfl (Table.via_forges ..)
variable (C : Caps) (E : Engine)
/-- The last step on the oracles that attempts read. -/
def closing (k : Holder) (o : Output) (t : Tries E.Block) : Prog Inner Inner.Ans Bool := wins (Labels.bare C E k) k.pk o (t, ())
theorem told_wins {up : (z : Inner) → Prog Q R z.Ans} (ora : σ → (z : Z) → Prog Q R (V z))
    (more : γ → ℕ → σ → Prog Q R (Option (ρ × List E.Block × σ))) (k : Holder) {a : (x : Q) → PMF (R x)}
    {G : (z : Inner) → z.Ans} (h : ∀ z, told a (up z) = .pure (G z)) (o : Output) (t : Tries E.Block) (s : σ) :
    told a (wins (real C E up ora more k) k.pk o (t, s)) = fixed G (closing C E k o t) :=
  wins_eq (told a) (fixed G) rfl (Labels.told_forges C E ora more k h o { t with mus := [] } s)
end Graupel.Proof.Sign.Tokens
