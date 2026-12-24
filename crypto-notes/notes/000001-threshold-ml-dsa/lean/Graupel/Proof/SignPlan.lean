import Common.OracleGames.Proof.Chains
import Common.Smoothing.Proof.Kernel
import Graupel.Proof.SignSpec
open Common Graupel.Reductions
noncomputable section
namespace Graupel.Proof.Sign
open Classical Finset Function Common
open Graupel (Key)
open Common (Game Gains)
open Graupel (chance)
variable (C : Caps) (E : Engine)

inductive Mode | real | set | ideal | hidden | early | sim
abbrev InCode := Code Inner.Ans Inner.Ans E.Block (Fin 8) Unit Cover
def late (k : Holder) (closes : (x : Close) → Held → Prog Inner Inner.Ans x.Value) : InCode E where
  ora := reading call
  hash := read call
  more := fresh C E
  split x b := Common.image k.pk.A <$> sample (dither E x b)
  opens x mu b set := do
    let o ← sample values; let a ← arm E (read call set) b x.k k.s k.γ o; written E call k x mu b set o a
  closes := closes
def shooting (shot : E.Shot) (k : Holder) : InCode E :=
  soon C call (fresh C E) (fun x b c => sample (shot b x.k c x.dev x.u)) k.pk.A k.T
def code : Mode → Holder → InCode E
  | .real, k => real C E call (fun _ => call) (fresh C E) k
  | .set, k => late C E k (locked C call k.D)
  | .ideal, k => late C E k (unlocked C call false)
  | .hidden, k => late C E k (unlocked C call true)
  | .early, k => shooting C E (E.shot k.s k.γ) k
  | .sim, k => shooting C E (E.mock (E.rounding k.s k.γ)) k
def plain (t : Mat → PMF (Vec 6 Fq)) : Game Given InReply Output := .on Inner.dist
  (do let A ← sample (unif Mat); let T ← sample (t A); let k ← sample (plains C (A, T))
      pure (k.given, k, Tries.start, fun _ => none))
  (hosting C (simulated C E call) (·.pk)) fun o s => (simulated C E call s.1).forges s.1.pk o s.2
def Smooth (A : Mat) : Prop := Smoothing.Good (7884 ^ 2) (1314 ^ 2) A
def Apart (A : Mat) : Prop := ∀ wt k k', k ≠ k' → roundedHigh (offsetPoint A wt k) ≠ roundedHigh (offsetPoint A wt k')
def Matrices : Prop := chance (unif Mat) (¬ Smooth ·) ≤ .ofReal eSmooth ∧ chance (unif Mat) (¬ Apart ·) ≤ .ofReal eApart

def Through : Prop := ∀ v : Gains,
  (∀ E B, v.Bounds Call.isOra B → (v.under (max · 1) 0).Bounds Call.isOra ((toCore E).run B)) ∧
  ∀ B, v.Bounds Call.isOra B → (v.under (max · 1) 0).Bounds Call.isOra (toInner.run B)

theorem chance_nonneg {I Q α : Type} {R : Q → Type} (Γ : Game I R α) (B) : 0 ≤ Γ.chance B := ENNReal.toReal_nonneg
theorem join {a b c x x' e e' : ℝ} (h : Near a b x e) (h' : Near b c x' e') (hb : 0 ≤ b) (hc : 0 ≤ c) (he : 0 ≤ e)
    (he' : 0 ≤ e') (hx : 0 ≤ x') : Near a c (x + x') (e + e') := chains.2.1 _ _ _ _ _ _ _ hb (add_nonneg hc he') he hx h h'
theorem six {b c d f g h t x₂ x₄ x₅ x₆ e₂ e₃ e₄ e₅ e₆ e₇ : ℝ} (h₂ : Near b c x₂ e₂)
    (h₃ : Near c d 0 e₃) (h₄ : Near d f x₄ e₄) (h₅ : Near f g x₅ e₅) (h₆ : Near g h x₆ e₆) (h₇ : Near h t 0 e₇)
    (_ : 0 ≤ c) (_ : 0 ≤ d) (_ : 0 ≤ f) (_ : 0 ≤ g) (_ : 0 ≤ h) (_ : 0 ≤ t) (_ : 0 ≤ e₂)
    (_ : 0 ≤ e₃) (_ : 0 ≤ e₄) (_ : 0 ≤ e₅) (_ : 0 ≤ e₆) (_ : 0 ≤ e₇) (_ : 0 ≤ x₄) (_ : 0 ≤ x₅) (_ : 0 ≤ x₆) :
    Near b t (x₂ + 0 + x₄ + x₅ + x₆ + 0) (e₂ + e₃ + e₄ + e₅ + e₆ + e₇) := by
  refine join (join (join (join (join h₂ h₃ ?_ ?_ ?_ ?_ ?_) h₄ ?_ ?_ ?_ ?_ ?_) h₅ ?_ ?_ ?_ ?_ ?_)
    h₆ ?_ ?_ ?_ ?_ ?_) h₇ ?_ ?_ ?_ ?_ ?_ <;> positivity
theorem phi_nonneg : 0 ≤ phi := div_nonneg (by positivity) (by norm_num)
theorem Positive.under {v : Gains} (p : Positive v) : Positive (v.under (max · 1) 0) := fun _ _ m μ h => p _ _ m μ h
end Graupel.Proof.Sign
