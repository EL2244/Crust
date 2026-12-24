import Common.Channels.Proof.Switch
import Common.Channels.Proof.Late
import Common.Channels.Proof.Real
import Common.Channels.Proof.BoardStep
import Common.Channels.Proof.Sound
/-! # The steps joined -/
noncomputable section
namespace Common.Channels
open Classical Finset Function Common.Threshold Suite
open scoped ENNReal
variable {τ : Types} [LinearOrder τ.Id] {O : Type} {RO : O → Type} {ρ : Rounds τ.Id} {Γ : Suite ρ} (E : Env O RO)

/-- The program with the oracles answered inside, from the state `e`. -/
def inside : Around O RO Γ Prop → E.σ → Prog (Core Γ) Core.Ans Prop
  | .ret a, _ => .ret a
  | .draw p k, e => .draw p fun b => inside (k b) e
  | .ask (.inl x) k, e => .draw (E.answer x e) fun r => inside (k r.1) r.2
  | .ask (.inr y) k, e => .ask y fun r => inside (k r) e
theorem win_inside {σ : Type} (h : (x : Core Γ) → σ → Draws (x.Ans × σ)) (Z : Around O RO Γ Prop) (e : E.σ) (s : σ) :
    win (beside E h) Z (e, s) = win (lawOf h) (inside E Z e) s := by
  induction Z generalizing e s with
  | ret a => rw [inside, win_ret, win_ret]
  | draw p k ih => simp only [inside, win_draw, ih]
  | ask x k ih => cases x <;> simp only [inside, win_draw, win_ask, beside, mean_map, ih, lawOf]
theorem spent_inside {Z : Around O RO Γ Prop} {t : ℕ} (h : Z.Spent weight t) (e : E.σ) : (inside E Z e).Spent cost t := by
  induction Z generalizing e t with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (h b) e
  | ask x k ih =>
    rcases x with x | y
    · exact fun r => ih r.1 (h.2 r.1) r.2
    · have c : weight (O := O) (.inr y) = cost y := by rcases y with _ | _ | ⟨_, _ | _ | _⟩ <;> rfl
      exact ⟨c ▸ h.1, fun r => c ▸ ih r (h.2 r) e⟩
theorem calls_inside {Z : Around O RO Γ Prop} {n : ℕ} (h : Z.Calls isHear n) (e : E.σ) : (inside E Z e).Calls hears n := by
  induction Z generalizing e n with
  | ret a => trivial
  | draw p k ih => exact fun b => ih b (h b) e
  | ask x k ih =>
    rcases x with x | y
    · exact fun r => ih r.1 (h.2 r.1) r.2
    · have c : isHear (O := O) (.inr y) = hears y := by cases y <;> rfl
      exact ⟨c ▸ h.1, fun r => c ▸ ih r (h.2 r) e⟩
theorem coreBound : CoreBound E Γ := fun bad Z t n ht hn => by
  rw [chance, chance, ← mean_add_const]
  refine mean_mono _ fun e _ => ?_
  change win (beside E (realCore bad)) Z _ ≤ win (beside E (idealCore bad)) Z _ + _
  rw [win_inside, win_inside]
  have a := (stepReal bad _).trans (stepCommit bad _ t (spent_inside E ht e))
  have b := ((stepLate bad (inside E Z e)).trans (stepPads bad _)).trans ((stepBoard bad _).trans
    (stepSound bad _ t n (spent_inside E ht e) (calls_inside E hn e)))
  refine a.trans ((add_le_add_left b _).trans_eq ?_)
  ring
end Common.Channels
