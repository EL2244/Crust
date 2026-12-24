import Flurry.Proof.Top
import Common.Prog
import Common.Oracle
import Common.MLDSA
import Common.OracleGames.Proof.Chains
import Common.OracleGames.Statement.Rules
import Common.OracleGames.Proof.RuleTop
import Common.OracleGames.Proof.RulePass
import Common.OracleGames.Statement.Relay
import Common.OracleGames.Proof.RelayTop
import Common.Basic
import Common.OracleGames.Statement.Base
import Common.OracleGames.Statement.Hide
/-! # Budgets hold in the game -/
noncomputable section
open Common
namespace Flurry
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q Q' Z α β σ : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type}
namespace Top

theorem leaves_then {P : α → Prop} {P' : β → Prop} {p : Prog Z V α} {f : α → Prog Z V β} (hp : Leaves P p)
    (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (p >>= f) := by
  induction p with
  | ret a => exact hf a hp
  | draw _ k ih => exact fun b => ih b (hp b)
  | ask _ k ih => exact fun b => ih b (hp b)
theorem leaves_all (p : Prog Z V α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw _ k ih => exact ih
  | ask _ k ih => exact ih
theorem leaves_served {I : σ → Prop} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    (step : ∀ x s, I s → Leaves (fun r => I r.2) (h x s)) (p : Prog Q R α) :
    ∀ s, I s → Leaves (fun r => I r.2) (p.serve h s) := by
  induction p with
  | ret a => exact fun _ hs => hs
  | draw _ k ih => exact fun s hs b => ih b s hs
  | ask x k ih => exact fun s hs => leaves_then (step x s hs) fun r hr => ih r.1 r.2 hr
theorem lazy_never (ν : (z : Z) → PMF (V z)) {p : Prog Z V Prop} (h : Leaves (fun a => ¬ a) p) (T) :
    lazy ν p T True = 0 := by
  induction p generalizing T with
  | ret a => exact PMF.pure_apply_of_ne _ _ fun e => h (e ▸ trivial)
  | draw _ k ih => simp only [lazy, PMF.bind_apply, ih _ (h _), mul_zero, tsum_zero]
  | ask z k ih =>
    rw [lazy]; split
    · exact ih _ (h _) _
    · simp only [PMF.bind_apply, ih _ (h _), mul_zero, tsum_zero]
/-- No run of a guarded code ends in an event that the invariant excludes. -/
theorem safe_never (hK : Keeping) (few : #G.C < G.T) (pk : 0 < G.P) {W : Mem G → Prop} (hW : ∀ s, s.Inv → ¬ W s)
    (c : Mat → MidCode G) (𝒜 : Attacker G) : safe c (fun _ _ s => W s) 𝒜 = 0 := by
  obtain ⟨I, hI⟩ := hK G few pk
  refine lazy_never _ (leaves_then (leaves_all _) fun A _ => leaves_then (leaves_all _) fun s _ =>
    leaves_then (leaves_all _) fun rho _ => leaves_then (leaves_served (I := fun s : Mem G × Mid G => I s.1)
      (fun x s hs => hI.step _ _ _ (c A) rho A x s hs) _ _ hI.start) fun r hr => ?_) _
  refine leaves_then (P := fun y : (Mem G → Mid G → Prop) × Mid G => ∀ K, ¬ y.1 r.2.1 K) ?_ fun y hy => hy y.2
  exact leaves_then (leaves_all _) fun _ _ => leaves_then (leaves_all _) fun _ _ _ h => hW _ (hI.inv _ hr) h.2
theorem sure_of (hX : Split) (hO : Collides) (hH : Pairs) (hR : Rebases) (hT : Tags) (hG : Guards) (hK : Keeping) :
    Sure ∧ OneRow := by
  refine ⟨fun G few pk 𝒜 qS qD v r hs hr => ?_, fun G few pk 𝒜 qS qD v r hs hr => ?_⟩ <;>
    refine front 𝒜 hX hO hH hR hT hG _ hs (resists hr ..) le_rfl le_rfl ?_
  · rw [safe_never hK few pk fun _ h => h.safe]; exact chains.1 _ _ _ (by simp)
  · rw [safe_never hK few pk]
    · exact chains.1 _ _ _ (by simp)
    · rintro s h ⟨κ, κ', k, k', hk, hk', e, ne⟩
      obtain ⟨x, hx, gx, -⟩ := (h.keys κ k hk).2.2.2.2.2.2.1
      obtain ⟨x', hx', gx', -⟩ := (h.keys κ' k' hk').2.2.2.2.2.2.1
      have := h.opened.2.2.1 _ hx _ hx' e
      exact ne (gx.2.1.symm.trans ((congrArg Opening.D this).trans gx'.2.1))

/-! ## Counts -/
variable {o : Q → Bool}
theorem calls_law {p : Prog Q R α} {n : ℕ} (h : p.Calls o n) : Law.Calls o p n := by
  induction p generalizing n with
  | ret a => trivial
  | draw p k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
end Top
end Flurry
