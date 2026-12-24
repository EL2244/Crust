import Common.Hops.Proof.Eval
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Proof.Core.Seed.Until
open Common.Hop
noncomputable section
namespace Rime.Seeds
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {I Q α β σ Z : Type} {R : Q → Type} {V : Z → Type} (g : (z : Z) → V z) (watch : Z → Bool)

theorem logger_avg (p : Prog Z V β) (F : β → ℝ≥0∞) : ∀ l,
    avg (fixed g (p.serve (logger watch) l)) (fun r => F r.1) = avg (fixed g p) F := by
  induction p with
  | ret a => exact fun l => (avg_pure ..).trans (avg_pure ..).symm
  | draw q k ih => exact fun l => (avg_bind' ..).trans ((congrArg _ (funext fun b => ih b l)).trans (avg_bind' ..).symm)
  | ask z k ih => exact fun l => ih _ _
theorem logger_grows (p : Prog Z V β) : ∀ l, ∀ r ∈ (fixed g (p.serve (logger watch) l)).support, ∀ a ∈ l, a ∈ r.2 := by
  induction p with
  | ret a => intro l r hr; obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact fun _ h => h
  | draw q k ih => intro l r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b l r hb
  | ask z k ih =>
    intro l r hr a ha
    refine ih _ _ r hr a ?_
    split_ifs
    exacts [List.mem_cons_of_mem _ ha, ha]
variable (h : (x : Q) → σ → Prog Z V (R x × σ))
  (rare : (z : Z) → Set (V z))
def Rare (l : Seen V) : Prop := ∃ a ∈ l, a.2 ∈ rare a.1

theorem calls_lower {c : Z → Bool} {p : Prog Z V β} : ∀ {n}, Law.Calls c p n → Law.Calls (onSide c) (lower p) n := by
  induction p with
  | ret a => exact fun _ => trivial
  | draw q k ih => exact fun h b m => ih b (h b m)
  | ask z k ih => exact fun h => ⟨h.1, fun r => ih r (h.2 r)⟩
end Rime.Seeds
