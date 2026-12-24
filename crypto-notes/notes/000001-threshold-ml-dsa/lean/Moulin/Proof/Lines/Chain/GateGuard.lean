import Common.Hops.Proof.Tools
import Moulin.Proof.Gauss.Core.Guard
import Moulin.Proof.Gauss.Core.GuardMix
import Moulin.Proof.Lines.Chain.Plan
set_option linter.unusedSectionVars false
variable [Moulin.Proof.Lines.Kit]
noncomputable section
namespace Moulin.Proof.Lines.Test
open Classical Shared.Games Common
open Common.Hop (Tools val play)
open Common (Game)
open Common.Hop (avg_le_avg avg_const leaves_map leaves_bind fixed_bind)
open Shared.Gauss.Core.Mix (leaves_fixed leaves_any avg_bind' avg_add avg_mono avg_event fixed_draw)
open scoped ENNReal

theorem on_last (T : Tools) {I Q α σ κ Z : Type} {R : Q → Type} {V : Z → Type} [∀ z, Countable (V z)]
    (ν : (z : Z) → PMF (V z)) (μ : PMF κ) (f : κ → Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ))
    (l l' : α → σ → Prog Z V Bool) (A : I → Prog Q R α) (E : κ → Prop) (Inv : κ → σ → Prop)
    (start : ∀ k, Leaves (fun y => Inv k y.2) (f k)) (keep : ∀ k x s, Inv k s → Leaves (fun y => Inv k y.2) (h x s))
    (same : ∀ k a s, ¬ E k → Inv k s → l a s = l' a s) {d : ℝ} (rare : Shared.Gauss.Numbers.chance μ E ≤ .ofReal d) (hd : 0 ≤ d) :
    (Game.on ν (sample μ >>= f) h l).chance A ≤ (Game.on ν (sample μ >>= f) h l').chance A + d := by
  have F := T.fixes I Q α Z σ R V ν (sample μ >>= f) h l A
  have F' := T.fixes I Q α Z σ R V ν (sample μ >>= f) h l' A
  rw [F.2.1, F'.2.1]
  refine le_trans (F.2.2 _ (play (sample μ >>= f) h l' A) (pure false) 1 (.ofReal d) ENNReal.one_ne_top
    ENNReal.ofReal_ne_top fun g => ?_) (by simp [lazy_pure, hd])
  rw [F.1, F'.1, one_mul, fixed_draw, avg_bind', avg_bind']
  refine le_trans ?_ (add_le_add le_self_add rare)
  rw [← avg_event, ← avg_add]
  refine avg_mono μ fun k => ?_
  have S (p : Prog Q R α) := T.simulates Q α σ σ R (fun x s => fixed g (h x s)) (fun x s => fixed g (h x s))
    (fun a s => fixed g (l a s) true) (fun a s => fixed g (l' a s) true) p
  by_cases e : E k
  · rw [if_pos e]
    refine le_add_left ((avg_mono _ fun y => ?_).trans (avg_const _ 1).le)
    exact (S _).2.2 (fun _ => 1) (fun _ _ => PMF.coe_le_one _ _) (fun _ _ => (avg_const ..).le) _
  · refine le_add_right (avg_le_avg fun y hy => (S _).1 (fun s t => s = t ∧ Inv k s) ?_ ?_ _ _
      ⟨rfl, leaves_fixed g (start k) y hy⟩)
    · rintro a s _ ⟨rfl, i⟩
      rw [same k a s e i]
    · rintro x s _ φ φ' ⟨rfl, i⟩ hφ
      exact avg_le_avg fun y hy => hφ _ _ _ ⟨rfl, leaves_fixed g (keep k x s i) y hy⟩

theorem reply_keeps (code) (x : Chain.Ask) (s : Chain.State) : Leaves (fun y => y.2.A = s.A) (Chain.reply code x s) := by
  cases x with
  | f y => exact leaves_map _ fun _ => rfl
  | opens cls rho =>
    change (if s.named = none then (some s.T, { s with named := some (cls, rho) }) else (none, s)).2.A = s.A
    split_ifs <;> rfl
  | use u =>
    simp only [Chain.reply]
    split
    · exact leaves_map _ fun a => by cases a <;> rfl
    · rfl

theorem guards (T : Tools) : Chain.Guards := fun hM C B => by
  unfold Chain.core
  refine on_last T _ (unif Mat) _ _ _ _ B (fun A => ∃ cls, ¬ Chain.Good cls A) (fun A (σ : Pair × Chain.State) => σ.2.A = A)
    (fun A => ?_) (fun A x σ i => ?_) (fun A o σ good i => ?_) hM (by unfold Chain.eMatrix; positivity)
  · exact leaves_any _ fun s => rfl
  · exact leaves_bind (reply_keeps _ x σ.2) fun y e => e.trans i
  · have all (cls : Class) : Chain.Good cls σ.2.A := by
      by_contra e
      exact good ⟨cls, i ▸ e⟩
    simp only [all, implies_true]

end Moulin.Proof.Lines.Test
