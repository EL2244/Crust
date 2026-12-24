import Seed.Proof.EpochStill
import Seed.Proof.EpochTools

/-! # The challenger's values in the simulator's world

Until the phase goes on, no call reads the signs or the fresh values, and after that the challenger's values stay. -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.KeyForms.Play

open Classical Finset
open Common hiding avg
open scoped ENNReal
open _root_.Seed (chance)
open _root_.Seed.Epoch (avg ind avg_congr avg_const avg_prod avg_put)
open _root_.Seed.Phase _root_.Seed.Phase.Game

variable {Q α St Ω T : Type} {R : Q → Type}

/-- The mean pay g of the last state. -/
def last (h : (x : Q) → St → R x × St) (g : St → ℝ≥0∞) : Prog Q R α → St → ℝ≥0∞
  | .ret _, s => g s
  | .draw p k, s => ∑' b, p b * last h g (k b) s
  | .ask x k, s => last h g (k (h x s).1) (h x s).2
theorem law_last (h : (x : Q) → St → R x × St) (E : St → Prop) (p : Prog Q R α) (s : St) :
    ((lawWith (fun x s => .pure (h x s)) p s).map fun r => E r.2) True = last h (fun σ => ind (E σ)) p s := by
  induction p generalizing s with
  | ret a =>
    simp only [lawWith, last, PMF.pure_map, PMF.pure_apply, ind]
    by_cases hE : E s <;> simp [hE]
  | draw q k ih => simp only [lawWith, last, PMF.map_bind, PMF.bind_apply, ih]
  | ask x k ih => simp only [lawWith, last, PMF.pure_bind, ih]
theorem chance_last [Fintype Ω] [Nonempty Ω] (h : Ω → (x : Q) → St → R x × St) (s : St) (p : Prog Q R α)
    (E : Ω → St → Prop) :
    chance h s p (fun _ ω σ => E ω σ) = (avg Ω fun ω => last (h ω) (fun σ => ind (E ω σ)) p s).toReal := by
  unfold chance avg
  congr 1
  rw [PMF.bind_apply, tsum_fintype, div_eq_mul_inv, mul_comm, mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  rw [PMF.uniformOfFintype_apply, law_last (h ω) (E ω)]
theorem avg_tsum [Fintype T] {β : Type} (p : PMF β) (f : T → β → ℝ≥0∞) :
    (avg T fun t => ∑' b, p b * f t b) = ∑' b, p b * avg T (f · b) := by
  simp only [avg, div_eq_mul_inv, ← mul_assoc, ENNReal.tsum_mul_right, mul_sum]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
theorem avg_last [Fintype T] (h : (x : Q) → St → R x × St) (g : T → St → ℝ≥0∞) (p : Prog Q R α) (s : St) :
    (avg T fun t => last h (g t) p s) = last h (fun σ => avg T (g · σ)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => simp only [last, avg_tsum, ih]
  | ask x k ih => exact ih _ _

variable {F : Type} [Field F] {A : Kinds} {K G Col I V Dg Tl Root : Type} {k f : ℕ}
  {w : Game F A K G Col I V Dg Tl Root k f} [Fintype V] [Fintype Col] [Fintype F] [Fintype K] [Fintype G] [Nonempty G]
  [Fintype I] [Fintype Tl]

def host (z : w.Draws) (x : w.Call) (σ : w.State) : x.Reply × w.State := (reply z σ false x, step z σ false x)
/-- The pay φ on the challenger's values, and 0 without them. -/
abbrev pay (φ : (V → F) → ℝ≥0∞) (σ : w.State) : ℝ≥0∞ := σ.secret.join.elim 0 φ

theorem last_set (z : w.Draws) (φ) (p : w.Adversary α) {σ : w.State} (h : σ.secret ≠ none) :
    last (host z) (pay φ) p σ = pay φ σ := by
  induction p generalizing σ with
  | ret a => rfl
  | draw q k ih => simp only [last, ih _ h, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | ask x k ih =>
    have e : (host z x σ).2.secret = σ.secret := secret_step (z := z) false x h
    exact (ih _ (e ▸ h)).trans (by rw [pay, pay, e])

theorem still_here {e : w.Draws} {σ : w.State} {x} (h : ¬ Trig e σ x) (hs : σ.secret = none) :
    (∀ fl fr, host (redraw e fl fr) x σ = host e x σ) ∧ (host e x σ).2.secret.join = none := by
  change _ ∧ (step e σ false x).secret.join = none
  cases x
  case round j x =>
    refine ⟨fun fl fr => ?_, ?_⟩
    · have eb : before (redraw e fl fr) σ false j x = before e σ false j x := by
        rw [before_still h, before_still (e := redraw e fl fr) h]; rfl
      simp only [host, reply, step, eb]; rfl
    · rw [step, secret_record, before_still h]
      split_ifs
      · rfl
      · rw [hs]; rfl
  all_goals refine ⟨fun _ _ => rfl, ?_⟩; simp only [step]; (try split_ifs) <;> exact congrArg _ hs

theorem moved {e : w.Draws} {σ : w.State} {x} (h : Trig e σ x) : ∃ a, ∀ fl fr,
    (step (redraw e fl fr) σ false x).secret = some (some (target (redraw e fl fr) a)) := by
  obtain ⟨j, y, m, o, rfl, h1, h2, h3, h4⟩ := h
  refine ⟨family σ m 0, fun fl fr => ?_⟩
  rw [step, secret_record, before, show out (redraw e fl fr) σ j y = _ from h1]
  dsimp only
  rw [if_pos ⟨h2, h3⟩, goOn, if_neg (not_lt.2 h4)]
  rfl

theorem target_squares (z : w.Draws) (a) : w.squaresOf (target z a) = w.squaresOf a := funext fun s => by
  unfold squaresOf
  cases e : w.base.square s with
  | none => rfl
  | some v =>
    rw [Option.map_some, Option.map_some, target, if_pos ⟨s, e⟩]
    split
    · rw [neg_sq]
    · rfl

/-- Two pays with one mean over the signs and fresh values, whatever the run's own values, have one mean in the game. -/
theorem same_pay {φ ψ : (V → F) → ℝ≥0∞} (h : ∀ (e : w.Draws) a,
    (avg ((V → Bool) × (V → F)) fun c => φ (target (redraw e c.1 c.2) a)) =
      avg ((V → Bool) × (V → F)) fun c => ψ (target (redraw e c.1 c.2) a)) (p : w.Adversary α) :
    (avg w.Draws fun z => last (host z) (pay φ) p w.init) = avg w.Draws fun z => last (host z) (pay ψ) p w.init := by
  have put := fun g => avg_put (T := w.Draws) (fun e => (e.flip, e.fresh)) (fun e c => redraw e c.1 c.2) (fun _ _ => rfl)
    (fun _ _ => rfl) g
  rw [← put, ← put fun z => last (host z) (pay ψ) p w.init]
  refine avg_congr fun e => ?_
  generalize hσ : w.init = σ
  replace hσ : σ.secret = none := hσ ▸ rfl
  induction p generalizing σ with
  | ret a => simp only [last, pay, hσ]; rfl
  | draw q k ih => simp only [last, avg_tsum, ih _ σ hσ]
  | ask x k ih =>
    by_cases t : Trig e σ x
    · obtain ⟨a, ha⟩ := moved t
      have : ∀ χ (c : (V → Bool) × (V → F)), last (host (redraw e c.1 c.2)) (pay χ) (.ask x k) σ =
          χ (target (redraw e c.1 c.2) a) := fun χ c =>
        (last_set _ χ (k _) (σ := step (redraw e c.1 c.2) σ false x) (by rw [ha]; nofun)).trans (by rw [pay, ha]; rfl)
      simp only [this, h]
    · obtain ⟨s1, s2⟩ := still_here t hσ
      simp only [last, s1]
      by_cases n : (host e x σ).2.secret = none
      · exact ih _ _ n
      · exact avg_congr fun c => (last_set _ _ _ n).trans (Eq.trans (by rw [pay, pay, s2]; rfl) (last_set _ _ _ n).symm)

end Refine.Seed.KeyForms.Play
