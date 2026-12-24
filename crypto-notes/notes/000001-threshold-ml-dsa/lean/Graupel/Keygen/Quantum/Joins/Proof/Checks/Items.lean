import Graupel.Keygen.Quantum.Proof.Ideal.Tables
import Graupel.Keygen.Joins.Proof.Engine.Items
/-! # Before any later game: a false upload passes the checks with small chance, for every program -/
noncomputable section
namespace Graupel.Keygen.Whole.Joins.Runs.Every
open Classical Finset Function Common _root_.Graupel.Keygen.Joins _root_.Graupel.Keygen.Whole.Order Unread
open Checks (P' Upload Bits Weights Shown)
open Late (late_seen)
open Items (Slips early late_two eq_of_seen mean_redraw)
open Quantum.Ideal (fill)
open scoped ENNReal
variable {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {D α γ : Type} {F : After D α} {lift : Party → RQ} {L : Lead} {R : Others}
  {ω : Fin 4 → Coin} {U : Upload layout} {b : Bits} {t : Answers} {g : Coin → Bits} {g' : Coin → Weights layout}
  {p : Prog (Call F ⊕ Names) (Tamper.Named (Call.Ans F) Names) γ} {u : Stage F × Answers} {β β' : ℝ≥0∞}

def ItemCheck : Prop := ∀ T N C loads (D α : Type) (F : After D α) A, Fit T N C →
  overall T N C loads F A (fun κ f ω R r => ind (FalseItem T N C (real κ f) ω R r.2)) ≤
    .ofReal (2 ^ (-136.26 : ℝ) + 2 ^ (-133.88 : ℝ) + 2 / 2 ^ 230)
/-- The coin of round 27 is read late. -/
theorem second (H : Orders) (H' : Tested) (fit : Fit T N C) (held : ∀ d, t (.inr (.claims d)) = some (g' d))
    (hu : ∀ d, Past T N C loads L R (update ω 2 d) U b u) (grown : Grows t u.2)
    (hβ : ∀ S, mean (unif Coin) (fun d => ind (Slips T U b S (g' d))) ≤ β') :
    mean (unif Coin) (fun d => chance T N C loads lift L R (update ω 2 d) p u) ≤ β' := by
  have opened (d) (p : Prog _ _ γ) (u : Stage F × Answers) (hu : Past T N C loads L R (update ω 2 d) U b u) (grown : Grows t u.2)
      (op : Sent N C 27 u.1.2.1) : chance T N C loads lift L R (update ω 2 d) p u ≤ ind (Slips T U b (u.1.2.1.at N C 27).shown (g' d)) :=
    chance_last H H' fit hu op (by rw [update_self]; exact grown _ _ (held d))
  by_cases op : Sent N C 27 u.1.2.1
  · exact (mean_mono _ fun d _ => opened d p u (hu d) grown op).trans (hβ _)
  refine late_seen (h := fun d => served T N C loads F (L.whole (update ω 2 d) R) lift) (o := fun _ => false)
    (Inv := fun d u => Past T N C loads L R (update ω 2 d) U b u ∧ Grows t u.2) (Op := fun u => Sent N C 27 u.1.2.1)
    (π := fun u => (known u.1, u.2)) (Φ := fun _ _ => β') (Ψ := fun d _ y => ind (Slips T U b (y.1.2.at N C 27).shown (g' d)))
    (fun d x u hu r hr => ⟨past_step H fit x u hu.1 r hr, hu.2.trans (later_step x u hu.1.1 r hr).2.2⟩)
    (fun x u hu op d d' => served_seen x u (agree (hu d).1.1 (by omega) (by omega) op rfl fun k _ ne => ?_))
    (fun _ _ _ _ _ _ => (mean_const ..).le) (fun _ _ _ => hβ _) (fun d p _ u _ hu op => opened d p u hu.1 hu.2 op)
    (fun a _ u hu op => ?_) (Prog.Calls.none p 0).law (fun d => ⟨hu d, grown⟩) op
  · have : k ≠ 2 := fun e => ne (e ▸ rfl)
    exact (update_of_ne this ..).trans (update_of_ne this ..).symm
  · exact mean_le _ fun d _ => (event_shut H fit (hu d).1.1 (by omega) (by omega) op).le.trans zero_le
/-- The coin of round 25 is read late. -/
theorem first (H : Orders) (H' : Tested) (fit : Fit T N C) (held : ∀ c, t (.inr (.projection c)) = some (g c))
    (held' : ∀ d, t (.inr (.claims d)) = some (g' d)) {bad : Upload Whole.layout → Bits → Prop}
    (hβ : ∀ U, mean (unif Coin) (fun c => ind (bad U (g c))) ≤ β)
    (hβ' : ∀ U b, ¬ bad U b → ∀ S, mean (unif Coin) (fun d => ind (Slips T U b S (g' d))) ≤ β')
    (hu : ∀ c d, Good T N C loads (L.whole (update (update ω 1 c) 2 d) R) u) (grown : Grows t u.2) (op : ¬ Sent N C 25 u.1.2.1) :
    mean (unif Coin) (fun c => mean (unif Coin) fun d => chance T N C loads lift L R (update (update ω 1 c) 2 d) p u) ≤ β + β' := by
  refine late_two (h := fun c d => served T N C loads F (L.whole (update (update ω 1 c) 2 d) R) lift) (o := fun _ => false)
    (Inv := fun c d u => Good T N C loads (L.whole (update (update ω 1 c) 2 d) R) u ∧ Grows t u.2) (Op := fun u => Sent N C 25 u.1.2.1)
    (π := fun u => (known u.1, u.2)) (Φ := fun _ _ => β + β') (Ψ := fun c _ y => ind (bad (early T N C L R y.1.2) (g c)) + β')
    (fun c d x u hu r hr => ⟨good_step H fit x u hu.1 r hr, hu.2.trans (later_step x u hu.1 r hr).2.2⟩)
    (fun x u hu op c c' d => served_seen x u (agree (hu c d).1 (by omega) (by omega) op rfl fun k l ne => ?_))
    (fun x u hu op c d d' => eq_of_seen (fun r hr => not_sent_zero fit (good_step H fit x u (hu c d).1 r hr))
      (fun r hr => not_sent_zero fit (good_step H fit x u (hu c d').1 r hr))
      (served_seen x u (agree (hu c d).1 (by omega) (by omega) op rfl fun k l _ => ?_)))
    (fun _ _ _ _ _ _ => (mean_const ..).le) (fun _ u => ?_) (fun c p _ u _ hu op => ?_)
    (fun c d a u hu op => event_shut H fit hu.1 (by omega) (by omega) op) (Prog.Calls.none p 0).law (fun c d => ⟨hu c d, grown⟩) op
  · obtain rfl : k = 0 := by omega
    rfl
  · have : k ≠ 2 := by omega
    exact (update_of_ne this ..).trans (update_of_ne this ..).symm
  · rw [mean_add_const]; exact add_le_add (hβ _) le_rfl
  · by_cases e : bad (early T N C L R u.1.2.1) (g c)
    · exact (mean_le_one _ fun _ => mean_le_one _ fun _ => ind_le_one _).trans ((ind_pos e).ge.trans le_self_add)
    · refine le_trans (second (ω := update ω 1 c) H H' fit held' (fun d => ⟨(hu d).1, op, rfl, ?_⟩) (hu 0).2 (hβ' _ _ e)) le_add_self
      rw [update_of_ne (by decide), update_self]
      exact (hu d).2 _ _ (held c)
theorem itemCheck (H : Orders) (H' : Tested) (split : Quantum.Ideal.Splits) : ItemCheck := fun T N C loads D α F A fit => by
  refine mean_le _ fun κ _ => mean_le _ fun f _ => (mean_comm ..).le.trans (mean_le _ fun R _ => ?_)
  simp only [fun ω => mean_outcome (lift := 0) A (fun _ => none) (real κ f) ω R fun s => ind (FalseItem T N C (real κ f) ω R s)]
  rw [mean_redraw 2, mean_redraw 1]
  refine mean_le _ fun ω _ => ?_
  obtain ⟨I, J, both⟩ := split T (Nat.zero_lt_of_lt fit.2.2) (fit.1.trans fit.2.1) H'.1
  choose item both using both
  obtain ⟨β, most, small⟩ := I.best
  obtain ⟨β', most', small'⟩ := J.best
  let run (t : Answers) := mean (unif Coin) fun c => mean (unif Coin) fun d => chance T N C loads 0 (real κ f) R (update (update ω 1 c) 2 d) (A ())
    ((none, (real κ f).start N C R, firstRest F), t)
  have sooner (t : Answers) (z) (h : t z = none) : run t = mean (dist z) fun a => run (Whole.Items.put t z a) :=
    (mean_congr _ fun c _ => (mean_congr _ fun d _ => served_early (A ()) (_, t) h _).trans (mean_comm ..)).trans (mean_comm ..)
  obtain ⟨W, full, off, draw⟩ := fill (V := Two Oracle.Ans Stream.Ans) (e := fun c : Coin => .inr (.projection c))
    (fun _ _ e => Stream.projection.inj (Sum.inr.inj e)) (fun _ a => a) (fun _ => none) fun _ => rfl
  refine (draw run fun t c h => sooner t _ h).trans_le (le_trans (mean_mono _ (g' := fun g => β g + (2 ^ (-133.88 : ℝ) + .ofReal (1 / 2 ^ 230)))
    fun g _ => ?_) ?_)
  · obtain ⟨W', full', off', draw'⟩ := fill (V := Two Oracle.Ans Stream.Ans) (e := fun c : Coin => .inr (.claims c))
      (fun _ _ e => Stream.claims.inj (Sum.inr.inj e)) (fun _ a => a) (W g) fun _ => off g _ fun _ => nofun
    refine (draw' run fun t c h => sooner t _ h).trans_le (le_trans (mean_mono _ (g' := fun g' => β g + β' g') fun g' _ => ?_) ?_)
    · refine first H H' fit (fun c => (off' g' _ fun _ e => by cases e).trans (full g c)) (full' g') (bad := fun U => I.bad (item U))
        (fun U => most g _) (fun U b e S => ?_) (fun c d => good_start H fit _ R _) (.refl _) (not_sent_start fit _ R 25)
      obtain ⟨z, hz⟩ := both U b e S
      exact (mean_ind_mono _ fun d _ => hz _).trans (most' g' z)
    · rw [mean_add, mean_const]; exact add_le_add le_rfl small'
  · rw [mean_add_const]
    refine (add_le_add small le_rfl).trans_eq ?_
    rw [show (2 / 2 ^ 230 : ℝ) = 1 / 2 ^ 230 + 1 / 2 ^ 230 by ring, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_rpow_of_pos two_pos, ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
    ring
end Graupel.Keygen.Whole.Joins.Runs.Every
