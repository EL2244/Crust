import Rime.Mldsa87.Proof.BoxGiven
import Rime.Mldsa87.Proof.EndSpec
import Rime.Proof.Box.Guard
open Common.Hop Rime.Constants Rime.Lemmas.OneRound
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
namespace Ends
variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn)
instance countable (z : Cell ρ T) : Countable (z.Ans Cn) := by cases z <;> infer_instance

def coins (ρ : Row) (real : Bool) : PMF ((Key × Mat) × Vec 8 Fq) :=
  (unif (Key × Mat)).bind fun i => (if real then ρ.dist.exact.map (image i.2) else unif _).map (i, ·)
def opening (guard : Bool) (k : (Key × Mat) × Vec 8 Fq) : State ρ T :=
  blank k.1.1 k.1.2 (fun _ => k.2) (guard && decide (¬ Lat.Good ρ.V k.1.2))
theorem world_eq (real guard : Bool) (m : Mode) (w : Win) (B : Caller ρ T) : (world T O real guard m w).chance B =
    (Game.on (Cell.law (Cn := Cn)) (sample (coins ρ real) >>= fun k => pure (k.1, opening (T := T) guard k)) (answer O m)
      (ending O m w)).chance B := by
  have e (g : (z : Cell ρ T) → z.Ans Cn) : fixed g (sample (coins ρ real) >>= fun k => (pure (k.1, opening (T := T) guard k) : X ρ T Cn _)) =
      fixed g (do
        let i ← sample (unif (Key × Mat)); let t ← sample (if real then ρ.dist.exact.map (image i.2) else unif _)
        pure (i, (blank i.1 i.2 (fun _ => t) (guard && decide (¬ Lat.Good ρ.V i.2)) : State ρ T))) := by
    simp only [_root_.Rime.Core.Mix.fixed_draw, coins, PMF.bind_bind, PMF.bind_map]; rfl
  refine le_antisymm (on_le _ (fun _ s t => s = t) (fun g f f' h => ?_) ?_ ?_ B) (on_le _ (fun _ s t => s = t) (fun g f f' h => ?_) ?_ ?_ B)
  · rw [← e]; exact _root_.Rime.Core.Mix.avg_mono _ fun y => h _ _ _ rfl
  · rintro g x s _ f f' rfl h; exact _root_.Rime.Core.Mix.avg_mono _ fun y => h _ _ _ rfl
  · rintro g a s _ rfl; exact le_rfl
  · rw [e]; exact _root_.Rime.Core.Mix.avg_mono _ fun y => h _ _ _ rfl
  · rintro g x s _ f f' rfl h; exact _root_.Rime.Core.Mix.avg_mono _ fun y => h _ _ _ rfl
  · rintro g a s _ rfl; exact le_rfl
theorem lost_stays (m : Mode) (x : Call ρ T) (s : State ρ T) (h : s.lost) :
    Leaves (fun r => r.2.lost = true) (answer O m x s) := by
  cases x with
  | deal rest => simp only [answer]; split_ifs <;> exact h
  | plant tk a => simp only [answer]; split <;> (try split_ifs) <;> exact h
  | peek tk mu i =>
    simp only [answer]; split
    · rw [if_neg fun c => c.1 h]; exact h
    · exact h
  | _ => exact leaves_map _ fun _ => h
theorem ending_false (m : Mode) (w : Win) (o : Dig × Bytes) (s : State ρ T) (h : s.lost) :
    Leaves (fun b => b = false) (ending O m w o s) := by
  unfold ending
  cases s.dealt with
  | none => exact rfl
  | some t =>
    refine leaves_bind (leaves_true _) fun r _ => ?_
    cases r with
    | none => exact rfl
    | some x =>
      cases w with
      | given => exact decide_eq_false fun c => by simp [h] at c
      | unset => exact leaves_map _ fun _ => by simp [h]
theorem lost_ends (g : (z : Cell ρ T) → z.Ans Cn) (m : Mode) (w : Win) (o : Dig × Bytes) (s : State ρ T) (h : s.lost) :
    fixed g (ending O m w o s) true = 0 := by
  refine PMF.apply_eq_zero_iff _ _ |>.2 fun hb => ?_
  have := _root_.Rime.Core.Mix.leaves_fixed g (ending_false O m w o s h) true hb
  exact absurd this (by decide)
theorem guards_one (real : Bool) (m : Mode) (w : Win) (B : Caller ρ T) :
    (world T O real true m w).chance B ≤ (world T O real false m w).chance B := by
  rw [world_eq, world_eq]
  refine _root_.Rime.Core.Mix.on_lost _ _ _ _ _ _ _ B (·.lost) (fun k => ?_)
    (fun g x t h => _root_.Rime.Core.Mix.leaves_fixed g (lost_stays O m x t h)) fun g a t h => lost_ends O g m w a t h
  by_cases h : Lat.Good ρ.V k.1.2 <;> simp [opening, blank, h]
theorem rare_coins (G : Given) (real : Bool) (hV : 7000000 ≤ (ρ.V : ℝ)) :
    chance (coins ρ real) (fun k => ¬ Lat.Good ρ.V k.1.2) ≤ .ofReal (1 / 2 ^ 3799) := by
  have e' : chance (coins ρ real) (fun k => ¬ Lat.Good ρ.V k.1.2) =
      Common.avg (unif Key) fun _ => Common.avg (unif Mat) fun A => @ite ℝ≥0∞ (¬ Lat.Good ρ.V A) (propDecidable _) 1 0 := by
    rw [← _root_.Rime.Core.Mix.avg_event, coins, _root_.Rime.Core.Mix.avg_bind', _root_.Rime.Core.Mix.avg_pair]
    refine congrArg _ (funext fun r => congrArg _ (funext fun A => ?_))
    rw [_root_.Rime.Core.Mix.avg_map']
    exact avg_const _ (@ite ℝ≥0∞ (¬ Lat.Good ρ.V A) (propDecidable _) 1 0)
  rw [e', avg_const]
  have r := G.rare ρ.V hV
  rw [show (1 / 2 ^ 3799 : ℝ) = 2⁻¹ ^ 3799 by rw [one_div, inv_pow], ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  exact le_of_eq_of_le rfl r
theorem guards_two (G : Given) (hV : 7000000 ≤ (ρ.V : ℝ)) (real : Bool) (m : Mode) (w : Win) (B : Caller ρ T) :
    (world T O real false m w).chance B ≤ (world T O real true m w).chance B + 1 / 2 ^ 3799 := by
  rw [world_eq, world_eq]
  have same (k : (Key × Mat) × Vec 8 Fq) (h : ¬ ¬ Lat.Good ρ.V k.1.2) : opening (ρ := ρ) (T := T) false k = opening true k := by
    simp only [opening, not_not.1 h, not_true_eq_false, decide_false, Bool.and_false]
  have d0 : (0 : ℝ) ≤ 1 / 2 ^ 3799 := div_nonneg zero_le_one (pow_nonneg zero_le_two _)
  exact _root_.Rime.Core.Mix.on_differ Cell.law (coins ρ real) Prod.fst (opening false) (opening true) (answer O m)
    (ending O m w) B (fun k => ¬ Lat.Good ρ.V k.1.2) (1 / 2 ^ 3799) same (rare_coins G real hV) d0
end Ends
theorem guards (G : Given) : Guards := by
  intro ρ T Cn _ _ O B fine _ _ _ real m w
  have hV : 46000000 ≤ ρ.V := fine.2.1.1
  have hV' : (7000000 : ℝ) ≤ ρ.V := by exact_mod_cast (show 7000000 ≤ ρ.V by omega)
  exact ⟨Ends.guards_one O real m w B, Ends.guards_two O G hV' real m w B⟩
end Rime.Mldsa87.Ideal
