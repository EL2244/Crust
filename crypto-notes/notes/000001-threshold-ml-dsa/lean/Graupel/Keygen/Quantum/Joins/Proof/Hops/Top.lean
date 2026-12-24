import Graupel.Keygen.Quantum.Joins.Proof.Hops.Clash
import Graupel.Keygen.Quantum.Joins.Proof.Hops.Logs
import Graupel.Keygen.Quantum.Proof.Late.HopTop
import Graupel.Keygen.Quantum.Proof.Opens
/-! # From the real game to the last store, and the claim for one session -/
noncomputable section
namespace Graupel.Keygen.Quantum.Joins
open Classical Finset Function Common Whole Links _root_.Graupel.Keygen.Joins
open Hush
open Common.Channels (win win_le_one)
open scoped ENNReal

set_option exponentiation.threshold 600 in
theorem hops : Hops := fun Λ T N C loads α F A q d k h M l _ u s le => by
  replace u := u.mono le
  let Z : Steps Λ Prop := back (quiet (watched A))
  have w : Acts Late.onSteps q d (h + 9216 * M + 4) fun _ : Unit => Z := by
    refine acts_back ((u.code (c := fun _ => false) (M := 0) (o' := onG) ⟨Unit, fun _ : Unit => pure ((), ()), fun x s => (·, s) <$> call x,
      fun r _ => pure (r.1 ∧ ¬ Late.Clash r.2)⟩ (w₁ := 0) (w := 0) (w₃ := 0) (B := fun _ => True)
      (fun x s hx => ⟨call x, ⟨hx, one_pos, fun _ => trivial⟩, rfl⟩) (fun _ => calls_none _) (fun _ => trivial)
      (fun x s hx _ => ⟨by simpa using hx, fun _ => trivial⟩) fun _ _ _ => trivial).same fun _ => Prog.Same.of_eq ?_)
    refine .trans ?_ (pure_bind ..).symm
    rw [serve_still, bind_map_left, via_self, quiet_eq, quiet_eq]
    exact quiet_bind _ (logged A) fun r => pure (r.1 ∧ ¬ Late.Clash r.2)
  have one := Clash.clashes u s
  rw [← store_quiet] at one
  have fin {b c : Bool} : realParts N C false b c Z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (win_le_one ..)
  have two : (win (store Λ N C) Z (.init Λ, fun _ => none)).toReal ≤ (realParts N C false true false Z).toReal + 128 * M / 2 ^ 256 := by
    refine (ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨fin, by finiteness⟩) ((lays Λ N C _ (by
      simp only [Z, quiet_eq]; exact fresh_quiet _ (fresh_watched l))).trans (Late.tags_le N C _ (n := 128 * M) (by
      simp only [Z, quiet_eq]; exact calls_quiet _ (few_tests s))))).trans_eq ?_
    rw [ENNReal.toReal_add fin (by finiteness)]; simp
  have three := Late.vows_near N C (Late.hides opens) w
  have four : Near _ _ _ 0 := (Real.sqrt_le_sqrt (ENNReal.toReal_mono fin (delays Λ N C _))).trans (Late.plants_le N C Late.splits w)
  rw [show (Late.lastOpen N C · Z) = (Late.lastOpen N C · (watched A)) from funext fun v => win_quiet (Mid.answer N C v) _ _] at four
  have c0 : 0 ≤ (Late.gains q d h M).collide 1 (256 * M) (1 / 2 ^ 512) := by simp only [Late.gains, Gains.quantum]; positivity
  have e0 : 0 ≤ (Late.gains q d h M).hideE 1 0 (1 / 2 ^ 512) := by simp only [Late.gains, Gains.quantum]; positivity
  have x0 : 0 ≤ (Late.gains q d h M).hideX 1 0 (1 / 2 ^ 512) := by simp only [Late.gains, Gains.quantum]; positivity
  have := chains.2.1 _ _ _ _ _ _ _ ENNReal.toReal_nonneg (add_nonneg ENNReal.toReal_nonneg e0) (by positivity) x0
    (chains.1 ((Links.Joins.wire Λ T N C loads F).chance N C A) _ (128 * M / 2 ^ 256 + (Late.gains q d h M).collide 1 (256 * M) (1 / 2 ^ 512))
      (by unfold Late.gains; linarith)) three
  refine chains.2.2.1 _ _ _ _ _ _ _ ?_ ?_ (chains.2.1 _ _ _ _ _ _ _ ENNReal.toReal_nonneg (by positivity) (by positivity)
    (range_nonneg ..) this four)
  · exact add_le_add_right (le_of_eq (by simp only [Late.extra, Late.gains]; ring)) _
  · exact (congrArg (· + _) (zero_add _)).le
theorem onRandom (sims : Simulates) : OnRandom := fun Λ T N C loads O α RO F ρ answers A q d h M l l' u s => by
  have few : Law.Calls orders (A ()) M := Program.Quantum.calls_of_le (by rintro ((_ | _ | _ | _) | _) <;> first | exact fun _ => rfl | nofun) (s ())
  exact (hops Λ T N C loads α _ A q d _ h M l l' (logs Λ T N C loads O α RO F ρ answers A q d h M u few) few (by omega)).trans
    (add_le_add_left (Real.sqrt_le_sqrt (add_le_add_left
      (ENNReal.toReal_le_of_le_ofReal (Env.pr_nonneg ..) (sims Λ T N C loads α _ A l l')) _)) _)
end Graupel.Keygen.Quantum.Joins
