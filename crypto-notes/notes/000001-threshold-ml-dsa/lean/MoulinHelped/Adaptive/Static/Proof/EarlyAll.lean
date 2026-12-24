-- Counterpart under static corruption: `MoulinHelped.Proof.EarlyAll`.
import MoulinHelped.Adaptive.Static.Proof.EarlyFix
import MoulinHelped.Adaptive.Static.Proof.EarlyGive
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.Check.Early (Mix)
open scoped ENNReal
variable {G : Setup} {U : Above G} (ρ : Task G → Plan)

theorem late_dith (μ : Mode G (Laws U)) (hμ : ∀ w a, μ.dither w a = U.pick (nth <$> each 64 fun _ => dither a.transcript.task.roundingRow))
    (k : ℕ) (T : Table G) {D : Finset (Party G)} {j : Party G} (hj : j ∉ D) (v : Party G → Fin 64 → Pair) :
    DrawsLate ρ (seatDith j) (World.DrewAt k j) (μ.givenOn k T D v) fun x => μ.givenOn k T (insert j D) (Function.update v j x) where
  stay w x y _ g m := drew_grows (moves_grows ρ g) m
  mix x w s hw := by
    cases x with
    | reply c r p =>
      rcases hh : w.hears c r p with _ | (z | f)
      · have e (μ : Mode G (Laws U)) := answer_reply_none ρ μ w hh
        simp only [e]; exact .same _
      · obtain ⟨a, ha⟩ := hears_run hh
        have e (μ : Mode G (Laws U)) := answer_reply_word ρ μ w ha hh
        simp only [e]; exact .same _
      · obtain ⟨a, ha⟩ := hears_run hh
        have e (μ : Mode G (Laws U)) : answer ρ μ (.reply c r p) w =
            w.drawn μ ⟨a.transcript.task, r :: a.transcript.past⟩ >>= replyRest μ c a r p f := answer_reply ρ μ w ha hh
        simp only [e]
        exact mix_dith ρ μ hμ k T hj v hw ha s
    | _ => exact .same _
theorem early_of (hK : Keeps) : Early' := by
  intro G α ρ U pay A s hG hρ _ stop aim n k
  show worth ρ (mode' ρ U stop aim n) pay A s = avg drawLaw fun ω => worth ρ ((mode' ρ U stop aim n).given k ω) pay A s
  rw [(late_table ρ (mode' ρ U stop aim n) (fun _ => rfl) k).worth hK hG hρ pay A s, drawLaw_eq, avg_bind]
  refine congrArg _ (funext fun T => ?_)
  have all (D : Finset (Party G)) : worth ρ ((mode' ρ U stop aim n).fixT k T) pay A s =
      avg early_dithLaw fun v => worth ρ ((mode' ρ U stop aim n).givenOn k T D v) pay A s := by
    induction D using Finset.induction_on with
    | empty => simp only [givenOn_empty]; exact (mean_const _ _).symm
    | insert j D hj ih =>
      refine ih.trans (Eq.trans ?_ (each_redraw seatDith j _))
      exact congrArg _ (funext fun v => (late_dith ρ (mode' ρ U stop aim n) (fun _ _ => rfl) k T hj v).worth hK hG hρ pay A s)
  rw [all univ, MoulinMajority.Check.Post.avg_map']
  simp only [givenOn_univ]
end MoulinHelped.Adaptive
