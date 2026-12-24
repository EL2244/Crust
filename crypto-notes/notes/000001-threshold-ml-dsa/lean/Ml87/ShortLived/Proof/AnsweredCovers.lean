import Ml87.ShortLived.Statement.Answered
import Ml87.ShortLived.Proof.Ends
-- A copy of `ShortLived.Proof.AnsweredCovers` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # A win of the one-signer game is a win when only answered sessions count -/
noncomputable section
namespace ShortLived.Answered
open Common Common.KeyOnly ShortLived Classical Finset Function
variable {S : Signer} {α : Type}
theorem serve_drop (a : Rho × Mat) (A : Prog (Move S.X S.Off) Move.Reply α) (st : State S) (D) :
    A.serve (ShortLived.step S a) st = (fun r => (r.1, r.2.1)) <$> A.serve (step S a) (st, D) := by
  induction A generalizing st D with
  | ret x => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b st D)
  | ask x k ih =>
    simp only [Prog.serve, ← Ladder.bind_def, step, _root_.map_bind, bind_map_left]
    exact congrArg _ (funext fun r => ih r.1 r.2 _)
theorem covers : Covers := fun S 𝒜 => by
  refine Plan.pr_le_of_fixed fun g => ?_
  simp only [ShortLived.game, game, serve_drop _ _ _ ∅, bind_map_left, fixed_bind]
  refine Plan.bind_le _ fun a _ => Plan.bind_le _ fun s _ => Plan.bind_le _ fun r _ => ?_
  cases r.2.1.t with
  | none => exact le_rfl
  | some t =>
    simp only [winsWith, fixed_bind]
    refine Plan.bind_le _ fun ok _ => Plan.bind_le _ fun ws _ => Plan.bind_le _ fun mu _ => ?_
    simp only [fixed_pure, PMF.pure_apply]
    split_ifs with p q
    · rfl
    · obtain ⟨p1, p2, p3⟩ := of_eq_true p.symm
      refine absurd (eq_true ⟨p1, p2, lt_of_le_of_lt (card_le_card fun k hk => ?_) p3⟩).symm q
      obtain ⟨l, e, he, hm⟩ := mem_filter.1 hk
      unfold within at he
      split_ifs at he
      · exact mem_filter.2 ⟨l, e, he, hm⟩
      · cases he
    · exact zero_le
    · rfl
end ShortLived.Answered
