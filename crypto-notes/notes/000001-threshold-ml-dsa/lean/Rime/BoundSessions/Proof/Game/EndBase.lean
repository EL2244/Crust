import Rime.BoundSessions.Proof.Game.CapsBase
import Rime.BoundSessions.Proof.Game.Sessions.EndBase
open Common.Hop
namespace Rime.BoundSessions.Model
export Rime.Model (Counts Output claim)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Caps

end Rime.BoundSessions.Model.Caps
namespace Rime.BoundSessions.Model.End

end Rime.BoundSessions.Model.End
noncomputable section
namespace Rime.BoundSessions.Model.End
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Model.Caps
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n}

theorem final_le (g : (z : Ora (signer ρ W)) → z.Ans) (k : Counts) (least : Prop) (weak : Bool) (f : Output ρ W) (n : ℕ)
    {s : State ρ W} {b : BoundSessions.State (signer ρ W)} (hp : s.description = b.description) (hl : Covers s.log b.log) :
    fixed g (final k least weak (f, n) s) true ≤
      fixed g (raise ((BoundSessions.game (signer ρ W) (claim weak)).last ⟨f.recoveryData, f.ctx, f.msg, f.sig, f.sig⟩ b)) true := by
  simp only [BoundSessions.game, raise_lower, final, ← hp, ← avg_true]
  cases s.description with
  | none => exact le_rfl
  | some p =>
    simp only [Option.elim_some, avg_bind']
    refine avg_mono fun o => ?_
    cases o with
    | none => exact le_rfl
    | some gr =>
      simp only [Option.elim_some, verdict, avg_bind', avg_pure']
      refine avg_mono fun a => (avg_const _ _).symm.trans_le (avg_mono fun a' => ind_le ?_)
      rintro ⟨hc, ⟨y, hy, e⟩, -⟩
      refine ⟨hc, y, hy, ?_⟩
      cases weak
      · exact fun h => e (released hl h)
      · exact fun j S c h => e j S c (mem_under.2 ((hl _ j).1 _ _ _ (mem_under.1 h)))
end Rime.BoundSessions.Model.End
