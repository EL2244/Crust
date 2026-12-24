import Rime.Estimates.Proof.ShownJoinRun
import Rime.Proof.Tools.PrimLaw
noncomputable section
namespace Rime.Estimates.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Tool
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} (C' : PieceSet (Gs ρ W))
variable (g : Table ρ W)
variable {C' g} {t : Lower ρ W} {gr : Group (Gs ρ W)}

theorem run_one {β : Type} {x : Rest.Dealt.Call (Low ρ W)} {f : x.Reply → β} {r t'}
    (h : fixed (bottom g) (Rest.Dealt.answer C' x t) = .pure (r, t')) : run C' g (f <$> below x) t = .pure (f r, t') :=
  (run_map ..).trans ((congrArg _ ((run_below _).trans h)).trans (PMF.pure_map ..))
theorem after_none (x : Rest.Masked.Req ρ W) (n) (e : Keep ρ W) : after x none n e = e := by cases x <;> rfl
theorem reply_none {kap v want} {e : Keep ρ W} (h : e.held = none) : reply kap v want e = pure (none, e) := by
  unfold reply; rw [h]; cases e.S <;> rfl
def space (l : List (Party (Gs ρ W) × Note (Gs ρ W))) (gid : Dig) (free : Bool) : Room :=
  { room (l.map (gid, ·)) gid with offer := free && (room (l.map (gid, ·)) gid).offer }
theorem avg_request' {i l free E k} (a : t.group = some gr) (b : t.shares i = some (E, k)) (x : Rest.Masked.Req ρ W) (F : _ → ℝ≥0∞) :
    avg (run C' g (below (.request i l free x)) t) F =
      avg (fixed (asks' g i k) (Rest.Masked.step gr ⟨i, t.ks i, E⟩ (space t.log gr.gid free) x (t.links (i, l)))) fun r =>
        F ((r.1, r.2.2), { t with links := update t.links (i, l) r.2.1, log := r.2.2.map (i, ·) ++ t.log }) := by
  rw [run_below]; simp only [Rest.Dealt.answer]
  split
  · rename_i c d; cases a.symm.trans c; cases b.symm.trans d
    exact (congrArg (avg · F) ((Hop.fixed_map ..).trans (congrArg _ (fixed_serves' ..)))).trans (Hyb.avg_map ..)
  · rename_i c; exact (c _ _ _ a b).elim
end Rime.Estimates.Shown
