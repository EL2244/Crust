import Moulin.Proof.Engine.BridgeUp
import MoulinUnaided.Carries.Statement.Solvers
open Common Common.Coin
noncomputable section
namespace Moulin.Engine.Bridge
open Classical Finset
variable {G : Setup} {F : Face G} {α β γ : Type}

variable (ρ : Rules G) (s : Crs G) (μ : Mode F)
theorem up_realC : upMode (α := α) (realC ρ s : Mode F) = realC ρ s := by
  unfold upMode realC
  congr 1
  funext w c a v
  dsimp only
  cases w.entry ρ s a <;> rfl
theorem up_hybridC (π : Trapdoor G) (i own back) : upMode (α := α) (hybridC ρ s π i own back : Mode F) = hybridC ρ s π i own back := by
  unfold upMode hybridC
  congr 1
  funext w c a v
  dsimp only
  split_ifs
  · exact up_boxed (F := F) ρ s w a v
  · exact congrFun (congrFun (congrFun (congrFun (congrArg Mode.pass (up_realC (α := α) ρ s)) w) c) a) v
theorem up_baseC (x : F.Q) (w) : up (α := α) (answerC ρ s μ (.base x) w) = answerC ρ s (upMode μ) (.base (.inl x)) w := by
  simp only [answerC, answer, Sum.elim_inl, apply_ite up]; rfl
theorem up_startC (j t w) : up (α := α) (answerC ρ s μ (.start j t) w) = answerC ρ s (upMode μ) (.start j t) w := by
  simp only [answerC, answer, apply_ite up, up_bind, up_advance, up_pure]
  congr 2
  funext r
  rcases r with x | _
  · exact up_settle μ _ _ _ _
  · rfl
theorem up_replyC (c r h o w) : up (α := α) (answerC ρ s μ (.reply c r h o) w) = answerC ρ s (upMode μ) (.reply c r h o) w := by
  simp only [answerC, answer]
  rcases w.runs[c]? with _ | a
  · rfl
  dsimp only
  rcases a.wait with _ | ⟨e, k⟩
  · rfl
  simp only [apply_ite up, up_bind, up_pure, up_four, up_settle]
  rfl
theorem up_coinC (e d w) : up (α := α) (answerC ρ s μ (.coin e d) w) = answerC ρ s (upMode μ) (.coin e d) w := by
  simp only [answerC, answer, apply_ite up, up_map, up_four, up_pure]
theorem up_gateC (c v w) : up (α := α) (answerC ρ s μ (.pass c v) w) = answerC ρ s (upMode μ) (.pass c v) w := by
  simp only [answerC, answer]
  rcases w.runs[c]? with _ | a
  · rfl
  simp only [apply_ite up, up_map, up_pure]
  rfl
theorem up_auditC (c w) : up (α := α) (answerC ρ s μ (.audit c) w) = answerC ρ s (upMode μ) (.audit c) w := rfl
theorem up_lookC (w) : up (α := α) (answerC ρ s μ .look w) = answerC ρ s (upMode μ) .look w := rfl
end Moulin.Engine.Bridge
