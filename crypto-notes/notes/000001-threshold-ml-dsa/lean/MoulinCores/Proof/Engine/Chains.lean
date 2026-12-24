import MoulinCores.Proof.Engine.OverRuns
import MoulinCores.Proof.Engine.Runs.Numbers

/-! # The engine, the key, the chains and the messages, joined -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly SeedEngine SeedEngine.Setting Frame Swap

theorem joinedOnEngine_of (good : ProgramsGood) (engine : SeedEngine.Realizes) (link : PerLink) (calls : JoinedCalls) (wire : Wire.Joined)
    (counts : JoinedCounts) : JoinedOnEngine := fun p F C C' X N => by
  refine ⟨fun P => ?_, fun d P h h' h'' m a s hP => ?_⟩
  · rw [onMessagesShown, onMessages, pr_same _ (shown_same N _ _), pr_same _ (play_same N P)]
    refine pr_same _ (same_aside _ (same_aside _ fun σ g s => ?_))
    simp only [lawWith_sample_seq, PMF.bind_map, PMF.bind_bind, PMF.pure_map, PMF.pure_bind, Function.comp_def, PMF.bind_const]
  intro m' y
  have c (w) := calls p F C C' X N _ (P w) h h' h'' m (hP w)
  have main (k b : ℕ) (ε : ℝ) (J : Joined X k) (ok : F.rings.Ok ε) (hb : ∀ w, Names (P w) b) : onMessagesShown d.draw N X P ≤
      bound X.profile ⟨h'', m, m, m, b⟩ k 1 + joinedBound p N a ((h' + m') * ε) y := by
    rw [onMessagesShown, pr_same _ (shown_same N _ _), add_comm]
    exact (toRuns_on N X good engine J hP hb).trans (add_le_add ((overShown good J N _ _).trans
      ((wire p F.rings C C'.1 N).2 d _ _ _ _ ε a s ok J.setting.within C'.2 c)) le_rfl)
  refine ⟨main, fun l J z hl a₁ a₂ ok hb all few => (main _ _ _ J ok hb).trans (add_le_add ?_ ?_), fun k => ?_⟩
  · rw [Join.bits_ofNat 124]
    exact (Swap.bound_le X link z hl a₁ a₂ all).trans_eq (by norm_num)
  · have e : ((h' : ℝ) + m') * bits 252 ≤ bits 124 := by
      have : (h' : ℝ) + m' ≤ 2 ^ 128 := by exact_mod_cast few
      rw [Join.bits_ofNat 252, Join.bits_ofNat 124]
      exact (mul_le_mul_of_nonneg_right this (by positivity)).trans (by norm_num)
    unfold joinedBound
    gcongr
  · exact ((counts p C C'.1 N _ h' m' k).2 F.rings).1 _ c

end MoulinCores.Run
