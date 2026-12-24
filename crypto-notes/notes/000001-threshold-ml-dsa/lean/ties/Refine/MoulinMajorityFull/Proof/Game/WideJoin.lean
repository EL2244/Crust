import Refine.MoulinMajorityFull.Proof.Game.Field
import MoulinMajority.Proof.Combined.CountLow
import MoulinMajority.Proof.Combined.Front
import MoulinMajority.Proof.Combined.Join
import MoulinMajority.Proof.Combined.SplitAll
import MoulinMajority.Proof.Combined.Union
import MoulinMajority.Proof.PostPlan
open Common
noncomputable section
namespace MoulinMajority.OnBytes.Wide
open Classical Shared.Games Moulin.Proof Common MoulinMajority.ByteMove MoulinMajority.Approvals MoulinMajority.Linking
open Common (Gains)
set_option exponentiation.threshold 6000
variable {G : Setup} {k : Kit G} {level n M : ℕ}

theorem whole_le (met' : Met) (watched : Watched) (low : Low level) (ok : k.Ok) (caps : Caps k M) {B : CombinedAdversary G} {v : Gains}
    {q d h : ℝ} (hv : v.Bounds Play.isOra B) (hs : Common.Sends Play.isOra B M) (top : Fine v q d h)
    (fine : ∀ s t, s + t ≤ 2 ^ 161 → Fine ((v.under id s).under id t) q d h) {Y Z : ℝ}
    (hZ : ManyKeys.advantage k ((safe k false).run ((probed k level).run (front k n B))) ≤ Z)
    (hY : Solved k (fun i => (·.2.1.2) <$> front k n B i) Y) :
    (whole k level).chance (met k n B) ≤ bound q d h G.maxKeys (if level < 2 then 0 else n / 2 ^ (22.88 : ℝ)) Y Z := by
  have hM : M ≤ 2 ^ 73 := by unfold Caps at caps; tauto
  obtain ⟨s1, g1, -⟩ := met' G k n M B ok hs
  obtain ⟨a, b⟩ := Join.gate_counts k _ _ (small_tested (G := G)) _ _ (g1 v hv) s1
  have f := fine (2 ^ 22 * (M + 2)) (2 ^ 5 * (2 ^ 7 * (M + 2) + 2)) (by omega)
  have o := top.odd (calls (2 ^ 10 * (M + 2))) (by unfold calls; omega)
  exact figure_of split counted union probeLow ok a b caps (by omega) f hZ
    (low G k n _ M B _ q d h Y ok caps (by omega) (g1 v hv) s1 f hY) (Hop.chance_nonneg ..)
    ((watched G k level n M B v ok hv hs).trans (add_le_add le_rfl (by
      linarith [show (2 : ℝ) * (1 / 2 ^ 93) = 1 / 2 ^ 92 by norm_num])))

end MoulinMajority.OnBytes.Wide
