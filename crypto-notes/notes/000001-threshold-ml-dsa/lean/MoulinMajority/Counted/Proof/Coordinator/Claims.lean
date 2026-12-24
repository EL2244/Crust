import MoulinMajority.Proof.Combined.Parts
import MoulinMajority.Proof.Combined.Watch
import MoulinMajority.Proof.GateAll
import MoulinMajority.Proof.GateNames
open Common MoulinMajority.OnBytes
noncomputable section
set_option exponentiation.threshold 6000
namespace MoulinMajority.Counted.Cheaters
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority
open Common (Layer Gains Nothing Sends)
open MoulinMajority.ManyKeys (Hosts Ask)
open MoulinMajority.OnBytes (Play Aim front Fine)
variable {G : Setup} {M : ℕ}

open MoulinMajority.OnBytes in
theorem under_of {k : Kit G} (ok : k.Ok) (caps : Caps k M) (level n : ℕ) {B : CombinedAdversary G} {v : Gains} {q d h : ℕ}
    (hv : v.Bounds Play.isOra B) (hs : Common.Sends Play.isOra B M) (top : OnBytes.Fine v q d h)
    (fine : ∀ s t, s + t ≤ 2 ^ 161 → OnBytes.Fine ((v.under id s).under id t) q d h) : OnBytes.BoundAt k level n B q d h := by
  have hM : M ≤ 2 ^ 73 := by unfold Caps at caps; tauto
  obtain ⟨s1, g1, -⟩ := met_holds G k n M B ok hs
  obtain ⟨a, b⟩ := Approvals.Join.gate_counts k _ _ small_tested _ _ (g1 v hv) s1
  have f := fine (2 ^ 22 * (M + 2)) (2 ^ 5 * (2 ^ 7 * (M + 2) + 2)) (by omega)
  have o := top.odd (calls (2 ^ 10 * (M + 2))) (by unfold calls; omega)
  exact fun Y Z hZ hY => OnBytes.figure_of OnBytes.split OnBytes.counted union probeLow ok a b caps (by omega) f hZ
    (low_all (fun _ => small_tested) union lasts lowKeys lowNames lowFinds level G k n _ M B _ q d h Y ok caps (by omega) (g1 v hv) s1 f hY)
    (Hop.chance_nonneg ..) ((watched G k level n M B v ok hv hs).trans (add_le_add le_rfl (by
      linarith [show (2 : ℝ) * (1 / 2 ^ 93) = 1 / 2 ^ 92 by norm_num])))
end MoulinMajority.Counted.Cheaters
