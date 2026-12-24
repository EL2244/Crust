import MoulinHelped.Proof.Blame.LoadLined
import MoulinHelped.Proof.Findings.RunCoin
import MoulinHelped.Witness.Runs.KeyAlgDone
open Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {G : Setup}

theorem held_curve (t : Task G) (o : Party G → PartyState G) (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) (hA : Find.Agree t o)
    (hsd : ∀ b, ∀ j ∈ t.parties, j ∈ t.dealtTo b) (h : Affine) :
    ∃ α : ℕ → Fp, ∀ j ∈ t.parties, t.plan.eval t j (o j) h = ∑ m ∈ range (t.f + 1), (G.point j : Fp) ^ m * α m := by
  obtain ⟨c, hc⟩ := Find.points_onCurve hG ht hn hA
  refine ⟨fun m => h.linear (fun b n => (c b m n).1) + if m = 0 then h 0 else 0, fun j hj => ?_⟩
  have e : (fun b n => (t.plan.points t j (o j) b n).1) =
      ∑ m ∈ range (t.f + 1), (G.point j : Fp) ^ m • fun (b : Bool) n => (c b m n).1 := by
    funext b n; rw [hc b j (hsd b j hj), vals_curve_fst]; simp [Finset.sum_apply]
  show h (fun b n => (t.plan.points t j (o j) b n).1) = _
  rw [e, congrFun (AffineMap.decomp h)]
  simp [map_sum, mul_add, sum_add_distrib]

theorem out_curve (t : Task G) (o : Party G → PartyState G) (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) (hA : Find.Agree t o)
    (hsd : ∀ b, ∀ j ∈ t.parties, j ∈ t.dealtTo b) {κ : PrepResult G} (hκ : EngineKept t κ) (x : Output) :
    ∃ C : ℕ → Vals, ∀ j ∈ t.parties, κ.out j (o j) x = curve t.f C (G.point j) := by
  obtain ⟨H, c, ix, hH⟩ := hκ
  obtain ⟨cp, hcp⟩ := Find.points_onCurve hG ht hn hA
  refine lined_pi fun k => ?_
  obtain ⟨α, hα⟩ := held_curve t o hG ht hn hA hsd (H x k)
  refine lined_twin (α := α) (β := fun m => if c x k then (cp true m (ix x k)).2 else 0) (fun j hj => ?_) (fun j hj => ?_)
  · change (κ.out j (o j) x k).1 = _
    rw [hH, hα j hj]
  · change (κ.out j (o j) x k).2 = _
    rw [hH]
    dsimp only
    split_ifs
    · rw [hcp true j (hsd true j hj), vals_curve_snd]
    · simp
end MoulinHelped.Witness
