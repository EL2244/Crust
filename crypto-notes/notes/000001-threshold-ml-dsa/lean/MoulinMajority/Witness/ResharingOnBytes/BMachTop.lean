import MoulinMajority.Witness.ResharingOnBytes.BMachStep
import MoulinMajority.Witness.ResharingOnBytes.BPlan
import MoulinMajority.Witness.ResharingOnBytes.MSFirst
noncomputable section
namespace MoulinMajority.ByteMove.Hand.Mach
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Witness MoulinMajority.ByteMove.Wit
open MoulinMajority.ByteMove.Hand (Tri Sit kit Plain namedOf Streams machTab mach_fair machs_first machs_next kit_ok' tK tH Mach2 Machine2)

theorem getD_head (l : List (Fin 256)) : l.getD 0 0 = l.headD 0 := by cases l <;> rfl

theorem machine2 : Machine2 := by
  refine ⟨kit_ok', fun g T rid₁ rid₂ wd h hP hw hne => ?_⟩
  obtain ⟨v, hv⟩ := serve_wide g T ((List.ofFn rid₂).headD 0) wd hw
  have hrun : ∀ ys, ((streams2 T ((List.ofFn rid₂).headD 0) v).prf (label "run") (encode ys)).read 0 64 = mark ys :=
    prf2_run T ((List.ofFn rid₂).headD 0)
  refine ⟨machTab (streams2 T ((List.ofFn rid₂).headD 0) v) g h, machLow2 _ g _ hrun, mach_fair _ g _, rfl, fun _ => rfl,
    fun q m r m' a => a.1, fun m => rfl, ?_,
    fun l r p m e y z he ht hs h2 hrid hmk hd => step_make hrun hP hv l r p m e y z he ht hs h2 (by rw [hrid]; simp)
      (by rw [hrid, getD_head]; exact hne) hmk hd,
    fun l key r p m e y z he ht h2 hrid hmk hd => step_hand hrun l r p m e y z he ht h2 (by rw [hrid]; simp) (by rw [hrid, getD_head]) hmk hd,
    fun l r p m e y z he hd => ⟨(((), z), m.2), ⟨machs_next _ g (machv_oraTab _ g _) l e he r p m.1.2 m.2 y z hd,
      List.prefix_refl _⟩, rfl, le_refl _, le_rfl⟩⟩
  obtain ⟨pk, m, hmem, hk, hcore, -, hring⟩ := machs_first (machTab (streams2 T ((List.ofFn rid₂).headD 0) v) g h)
  refine ⟨pk, m, hmem, hk, hcore, ?_⟩
  show 30 ≤ kit.m - m.2.2.2.length
  rw [hring]
  simp [Hand.kit]
end MoulinMajority.ByteMove.Hand.Mach
