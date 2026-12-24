import MoulinHelped.Witness.OnBytes.HandSec
import MoulinHelped.Witness.PackedOnBytes.ReachWMachSStop2
import MoulinHelped.Witness.PackedOnBytes.ReachWMachT
noncomputable section
namespace MoulinHelped.ByteMove.PkWit.R5
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Witness MoulinHelped.ByteMove.Wit
open MoulinHelped.Approvals (Does)

theorem machv_oraTab (S : Streams) (g : Oracles) (h : Bytes → Dig) : oraTab kit (machTab S g h) = g := rfl

theorem machv_repad (tab : Wit.Tab kit) (l : Link Tri) (z : GameState Tri) (lo : (Lows kit).σ) :
    ∃ v, VWalk kit tab (z, lo) (l.repad false) v (z, lo) := by
  have late (n : ℕ) (y : List Bytes) (b : Bool) : ∃ v, VWalk kit tab (z, lo) (safely (.onlinePad n y b)) v (z, lo) :=
    ⟨fun i => (prfV kit tab (lo.1.pairs.getD n []) "pad" (y ++ [le 8 (modulus b)])).draw (modulus b) i, by
      refine (PMF.mem_support_pure_iff _ _).2 ?_
      dsimp only [prfV, funAt, Function.comp]
      rfl⟩
  have one (y : Bytes) (j : Sit) : ∃ v, VWalk kit tab (z, lo) (l.signed y j) v (z, lo) := by
    obtain ⟨a, ha⟩ := late (l.keys j) [y, l.task.part (min l.party j), l.task.part (max l.party j)] false
    obtain ⟨b, hb⟩ := late (l.keys j) [y, l.task.part (min l.party j), l.task.part (max l.party j)] true
    unfold Link.signed
    dsimp only
    rw [seq_eq_bind_map]
    exact ⟨_, machs_vwalk_bind tab (machs_vwalk_map tab _ ha) (machs_vwalk_map tab _ hb)⟩
  have all {f : Sit → Prog (StepCall Tri ⊕ SecretCall Tri) (Beneath Tri) MoulinMajority.Vals} (hf : ∀ j, ∃ v, VWalk kit tab (z, lo) (f j) v (z, lo)) (L : List Sit) :
      ∃ v, VWalk kit tab (z, lo) (L.mapM f) v (z, lo) := by
    induction L with
    | nil => exact ⟨_, vwalk_ret kit tab _ _⟩
    | cons a L ih =>
      obtain ⟨u, hu⟩ := hf a; obtain ⟨v, hv⟩ := ih
      rw [List.mapM_cons]
      exact ⟨_, machs_vwalk_bind tab hu (machs_vwalk_bind tab hv (vwalk_ret kit tab _ _))⟩
  unfold Link.repad
  refine (all (fun j => ?_) _).elim fun v hv => ⟨_, machs_vwalk_map tab _ hv⟩
  obtain ⟨a, ha⟩ := one l.ctx j; obtain ⟨b, hb⟩ := one l.sid j
  rw [if_pos (.inl Bool.false_ne_true)]
  exact ⟨_, machs_vwalk_bind tab ha (machs_vwalk_map tab _ hb)⟩

end MoulinHelped.ByteMove.PkWit.R5
