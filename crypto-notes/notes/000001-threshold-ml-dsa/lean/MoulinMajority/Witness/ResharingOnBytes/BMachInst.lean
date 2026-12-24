import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Signer.Whole.AlgRingRoot
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Proof.Simulation.ShapeDigest
import MoulinMajority.Witness.ResharingOnBytes.BLow
import MoulinMajority.Witness.ResharingOnBytes.BMachLow
import MoulinMajority.Witness.ResharingOnBytes.MSCore
import MoulinMajority.Witness.ResharingOnBytes.MSStop2
noncomputable section
namespace MoulinMajority.ByteMove.Hand.Mach
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Witness MoulinMajority.ByteMove.Wit
open MoulinMajority.ByteMove.Hand (Tri Sit kit Streams machTab machAct machCore machRoom machNamed machs_start machs_wave machs_vwalk_map machs_shows' mach_ora mach_count mach_look)

theorem machv_oraTab (S : Streams) (g : Oracles) (h : Bytes → Dig) : Wit.oraTab kit (machTab S g h) = g := rfl
theorem pre_keep {m m' : Hand.Below} (p : Pre m m') (i : ℕ) (hi : machNamed m i) :
    machNamed m' i ∧ m'.2.1.names.getD i [] = m.2.1.names.getD i [] := by
  have lt : i < m.2.1.names.length := by
    by_contra hc
    unfold machNamed at hi
    rw [List.getD_eq_default _ _ (by omega)] at hi
    simp at hi
  obtain ⟨t, ht⟩ := p
  have e : m'.2.1.names.getD i [] = m.2.1.names.getD i [] := by rw [← ht, List.getD_append _ _ _ _ lt]
  exact ⟨by unfold machNamed; rw [e]; exact hi, e⟩

def machLow2 (S : Streams) (g : Oracles) (h : Bytes → Dig) (hrun : ∀ ys, (S.prf (label "run") (encode ys)).read 0 64 = mark ys) :
    Low2 Hand.Below g h where
  act := machAct2 S g h
  core := machCore
  room := machRoom
  named := machNamed
  picks := False
  ora := fun x s => ⟨mach_ora S g h x s, Pre.refl s⟩
  count := fun s => ⟨mach_count S g h s, Pre.refl s⟩
  look := fun s => let ⟨y, a, b, c⟩ := mach_look S g h s; ⟨y, ⟨a, Pre.refl s⟩, b, c⟩
  start := fun j t s y z hd => ⟨(((), z), s.2), ⟨machs_start (machTab S g h) g (machv_oraTab S g h) j t s.1.2 s.2 y z hd,
    List.prefix_refl _⟩, rfl, rfl, le_rfl⟩
  wave := fun e ts msg s y z hd => ⟨(((), z), s.2), ⟨machs_wave (machTab S g h) g (machv_oraTab S g h) e ts msg s.1.2 s.2 y z hd,
    List.prefix_refl _⟩, rfl, rfl, le_rfl⟩
  audit := fun l b m => ⟨_, m, ⟨handler_of_vwalk kit (machTab S g h) (.audit l b) m.1.2 m.2 _ _ _
    (machs_vwalk_map _ List.flatten (machs_shows' _ m.1.2 m.2 (fun c => l.seeds.getD c 0) _)), Pre.refl m⟩, rfl, rfl, le_rfl⟩
  sec := fun x u s hr => sec2 S g h x u s hr
  fresh := fun hp => hp.elim
  name := fun m i => m.2.1.names.getD i []
  run := fun k ys u s y s' a => by
    obtain ⟨e1, e2⟩ := run_point S g h k ys u s y s' a.1
    show s'.2.1.names.getD y [] = mark ys
    rw [e2, e1, List.getD_append_right _ _ _ _ le_rfl]
    simp [hrun]
  keep := fun _ _ _ _ a i hi => pre_keep a.2 i hi
  seen := fun m => ⟨Wit.hand_look_point kit (machTab S g h) m.1 m.2, Pre.refl m⟩
  fn := fun _ m => ⟨(PMF.mem_support_pure_iff _ _).2 rfl, Pre.refl m⟩
end MoulinMajority.ByteMove.Hand.Mach
