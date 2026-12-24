import LedgerRules.NamedTower
import TowerZeroKnowledge.TowerNodeHiding
/-! Hiding of the ranked merges, from the two tests on their circuit file. -/
namespace CompiledCircuits.Cfg
open TowerField LedgerRules.ChainCircuits LedgerRules.Safe TowerProofs TowerProofs.SliceQuantum TowerProofs.ByteImages TowerProofs.ByteImages.MergeTowerImage
open SlotProgramsModel ReferenceVerifier ReferenceVerifier.WeightExact ReferenceVerifier.Fmt
open Rgs (dK0)
variable {σ τ ρ : Type} {c : Cfg} {m : ByteArray} {a : Ad σ} {f : ℕ → AdF} {aL : ℕ → AdL τ ρ} {pin : Rows.D} {p p' : Prog} {L L' : Lay} {gh g : Prog × Lay} {gs : List (Prog × Lay)} {x x' : Adv} {hm : HiddenVerifierText.Map}
theorem tow_tw (I : Im) (j) : I.tow a f j = I.tw a f j := rfl
attribute [local irreducible] Im.tow Im.tw Im.hz1 Im.fds in
/-- On a file that passes imageU and the test for hiding, the tower that the tests read is sound, the verifier of each merge is VMX, and its proofs hide the witness. -/
theorem ranked_hides {ad} (o : c.imageU m a f aL pin p p' L L' gh g gs x x' hm = true) (z : (MergeTowerImage.opn m).hide a (adM m f) ad = true) : ByteImages.hash m = pin ∧
    ∃ j, let t := (MergeTowerImage.opn m).tow a (adM m f) j; (MergeTowerImage.opn m).Sound (adM m f) t ∧ ∀ y, t.node y → let F := t.f y; let k := t.ms y
      t.pM y = mapRead cut38 (VMX (coin0 1024) dK0 (unK dK0) F (t.P y) (t.tb F) (t.pad y) (t.q y) (t.q1 y) (F.lv.drop 2) k.lm.1 k.lm.2.1 k.lm.2.2) ∧
      ∃ adv s0, ∀ ky, Hides (coin0 1024) dK0 (unK dK0 ky) SlotProgramsModel.fl (fun w => pubV F (words dK0 F w)) F (t.P y) (t.tb F) (t.pad y) (t.q y) k.lm.1 adv s0 := by
  obtain ⟨e, j, s⟩ := Im.ok_at (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 o).1).2
  simp only [Im.hide, dif_pos j, Im.hzs, tasks_iff, List.forall_mem_map, List.mem_filter, List.mem_finRange, true_and] at z
  refine ⟨m_opn m ▸ e, j, ?_⟩
  rw [tow_tw]
  refine ⟨s, fun y n => ?_⟩
  obtain ⟨_, ⟨u, d⟩, v, k, r, l, b, w⟩ := TU.hz_of s.ok.1 n (z y n)
  exact ⟨by simp only [TU.pM, TU.cut, n, u, if_true], _, _, fun ky => ReferenceVerifier.hides _ _ _ (v _) (by show 4096 ≤ 1 + 4 * 1024; omega)
    (fun q => by have := SlotProgramsModel.toQ_fl q []; rw [List.append_nil] at this; funext i; simp only [dK0, this]; simp [SlotProgramsModel.toQ]) d k r l b w⟩
#print axioms ranked_hides
end CompiledCircuits.Cfg
