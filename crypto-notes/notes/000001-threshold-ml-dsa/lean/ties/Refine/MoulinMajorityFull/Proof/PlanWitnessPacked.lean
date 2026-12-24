import Quantum.Proof.BaseServe
import Refine.MoulinMajorityFull.Proof.IdentifyWitness
import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Witness.Controls.JudgeSearch
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Plan
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Finset moulin_majority_full

abbrev nine : Setup := ⟨9, 0, 0, 0, 0, 0, ∅, fun _ => 0, fun j => j.val + 1, fun _ => 7, fun _ => .c32⟩
def party9 (s : ℕ) : Party nine := Fin.ofNat 9 (s - 1)
theorem nine_univ : nine.members 0 = univ := eq_univ_of_forall fun _ => by simp [Setup.members]
theorem nine_ok : nine.Ok := ⟨by decide, fun ρ => ⟨fun _ _ _ _ h => Nat.succ_lt_succ h, by simp, by
  by_cases e : ρ = 0
  · subst e; exact .inr ⟨by decide, by rw [nine_univ]; decide, rfl⟩
  · exact .inl (by simp [Setup.members, Ne.symm e])⟩⟩
theorem nine_committee : Committee nine 0 9 7 party9 :=
  ⟨nine_ok, nine_univ.trans (by decide), by decide, rfl, by omega⟩
theorem pick_nine (z : Search nine) : Selector.pick 0 {} z = ({ allowed := [0, 1, 2, 3, 4, 5, 6, 7, 8] }, some [0, 1, 2, 3, 4, 5, 6]) := by
  rw [Ablation.Judge.pickPlain nine 0 {} z rfl rfl rfl rfl (by simp [nine_univ])]
  simp [nine_univ, Fin.sort_univ, List.finRange_succ]
theorem packed_met : PackedMet := by
  unfold PackedMet
  intro all
  have sa : Indexed 9 all := by unfold Indexed; decide
  obtain ⟨_, e0, P0, rfl, s0, p0, -⟩ := spec_imp_exists (plan_meets.new nine party9 9#usize 7#usize 8#usize (by simp) (by simp) (by simp))
  obtain ⟨⟨o, P1⟩, e1, s1, g, ⟨a, ha, h3⟩, h4⟩ := spec_imp_exists (plan_meets.pick nine 0 9 7 party9 8 P0 [] (.from all ((show all.length ≤ 9 by decide).trans (by scalar_tac))) nine_committee s0 (by simpa using sa))
  rcases h3.all (by rw [nine_univ, Slice.from_val]; decide) with ⟨b, -⟩ | ⟨-, z, hz⟩
  · exact absurd (h4 b).1 (by omega)
  rw [p0, pick_nine] at hz
  obtain ⟨p1, e⟩ := Prod.mk.inj hz
  obtain ⟨k, rfl, t1⟩ := Option.map_eq_some_iff.1 e.symm
  obtain ⟨⟨S, x, w⟩, e2, w1, -, w3, w4, w5⟩ := spec_imp_exists (widens nine 0 9 7 party9 8 P1 k nine_committee s1 (g k rfl))
  have ks : k.parties.val = allParties := partiesOf_inj nine_committee (g k rfl).indexed (by unfold Indexed; decide) t1
  rw [← ha k rfl, ← p1, t1, show Selector.widen 0 ({ allowed := [0, 1, 2, 3, 4, 5, 6, 7, 8] } : Selector nine) [0, 1, 2, 3, 4, 5, 6] =
    ([0, 1, 2, 3, 4, 5, 6, 7, 8], 2, 7) by decide +kernel] at w1 w5
  dsimp only at w1 w3 w4 w5
  have x2 : x.val = 2 ∧ w.val = 7 := by
    split_ifs at w5
    · exact absurd (Prod.mk.inj w5).1 (by decide)
    · exact ⟨(Prod.mk.inj w5).1.symm, (Prod.mk.inj w5).2.symm⟩
  refine ⟨P0, k, P1, S, e0, e1, ks, ?_, partiesOf_inj nine_committee (fun s m => (g k rfl).allowed.1 s (w3.subset m)) sa w1⟩
  rw [e2, UScalar.eq_of_val_eq (show x.val = (2#usize).val from x2.1), UScalar.eq_of_val_eq (show w.val = (7#usize).val from x2.2)]
end Refine.MoulinMajorityFull.Plan
