import NilasRoot.Refused.Statement.Named
import NilasRoot.Refused.Proof.Born
import NilasRoot.Proof.Works
import NilasRoot.Proof.MoulinMajorityWorks
import MoulinMajority.Threshold.Refused.Main
/-! # The joins under both forms of Moulin and Gyre's engine -/
noncomputable section
namespace NilasRoot.Refused.Proof
open Classical Finset Function Common Common.Threshold Common.Threshold.Refused.Proof

theorem exposed : Exposed := ⟨fun _ _ _ _ _ _ h => h, fun _ _ _ h => h.1, fun _ _ _ h => h.1, fun _ _ _ _ h => h.1⟩
theorem underMoulinUnaided : UnderMoulinUnaided := fun Q C B =>
  (inScheme_holds _ _ _ moulinHash (MoulinUnaided.model Q).bearing C id 4 B).1.trans
    (((MoulinUnaided.model Q).bearing.adv_forged_le _ C (inScheme B) fun w _ hp n =>
      ⟨hp, (Model.New.mono _ w (fun _ _ e => Log.Answered.approved w e) n).tighten⟩).trans_eq (adv_bearing ..))
theorem underMoulinMajority : UnderMoulinMajority := fun G level B =>
  born_le majorityHash (MoulinMajority.Threshold.model G) G.corrupt id level B
theorem moulinMajorityBound : MoulinMajorityBound := by
  intro G level M n B ok sz hn h
  have caps := (inScheme_holds _ _ _ majorityHash (MoulinMajority.Threshold.model G).bearing G.corrupt id level B).2 false
  refine (underMoulinMajority G level B).trans
    (MoulinMajority.Threshold.Refused.unforgeable G M n level _ ok sz hn (fun i => ?_) fun i => ?_)
  · refine (within_iff.1 (caps Threshold.Move.isOracle n (fun j => ?_) i)).calls
    convert (h j).1 using 2 with z
    rcases z with (z | z) | ⟨z, hz⟩
    exacts [rfl, rfl, by simpa using hz]
  · refine (within_iff.1 (caps (!·.isOracle) M (fun j => ?_) i)).calls
    convert (h j).2 using 2 with z
    rcases z with (z | z) | ⟨z, hz⟩
    exacts [rfl, rfl, by simpa using hz]
/-- Under static corruption no machine outside `C` is corrupt. -/
theorem static_play {O : Oracles} {τ : Types} {X : Scheme τ O.Z O.V} (f C) (A : Adversary X (Forgery τ)) :
    Leaves (fun r => ∀ j, r.2.log.Corrupt j → j ∈ C) ((Model.static f).play C A) := by
  refine leaves_play (I := fun g => ∀ j, g.log.Corrupt j → j ∈ C)
    (Leaves.of_forall (fun d j => by simp [Log.Corrupt]) _) (fun x g u => ?_) A
  rcases x with z | ⟨i, run, x⟩ | i | ⟨c, x⟩
  · exact fun _ => u
  · refine leaves_ite (leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) ?_) u
    rintro ⟨⟨y, t⟩, z⟩ - j e
    exact u j ((List.mem_cons.1 e).resolve_left nofun)
  · rw [Model.answer, if_neg fun c => c.1]; exact u
  · exact leaves_ite (leaves_all _ fun _ => u) u
open Gyre.Engine.Scheme in
theorem underGyre : UnderGyre := fun p E B hC => by
  refine (born_le (gyreHash p) (model p E) p.C id 2 B).trans (adv_le_on (O := gyreOracles p) (M := model p E)
    (win' := ((model p E).unapproved 2).voided) (static_play (O := gyreOracles p) (X := scheme p E) (fun _ => p.f) p.C (inScheme B)) ?_ (forged_eq (O := gyreOracles p) (model p E).bearing 2 _)
    (fun f g => forged_eq (O := gyreOracles p) (model p E) 2 (fun w => (model p E).New w w.Approved false 2) f { g with log := g.log.voided }) _)
  rintro f g i ⟨b, n⟩
  have n := new_bearing.1 n
  refine ⟨(protects_voided_iff (M := model p E) fun _ _ h => h.1).2 ⟨protects_bearing.1 b, few (O := gyreOracles p) (level := 2) (Sum.inr fun _ => none) (by decide) n,
    le_trans (card_le_card fun c hc => ?_) hC⟩, (approved_voided (w := g.log)).symm ▸ new_voided n⟩
  by_contra out
  exact (mem_filter.1 hc).2 ⟨⟨c, rfl, trivial⟩, fun ⟨j, e, a, _⟩ => out (e ▸ i j a)⟩
theorem allWork : Works := ⟨fun E F T N C => works (graupelWorks E F T N C),
  fun Q C own => works (by cases own; exacts [moulinUnaidedWorks Q C, allCalls.2 Q C]),
  fun G level own => works (moulinMajorityWorks G level own), fun p E => works (gyreWorks p E)⟩
end NilasRoot.Refused.Proof
