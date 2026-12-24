-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.StopFam`.
import Quantum.Proof.BaseServe
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinMajority.Adaptive.Static.Proof.Soundness.FamFirst
import MoulinMajority.Adaptive.Static.Proof.Soundness.HelpBlind
import MoulinMajority.Adaptive.Static.Proof.Soundness.HelpFly
open Common
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Packed.Halt
open Classical Finset Shared.Games Moulin.Proof
open scoped ENNReal
variable {G : Setup} {ρ : Task G → Plan} {U : Above G} {aim : Aim G} {I : SessionId G} {v N : ℕ} {X : Type} [AddCommGroup X]
  {shift : Vals →ₗ[Twin] Table G} {e : X → Vals}
variable (keeps : Keeps) (st : Stages) (hG : G.Ok) (hρ : Fitting ρ) (hk : I.1.slots ≠ 0) (hs : KeptShift I.1 shift)
  (he : ∀ δ, Hidden I.1 v (e δ)) {w : World G} (s : U.σ) {c : ℕ} {r : Broadcast G} {p : Private G} {a : PrepRun G}
  (hw : Stop.InFamily ρ I v (fun δ => shift (e δ)) w) (hc : w.runs[c]? = some a)
  (hrid : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I)
include keeps st hG hρ hk hs he hw hc hrid

theorem reply_blind (fly : BlindFly) (hcome : ¬ Stop.Comes ρ w I v a r p) :
    Stop.StepOk ρ aim I v (fun δ => shift (e δ)) N w s (.reply c r p) := by
  obtain ⟨It, In, Id⟩ := I
  obtain rfl : It = a.transcript.task := Stop.task_of_rid (d := ⟨a.transcript.task, r :: a.transcript.past⟩) hrid
  have ho := run_ok hG hw.1.toTidy hc hk
  have late {f} (ht : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p = some (.inr f))
      (hi : a.party ∈ a.transcript.task.signers) : a.transcript.past.length + 1 < 11 + Stop.place v := by
    by_contra h
    exact hcome ⟨⟨f, ht⟩, (Task.mem_listers hk).2 hi,
      (Stop.came_packed ρ (a := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }) hk).2 (by simpa using h)⟩
  refine Stop.reply_blind keeps hG hρ (Task.new_packed hk) s hw hc hrid hcome (fun s' k u δ ht hK => ?_) fun κ ht => ?_
  · obtain ⟨-, go, rfl⟩ := fly_stage st ho (d := ⟨a.transcript.task, r :: a.transcript.past⟩) rfl (take_stage st hG hw.1.toTidy hc hk ht).2.symm
    obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hw.2.2.1
    have hr' : (heard a r p u).transcript.sid = some (a.transcript.task, In, Id) := hrid
    have seat := (hw.1.runs c a hc).task.2
    rw [Task.new_packed hk, union_empty] at seat
    rw [Stop.own_solo hr' hT a.transcript.task (ρ a.transcript.task),
      Stop.own_solo (w := w.bump _ (shift (e δ))) hr' (Stop.lookup_map_eq _ w.tables hT) a.transcript.task (ρ a.transcript.task)]
    exact fly G _ ho _ a.party v (e δ) _ _ _ (he δ)
      (hs.2 _ (Stop.keyed_solo (a' := heard a r p u) hK subset_rfl subset_rfl) T v _ (he δ) a.party seat) go
      fun hi => late ht hi
  · obtain ⟨h17, hi⟩ := take_done st hG hw.1.toTidy hc hk ht
    have := late ht hi
    have : Stop.place v ≤ 4 := by unfold Stop.place; split <;> omega
    omega

theorem reply_first (reads : BadReads) (hdead : ¬ w.DeadAt I) (hcome : Stop.Comes ρ w I v a r p)
    (few : ∀ x γ, Test I.1 γ 3 → ∃ (c : X) (B : Finset X), #B ≤ N ∧ ∀ δ, Bad I.1 (moved I.1 x (e δ)) γ v → c + δ ∈ B) :
    Stop.StepOk ρ aim I v (fun δ => shift (e δ)) N w s (.reply c r p) := by
  obtain ⟨It, In, Id⟩ := I
  obtain rfl : It = a.transcript.task := Stop.task_of_rid (d := ⟨a.transcript.task, r :: a.transcript.past⟩) hrid
  obtain ⟨⟨f, hf⟩, hdl, hy⟩ := hcome
  have ho := run_ok hG hw.1.toTidy hc hk
  have hK := keeps G ρ hG hρ
  have ha : a ∈ w.runs := List.mem_of_getElem? hc
  have hn := Task.new_packed hk
  have h11 : 11 + Stop.place v ≤ a.transcript.past.length + 1 :=
    (Stop.came_packed ρ (a := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }) hk).1 hy
  have test : Test a.transcript.task (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).reply 3 := by
    obtain ⟨k, l, hwait, -⟩ := Stop.take_inr hf
    refine (test_congr fun n hn => ?_).1 ((wait_stage st hG hw.1.toTidy hc hk hwait).2.1 3 (by omega))
    simp only [Transcript.reply, List.reverse_cons]
    exact (List.getD_append _ _ _ _ (by simp only [List.length_reverse]; omega)).symm
  obtain ⟨c₀, B, hB, hbad⟩ := few (w.pointsK ⟨a.transcript.task, r :: a.transcript.past⟩) _ test
  refine .inr (.inr ⟨c₀, B, hB, fun δ z hz hns => hbad δ ?_⟩)
  have hW := hw.2.1 δ
  have hm := hK.2.2 U _ _ (w.bump (a.transcript.task, In, Id) (shift (e δ)), s) z hz
  have hz' : z.2.1.Sane ρ := hK.2.1 _ _ _ hW hm
  have g := grows_move hG hρ hW hm
  obtain ⟨⟨b, hb, hbd, hbs, -, -, -⟩, hoth, -⟩ := Stop.reply_run keeps hG hρ hW hc (by omega) hf hz
  have hne : a.transcript.past ≠ [] := by intro e; simp [e] at h11; omega
  have hrid' : a.transcript.sid = some (a.transcript.task, In, Id) := (Stop.rid_append [r] hne).symm.trans hrid
  have hkb : b.transcript.task.slots ≠ 0 := by rw [hbd]; exact hk
  have hL : z.2.1.Lister ρ (a.transcript.task, In, Id) v b := ⟨hn, List.mem_of_getElem? hb, by rw [hbd]; exact hrid, hbs ▸ hdl,
    hbs ▸ (mem_sdiff.1 (hw.1.runs c a hc).task.2).2, (Stop.came_packed ρ hkb).2 (by rw [hbd]; exact h11)⟩
  have hin := ((World.badAt_packed ρ z.2.1 hkb).1 (by by_contra hnb; exact hns (.inr ⟨b, hL, hnb⟩))).2
  rw [hbd] at hin
  have hmw : ∀ j ∈ a.transcript.task.parties \ G.corrupt, ∃ m, (w.bump (a.transcript.task, In, Id) (shift (e δ))).peerRun ⟨a.transcript.task, r :: a.transcript.past⟩ j = some m ∧
      10 ≤ m.transcript.past.length := by
    intro j hj
    obtain ⟨m, hmz, -, hm2⟩ := Stop.mates_of_lister hG hρ hz' hL j hj
    obtain ⟨hmm, hms, hmr, hme⟩ := mate_spec hmz
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hmm
    by_cases hic : i = c
    · subst hic
      rw [hb] at hi
      cases hi
      refine ⟨a, mate_eq hW.toTidy ha (hbs.symm.trans hms) (by rw [hrid']; rfl) ?_, by omega⟩
      rw [hrid', ← hrid]
    · refine ⟨m, mate_eq hW.toTidy (List.mem_of_getElem? ((hoth i hic) ▸ hi)) hms hmr ?_, hm2 hk⟩
      rw [hme, hbd]
  obtain ⟨T, hT⟩ := Option.isSome_iff_exists.1 hw.2.2.1
  refine (reads G _ ho _ _ _ _ v (fun bb j hj hC => ?_) fun _ _ => rfl).1 hin
  have hjo := mem_sdiff.2 ⟨seat_old hj, hC⟩
  obtain ⟨m, hmj, hm2⟩ := hmw j hjo
  have bl := hs.2 (w.sessionView ρ ⟨a.transcript.task, r :: a.transcript.past⟩) (Stop.keyed_crew hrid hn hdead subset_rfl subset_rfl) T v _ (he δ) j hjo
  simp only [World.pointsK, moved]
  rw [Stop.holds_grow hW.toTidy hz'.toTidy g hmj (by omega) fun _ => hm2, Stop.holds_crew_bump (ρ := ρ) hrid hT _ hmj,
    Stop.holds_crew (ρ := ρ) (w := w) hrid hT hmj]
  cases bb
  · exact bl.plain
  · have hjk : j ∈ a.transcript.task.signers := (mem_sort _).1 hj
    exact bl.kept.trans (by rw [if_pos hjk]; rfl)

omit hw hc hrid in
theorem family [Fintype X] {α : Type} (fly : BlindFly) (reads : BadReads) (h0 : e 0 = 0)
    (few : ∀ x γ, Test I.1 γ 3 → ∃ (c : X) (B : Finset X), #B ≤ N ∧ ∀ δ, Bad I.1 (moved I.1 x (e δ)) γ v → c + δ ∈ B)
    (A : Prog (Move G) Move.Reply α) (hb : ∀ δ, (w.bump I (shift (e δ))).Sane ρ) (hl : (w.tables.lookup I).isSome)
    (hn : ∀ a, ¬ w.Lister ρ I v a) :
    ∑ δ, Check.Stop.reach (Stop.host ρ U aim) (fun z => z.1.Hit ρ I v) A (w.bump I (shift (e δ)), s) ≤ N := by
  have sane : w.Sane ρ := by have := hb 0; rwa [h0, LinearMap.map_zero, World.bump_zero] at this
  refine Stop.family_of keeps (Stop.stays keeps reads) hG hρ (fun w s x hw => ?_) A w s ⟨sane, hb, hl, hn⟩
  cases x with
  | start j t => exact Stop.stepOk_start w s j t hw
  | abort c => exact Stop.stepOk_stop keeps hG hρ w s c hw
  | look => exact Stop.stepOk_look w s hw
  | online y => exact Stop.stepOk_after w s y hw
  | reply c r p =>
    rcases hc : w.runs[c]? with _ | a
    · exact Stop.stepOk_reply_none w s c r p hw hc
    by_cases hr : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid = some I
    swap
    · exact Stop.stepOk_reply_off keeps hG hρ w s c r p a hw hc hr
    by_cases hd : w.DeadAt I
    · exact Stop.stepOk_dead keeps hG hρ w s _ hw hd
    by_cases hco : Stop.Comes ρ w I v a r p
    · exact reply_first keeps st hG hρ hk hs he s hw hc hr reads hd hco few
    · exact reply_blind keeps st hG hρ hk hs he s hw hc hr fly hco
end MoulinMajority.Adaptive.Packed.Halt
