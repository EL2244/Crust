import Refine.MoulinHelped.Join.Tie
import Refine.MoulinHelped.Proof.Prepare.Party
import Refine.MoulinHelped.Proof.Prepare.Start
import Refine.MoulinHelped.Proof.Short.Online
open MoulinHelped
/-! # A batch meets its claim -/
noncomputable section
namespace Refine.Helped
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Helped.Prep
variable {G : Setup} (X : Tables)

theorem batch_body (hG : Laid G) (hK : Sized X.K) (hw : System.Platform.numBits = 64) : BatchBody (G := G) X Short.Ready := by
  refine fun share j key y x hs => ⟨⟨PartyAt X (either X) key x.share, fun S K task seed l ⟨ok', hj, ht⟩ hl => ?_,
    ⟨fun s k y _ l h hl => deposit_round hK hG.ok (R := Short.Ready) (fun _ _ _ _ _ a b => Short.deposit_spec a b) (fun _ _ _ _ v a => a.named v) h y hl.2.1, fun s y _ h => ?_,
      fun s k y _ l h => h.elim⟩, fun s k l h hl => ?_,
    fun s h => by
      show prepare.Prepare.disclose (either X) s ⦃ _ ⦄
      rw [disclose_late (by simp [show s.stage = _ from h])]; exact (spec_ok _).2 rfl⟩, fun task seed => (start_spec hG hw hs task seed).2⟩
  · have T : Sound (.batch S key K : MoulinHelped.Task G) := ⟨hG.ok, ok', hw⟩
    obtain ⟨At, hP, hB⟩ := either_programs X .live T ⟨S, K, rfl⟩
    refine spec_mono ((start_spec hG hw hs task seed).1 S K hP ok' hj ht l hl) fun r ⟨s, v, e, ⟨b1, b3, b4, b5⟩, s1, s2, ev⟩ => ?_
    rw [opening, batchRun_eq, start_eq X _ _ T (mem_partiesOf.2 (.inl hj)), if_pos (by simp [greeted])]
    refine ⟨_, v, e, ev, _, ?_, .inl ⟨At, _, hP, hB, ⟨⟨b1 ▸ hs.shared.2.2, (if_pos rfl).mpr ⟨s1, s2⟩, b3⟩, b5, b4⟩, rfl⟩⟩
    have : (K.signers.sort (· ≤ ·)) = ((Task.batch S key K : MoulinHelped.Task G).signers.sort (· ≤ ·)).map G.point := by
      have mono := (hG.ok.2 key.committee).1.mono (coe_subset.2 ((Task.keepers_old (.batch S key K : MoulinHelped.Task G)).trans ok'.1))
      refine List.SortedLT.eq_of_mem_iff (sortedLT_sort _) ?_ fun x => ?_
      · exact List.sortedLT_iff_pairwise.2 (List.pairwise_map.2 ((sortedLT_sort _).pairwise.imp_of_mem fun a b c =>
          mono ((mem_sort _).1 a) ((mem_sort _).1 b) c))
      · simp only [mem_sort, List.mem_map, Task.signers, mem_filter]
        exact ⟨fun m => let ⟨j, a, b⟩ := mem_image.1 (ok'.2.2.1.2.2 m); ⟨j, ⟨a, b ▸ m⟩, b⟩, fun ⟨_, a, b⟩ => b ▸ a.2⟩
    show (taskParts X y [] x.view (.batch S key K : MoulinHelped.Task G))[6]? = some (counted (((Task.batch S key K : MoulinHelped.Task G).signers.sort (· ≤ ·)).map G.point))
    rw [← this, taskParts]; split <;> rfl
  · unfold moulin_helped.deposit.Prepare.round
    refine spec_bind (ended_round h y) ?_
    rintro ⟨r, p⟩ ⟨rfl, q⟩
    simp only [Std.uncurry_apply_pair, try_err, residual_eq, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, q⟩
  · show prepare.Prepare.disclose (either X) s ⦃ _ ⦄
    obtain ⟨H, -, ⟨At, k, -, -, ⟨-, w, p, st, -⟩, rfl⟩ | ⟨κ, h, rfl⟩ | ⟨keep, word, told, o, -, ⟨own, st, h, -, rfl⟩ | ⟨st, h, -, rfl⟩⟩⟩ := h
    · have := (w.batch.attempts w.ch.group.sound).1
      refine spec_mono (disclose_early w st) fun r e => ?_
      rw [earlyK_end]
      by_cases n0 : H.l.n = 0
      · rw [if_neg fun c => c.2.1 n0]; rw [if_pos n0] at e; simpa using e
      · rw [if_pos ⟨by omega, n0, w.early.2.2.1, by simp⟩]; rw [if_neg n0] at e
        exact ⟨congrArg _ e.symm, by cases r <;> simp_all⟩
    · obtain ⟨o, st, -⟩ := h.outputs
      rw [disclose_late (by simp [show s.stage = _ from st]), earlyK_end, if_neg (by simp)]; exact (spec_ok _).2 rfl
    · rw [disclose_late (by simp [show s.stage = _ from st]), lateK_end X H l _ _ _ _ h.link.2.2.2]; exact (spec_ok _).2 rfl
    · rw [disclose_late (by simp [show s.stage = _ from st]), lateK_end X H l _ _ _ _ h.link.2.2.2]; exact (spec_ok _).2 rfl
theorem batch_claim (hG : Laid G) (hK : Sized X.K) (hw : System.Platform.numBits = 64) : BatchClaim X G :=
  ⟨Short.Ready, _, _, _, Short.online X, batch_body X hG hK hw⟩
end Refine.Helped
