import Refine.MoulinMajority.Proof.Prepare.Party
import Refine.MoulinMajority.Proof.Prepare.Start
import Refine.MoulinMajority.Proof.Sign.Online
open MoulinMajority
/-! # A batch meets its claim -/
noncomputable section
namespace Refine.Moulin
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Moulin.Prep
variable {G : Setup} (X : Tables)

theorem batch_claim (hG : Laid G) (hK : Sized X.K) (hw : System.Platform.numBits = 64) : BatchClaim X G := by
  refine ⟨Sign.Ready, Sign.Signs X, Sign.online X, fun share j key y x hs => ⟨⟨PartyAt X (either X) key x.share, fun S K task seed l ⟨ok', hj, ht⟩ hl => ?_,
    ⟨fun s k y _ l h hl => party_round hK h y hl.2.1, fun s y _ h => ended_round h y, fun s k y _ l h => h.elim⟩, fun s k l h hl => ?_,
    fun s h => by rw [disclose_late (by simp [show s.stage = _ from h])]; exact (spec_ok _).2 rfl⟩, fun task seed => (start_spec hG hw hs task seed).2⟩⟩
  · have T : Sound (.batch S key K : MoulinMajority.Task G) := ⟨hG.ok, ok', hw⟩
    obtain ⟨At, hP, hB⟩ := either_programs X .live T ⟨S, K, rfl⟩
    refine spec_mono ((start_spec hG hw hs task seed).1 S K hP ok' hj ht l hl) fun r ⟨s, v, e, ⟨b1, b3, b4, b5⟩, s1, s2, ev⟩ => ?_
    rw [opening, batchRun_eq, start_eq X _ _ T (mem_partiesOf.2 (.inl hj)), if_pos (by simp [greeted])]
    exact ⟨s, v, e, ev, _, .inl ⟨At, _, hP, hB, ⟨⟨b1 ▸ hs.shared.2.2, (if_pos rfl).mpr ⟨s1, s2⟩, b3⟩, b5, b4⟩, rfl⟩⟩
  · obtain ⟨H, ⟨At, k, -, -, ⟨-, w, p, st, -⟩, rfl⟩ | ⟨κ, h, rfl⟩ | ⟨keep, word, told, o, -, ⟨own, st, h, -, rfl⟩ | ⟨st, h, -, rfl⟩⟩⟩ := h
    · have := (w.batch.attempts w.ch.group.sound).1
      refine spec_mono (disclose_early w st) fun r e => ?_
      rw [earlyK_end]
      by_cases n0 : H.l.n = 0
      · rw [if_neg fun c => c.2.1 n0]; rw [if_pos n0] at e; simpa using e
      · rw [if_pos ⟨by omega, n0, w.early.2.2.1, by simp⟩]; rw [if_neg n0] at e
        exact ⟨congrArg _ e.symm, by cases r <;> simp_all⟩
    · obtain ⟨o, st, -⟩ := h.outputs
      rw [disclose_late (by simp [st]), earlyK_end, if_neg (by simp)]; exact (spec_ok _).2 rfl
    · rw [disclose_late (by simp [st]), lateK_end X H l _ _ _ _ h.link.2.2.2]; exact (spec_ok _).2 rfl
    · rw [disclose_late (by simp [st]), lateK_end X H l _ _ _ _ h.link.2.2.2]; exact (spec_ok _).2 rfl
end Refine.Moulin
