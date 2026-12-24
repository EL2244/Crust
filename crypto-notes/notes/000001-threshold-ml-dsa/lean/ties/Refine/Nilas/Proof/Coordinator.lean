import Refine.Nilas.Proof.Coordinator.Opens
import Refine.Nilas.Proof.Coordinator.Finishes
import Refine.Nilas.Proof.Coordinator.Certifies
import Refine.Nilas.Proof.Coordinator.Reveals
import Refine.Nilas.Proof.Coordinator.Answers
import Refine.Nilas.Proof.Combine
/-! # The coordinator's steps up to the responses, and its queries -/
noncomputable section
namespace Refine.Nilas
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust nilas

theorem ledger_copy (l : ledger.Ledger) : ledger.Ledger.Insts.CoreCloneClone.clone l = ok l := by
  unfold ledger.Ledger.Insts.CoreCloneClone.clone
  obtain ⟨s, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU64 l.sums fun _ _ => rfl)
  rw [e, bind_tc_ok]

theorem otherGroups : OtherGroups := fun X grp => by
  refine ⟨fun x h => ⟨fun _ => ?_, fun _ _ => ?_⟩, fun x h => ⟨fun _ => ?_, fun _ _ _ _ => ?_, fun _ _ => ?_, fun _ _ => ?_,
    fun _ _ => ?_, fun _ _ _ => ?_, fun _ _ _ => ?_, ?_, fun _ => ?_, fun _ _ => ?_⟩⟩
  · unfold coordinator.Opening.finish; simp only [h.differs, own_eq, bind_tc_ok, if_true, spec_ok]
  · unfold coordinator.Opening.accepts; simp only [h.differs, bind_tc_ok, if_true, spec_ok]
  · unfold coordinator.Key.certificate; simp only [h.differs, own_eq, bind_tc_ok, if_true, spec_ok]
  · unfold coordinator.Key.reveal; simp only [h.differs, own_eq, bind_tc_ok, if_true, spec_ok]
  · unfold coordinator.Session.answer; simp only [h.differs, own_eq, bind_tc_ok, if_true, spec_ok]
  · unfold coordinator.Key.combine; simp only [h.differs, own_eq, bind_tc_ok, if_true, spec_ok]
  · unfold coordinator.Key.accepts_vouch; simp only [h.differs, bind_tc_ok, if_true, spec_ok]
  · unfold coordinator.Session.accepts; simp only [h.differs, array_ne, bind_tc_ok, if_true, ite_self, spec_ok]
  · unfold coordinator.Key.accepts_response; simp only [h.differs, array_ne, bind_tc_ok, if_true, ite_self, spec_ok]
  · unfold coordinator.Key.spent; simp only [h.differs, bind_tc_ok, if_true, spec_ok]
  · unfold coordinator.Key.room_beside; simp only [h.differs, bind_tc_ok, if_true, spec_ok]
  · unfold coordinator.Key.fits; simp only [h.differs, ledger_copy, bind_tc_ok, if_true, spec_ok]

theorem coordinatorQueries (O : Oracles) (set : ℕ) (P : Nilas.Params) (L : Nilas.Committee Bytes) :
    CoordinatorQueries O set P L := by
  have hR : suite.RETIRE_BELOW.val = 450 := by simp [suite.RETIRE_BELOW]
  have hW : suite.WORST.val = 2402 := by simp [suite.WORST]
  have room {grp x k} (hG : GroupIs O grp P L set) (hk : HoldsKey O set P L x k) : ledger.Ledger.headroom x.ledger grp.row.budget
      ⦃ r => r.val = (P.B * 2 ^ 32 - Finset.univ.sup k.ledger) / 2 ^ 32 ⦄ := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hB, -⟩ := hG
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hl, hle, -⟩ := hk
    rw [hB, ← hl]
    exact headroom_spec _ _ fun j => by rw [hl, ← hB]; exact hle j
  refine ⟨fun grp x k hG hk => ?_, fun grp x k o hG hk => ?_, fun grp x k y a o hG hk hA => ?_, fun x k hk => ?_⟩
  · unfold coordinator.Key.spent
    rw [hk.same hG, bind_tc_ok, if_neg Bool.false_ne_true]
    apply spec_bind (room hG hk)
    intro r hr
    rw [spec_ok, Nilas.KeyState.Spent, Nilas.KeyState.headroom, ← hr, decide_eq_true_iff, ← hR]
    rfl
  · unfold coordinator.Key.room_beside
    rw [hk.same hG, bind_tc_ok, if_neg Bool.false_ne_true]
    apply spec_bind (room hG hk)
    intro r hr
    rw [Nilas.KeyState.RoomBeside, Nilas.KeyState.headroom, ← hr]
    clear hr room
    step*
  · have same := hk.same hG
    obtain ⟨-, -, -, -, -, -, -, -, -, -, hC, hB, -, -, hrow, -⟩ := hG
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hl, hle, -⟩ := hk
    obtain ⟨-, -, ac, -, -, -, -, -, -, -, -, cv⟩ := hA
    unfold coordinator.Key.fits
    rw [ledger_copy, bind_tc_ok, same, bind_tc_ok, if_neg Bool.false_ne_true, hC, array_eq, bind_tc_ok]
    split
    swap
    · exact (spec_ok _).2 ⟨nofun, fun c => absurd (decide_eq_true c.1) ‹_›⟩
    rw [and_iff_right (of_decide_eq_true ‹decide (y.kid = x.kid) = true›)]
    split
    swap
    · exact (spec_ok _).2 ⟨nofun, fun c => absurd c.1 (by scalar_tac)⟩
    have hc : o.val ≤ grp.row.cap.val := by scalar_tac
    apply spec_bind (spend_spec _ _ _ _ hrow.2.2.2.2.1 (hc.trans_lt hrow.2.2.2.2.2.1) fun j => by rw [hl, ← hB]; exact hle j)
    rintro ⟨b, l⟩ ⟨h, -⟩
    rw [ac] at cv
    refine (spec_ok _).2 ?_
    rw [h, fits_iff, hl, signs_ball cv, ← ac, hB, and_iff_right hc]
  · exact (spec_ok _).2 (by rw [deref_val]; exact hk.2.2.2.2.2.2.2.2.2.2.1)

end Refine.Nilas
