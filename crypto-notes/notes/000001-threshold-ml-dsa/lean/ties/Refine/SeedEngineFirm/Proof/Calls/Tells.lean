import Refine.SeedEngineFirm.Proof.Party.Hand
import Refine.SeedEngine.Proof.Run.Gifts
import Refine.SeedEngine.Proof.Run.Tells
/-! # Firm parties: the calls that read the state and that give values -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Function
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
variable {r : run.Run} {x : Member}

theorem tellsFirm : TellsFirm := fun W r x F R => by
  obtain ⟨⟨s, e, S⟩, -⟩ := R.firm
  obtain ⟨v1, v2, v3⟩ := S.logs
  refine ⟨(R.core F).tells F.toFramed R.view.2.1 R.link.1, fits_spec W R.remains, by simp [phase_eq R], ?_, ?_, fun i => ⟨?_, ?_⟩⟩
  · simpa [run.firm.Run.views, state_eq e, deref_val] using v1
  · simpa [run.firm.Run.appended, state_eq e, deref_val] using S.fixed.2.2.2
  · simp only [run.firm.Run.has_passed, state_eq e, bind_tc_ok]
    split <;> rename_i c
    · have c : i.val < s.passed.val.length := by simpa using c
      step as ⟨b, hb⟩
      simp [← v3, hb, List.getD_eq_getElem?_getD, c]
    · have c : s.passed.val.length ≤ i.val := by simpa using c
      simp [← v3, List.getD_eq_getElem?_getD, c]
  · simp only [run.firm.Run.sent, state_eq e, bind_tc_ok]
    split <;> rename_i c
    · have c : i.val < s.sent.val.length := by simpa using c
      step as ⟨b, hb⟩
      simp [← v2, hb, List.getD_eq_getElem?_getD, c, deref_val]
    · have c : s.sent.val.length ≤ i.val := by simpa using c
      simp [← v2, List.getD_eq_getElem?_getD, c, Shared0Slice.Insts.CoreDefaultDefault.default]

theorem _root_.Refine.SeedEngineFirm.FirmOk.bits {P : Plan} (F : FirmOk P) : checkBits P = firmBits P := by
  simp [checkBits, F.kind.2.2.2.1, firmBits]
theorem _root_.Refine.SeedEngineFirm.Acts.staged (F : FirmOk x.plan) (R : Acts r x) : Staged (fun r' y => Acts r' (x.on y)) r x.toParty :=
  ⟨R.core F, R.view.2.1, R.put⟩

open Gifts in
theorem takesGiftsFirm : TakesGiftsFirm := fun _ r x F R i _ =>
  have G := R.staged F
  have h := F.toFramed
  ⟨fun l => ⟨give_bits_spec G i l, fun hl => ⟨give_public_spec G i l hl, enter_bits_spec h G i l hl⟩,
      give_wide_spec h (F.bits ▸ F.rings.1.trans (by omega)) (by simp [checkRings, F.kind.2.2.2.1]) G i l⟩,
    fun l hl => ⟨fun hr => ⟨give_residues_spec G i l hl hr, enter_residues_spec h G i l hl hr, hand_residues_spec h G i l hl hr⟩,
      give_shorts_spec G i l hl, give_picks_spec G i l hl⟩,
    give_p_spec G i, fun l hl => give_k_spec G i l hl, fun l hl hr => give_f_spec G i l hl hr⟩

end Refine.SeedEngineFirm.Proof
