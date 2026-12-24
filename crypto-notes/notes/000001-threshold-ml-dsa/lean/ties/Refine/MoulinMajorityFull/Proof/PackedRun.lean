import Refine.MoulinMajorityFull.Proof.PackedProgReady
import Refine.MoulinMajorityFull.Proof.PackedRunAttempt
import Refine.MoulinMajorityFull.Proof.PackedRunAudit
import Refine.MoulinMajorityFull.Proof.PackedRunBlocks
import Refine.MoulinMajorityFull.Proof.PackedRunCoins
import Refine.MoulinMajorityFull.Proof.PackedRunOut
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Function
open Classical
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type} {C : Setting G Self S}

theorem prepare_meets (hC : C.Ok) {x : Self} {s : S} (hx : C.At 2 x s) {tries : Usize} (ht : tries.val = C.t.attempts) :
    Meets X.toTables C.line endKind
      (packed.prepare.prepare_packed C.I fips.PublicKey.Insts.Moulin_majority_fullPackedPrepareImages x tries C.cls C.coord C.key)
      ((earlyP C.p (piece C.t C.i)).run s) (C.line x) fun r x' v => ∃ outs γ, r = .Ok outs ∧ v.1 = .done γ ∧ C.At 18 x' v.2 ∧
        γ 3 = C.R.r3 v.2 ∧ (γ 7).word = C.R.word v.2 ∧ Packed.Test C.t γ 3 ∧ OutputsAt C v.2 γ outs := by
  unfold packed.prepare.prepare_packed piece
  rw [show (10 : ℕ) = 1 + (2 + (2 + (1 + 4))) from rfl]
  simp only [staged_add, PartySteps.st_bind_assoc]
  refine meets_then (Q := fun d z γ' s' => Past 1 _ γ' ∧ Dealt2 C d z γ' s') (deal_meets hC _ hx ht) ?_ fun e x' => ⟨x', by simp [Std.uncurry, branch_err', residual_err'], rfl⟩
  rintro fl x2 γ2 s2 ⟨-, h2⟩
  simp only [Std.uncurry, branch_ok', bind_tc_ok]
  refine meets_then (Q := fun d z γ' s' => Past 2 γ2 γ' ∧ After4 C d z γ' s') (audit_meets hC h2) ?_ fun e z => ⟨z.1, by simp [Std.uncurry, branch_err', residual_err'], rfl⟩
  rintro ⟨drawn, sums, bits⟩ ⟨x4, fl4⟩ γ4 s4 ⟨-, h4⟩
  have hd4 : Drawn C γ4 drawn := by obtain ⟨_, _, -, h, -⟩ := h4; exact h
  simp only [Std.uncurry, branch_ok', bind_tc_ok]
  refine meets_then (Q := fun d z γ' s' => Past 4 γ4 γ' ∧ After6 C d z γ' s') (blocks_meets hC h4) ?_ fun e z => ⟨z.1, by simp [Std.uncurry, branch_err', residual_err'], rfl⟩
  rintro ⟨coins, made⟩ ⟨x6, fl6⟩ γ6 s6 ⟨p6, h6⟩
  have hd6 : Drawn C γ6 drawn := by unfold Drawn; rw [p6 3 (by omega)]; exact hd4
  simp only [Std.uncurry, branch_ok', bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut]
  refine meets_then (Q := fun d z γ' s' => Past 6 γ6 γ' ∧ After7 C made.val d z γ' s')
    (attempt_meets hC h6 hd6 (cs := coins.slice) rfl) ?_ fun e z => ⟨z.1, by simp [Std.uncurry, branch_err', residual_err'], rfl⟩
  rintro ⟨u, images⟩ ⟨x7, fl7, cs7⟩ γ7 s7 ⟨p7, h7⟩
  have hd7 : Drawn C γ7 drawn := by unfold Drawn; rw [p7 3 (by omega)]; exact hd6
  have hi7 : Tab IsQ images.val (1536 * C.t.attempts) fun j => ((γ7 7).word j).2 := by
    obtain ⟨_, _, -, -, -, -, h⟩ := h7; exact h
  simp only [Std.uncurry, branch_ok', bind_tc_ok]
  refine meets_then (Q := fun d z γ' s' => Past 7 γ7 γ' ∧ After11 C made.val u.val d z γ' s') (coins_meets hC h7) ?_ fun e z => ⟨z.1, by simp [Std.uncurry, branch_err', residual_err'], rfl⟩
  rintro good ⟨x11, fl11, cs11⟩ γ s11 ⟨p11, h11⟩
  simp only [Std.uncurry, branch_ok', bind_tc_ok]
  refine meets_pre (outputs_spec hC (made := alloc.vec.Vec.deref made) (u := alloc.vec.Vec.deref u)
    (by simpa only [Audit.deref_val] using h11) (by unfold Drawn; rw [p11 3 (by omega)]; exact hd7)
    (images := alloc.vec.Vec.deref images) (by rw [p11 7 le_rfl]; exact hi7.deref)) fun outs ho => ?_
  obtain ⟨mw, ms, st, -, -, hu, -⟩ := h11
  have hr := st.r3 (by omega)
  have ready := Packed.Is.ready hC.task st.pk ⟨by rw [st.rests.count, st.pk.places.2.1]; rfl, st.rests.taken⟩
    ⟨by rw [st.rests.summed.2.2.1], ⟨st.rests.summed.2.2.2.1, by rw [st.rests.summed.2.2.2.2, if_pos (by omega)]⟩,
      fun _ => ⟨0, hu.2.2 0⟩⟩
  refine meets_then (Q := fun _ z _ s' => C.At 18 z.1 s' ∧ C.R.Keeps 12 s11 s' ∧ C.p.own s' = C.p.own s11)
    (meets_weaken (hC.laws.checks x11 s11 γ _ st.stage hr.2 ready) (fun _ _ h => h) ?_) ?_
    fun e z => ⟨z.1, by simp [Std.uncurry, branch_err', residual_err'], rfl⟩
  · rintro r z v ⟨rfl, e, h⟩
    exact ⟨(), (), rfl, e, h⟩
  rintro _ ⟨x', c'⟩ _ s' ⟨h18, hk, hown⟩
  simp only [Std.uncurry, branch_ok', bind_tc_ok]
  refine meets_done ⟨outs, γ, rfl, rfl, h18, by rw [hk.r3 (by omega)]; exact hr.1,
    by rw [hk.word (by omega)]; exact st.word (by omega), hr.2, ?_⟩
  have e1 := hk.read (by omega); have e2 := hk.dy (by omega)
  exact ⟨by simpa only [e1, e2, hown] using ho.attempts, ho.rising, ho.cover, by simpa only [hown] using ho.m⟩
end Refine.MoulinMajorityFull.PackedRun
