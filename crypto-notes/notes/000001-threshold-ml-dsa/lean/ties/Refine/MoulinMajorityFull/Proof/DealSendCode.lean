import Refine.MoulinMajorityFull.Proof.DealAdd
import Refine.MoulinMajorityFull.Proof.QuorumWeight
import Moulin.Proof.Chain.GateInst
open Common Rust Moulin
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full MoulinMajority
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)
variable [X : MoulinMajority.Rust.Ext]

def rowOf {α : Type} (c k : ℕ) (l : List α) : List α := (l.drop (c * k)).take c

omit X in
theorem send_loop_spec (rows : secret.Secret (alloc.vec.Vec field.Fp)) (rows_q : secret.Secret (alloc.vec.Vec field.Fq))
    (cP : Usize) (bP : U32) (mP : U64) (form_q : wire.Vector) (out : alloc.vec.Vec U8) (strings : Usize)
    (hbP : bP.val = 44) (hbQ : form_q.bits.val = 23)
    (hg : ∀ a ∈ rows.val, fpLaws.good a) (hgq : ∀ a ∈ rows_q.val, fqLaws.good a)
    (hlP : rows.val.length = cP.val * strings.val) (hlQ : rows_q.val.length = form_q.count.val * strings.val)
    (hs1 : 1 ≤ strings.val)
    (hroom : out.val.length + strings.val * ((cP.val * 44 + 7) / 8 + (form_q.count.val * 23 + 7) / 8) ≤ Usize.max)
    (hfit : cP.val * (strings.val + 1) * 44 ≤ Usize.max ∧ form_q.count.val * (strings.val + 1) * 23 ≤ Usize.max) :
    engine.deal.Deal.send_loop ⟨1#usize, strings⟩ rows rows_q cP bP mP form_q out ⦃ r => r.1 = form_q ∧
      bytes r.2.val = bytes out.val ++ (List.range' 1 (strings.val - 1)).flatMap (fun k =>
           Bits.wrote 44 (Bits.residues fpLaws (rowOf cP.val k rows.val)) ++
             Bits.wrote 23 (Bits.residues fqLaws (rowOf form_q.count.val k rows_q.val))) ⦄ := by
  unfold engine.deal.Deal.send_loop
  set F := fun k => Bits.wrote 44 (Bits.residues fpLaws (rowOf cP.val k rows.val)) ++
    Bits.wrote 23 (Bits.residues fqLaws (rowOf form_q.count.val k rows_q.val)) with hF
  have hPm : Moulin.P < 2 ^ 44 := by norm_num [Moulin.P]
  have hq : q < 2 ^ 23 := by norm_num [q]
  refine span_loop _ (fun k (o : alloc.vec.Vec U8) => 1 ≤ k ∧
      bytes o.val = bytes out.val ++ (List.range' 1 (k - 1)).flatMap F ∧
      o.val.length ≤ out.val.length + (k - 1) * ((cP.val * 44 + 7) / 8 + (form_q.count.val * 23 + 7) / 8))
    _ _ _ _ (by simpa using hs1) ⟨le_refl _, by simp, by simp⟩ ?_ ?_
  · intro k it it' o hk en I0
    obtain ⟨I1, I2, I3⟩ := I0
    simp only [engine.deal.Deal.send_loop.body, en, bind_tc_ok, secret.Secret.Insts.CoreOpsDerefDeref.deref]
    have hk1 : cP.val * (k.val + 1) ≤ rows.val.length := by rw [hlP]; exact Nat.mul_le_mul_left _ (by omega)
    have hk2 : form_q.count.val * (k.val + 1) ≤ rows_q.val.length := by rw [hlQ]; exact Nat.mul_le_mul_left _ (by omega)
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    step as ⟨st, hst, _⟩
    step as ⟨i6, hi6⟩
    step as ⟨i7, hi7⟩
    step as ⟨i8, hi8⟩
    step as ⟨stq, hstq, _⟩
    have erow : st.val = rowOf cP.val k.val rows.val := by
      rw [hst, hi3, hi5, hi4]; unfold List.slice rowOf; congr 1; rw [Nat.mul_succ]; omega
    have erowq : stq.val = rowOf form_q.count.val k.val rows_q.val := by
      rw [hstq, hi6, hi8, hi7]; unfold List.slice rowOf; congr 1; rw [Nat.mul_succ]; omega
    have hk1' : cP.val * k.val + cP.val ≤ rows.val.length := by rw [← Nat.mul_succ]; exact hk1
    have hk2' : form_q.count.val * k.val + form_q.count.val ≤ rows_q.val.length := by rw [← Nat.mul_succ]; exact hk2
    have lrow : st.val.length = cP.val := by rw [erow]; simp [rowOf]; omega
    have lrowq : stq.val.length = form_q.count.val := by rw [erowq]; simp [rowOf]; omega
    have gst : ∀ a ∈ st.val, fpLaws.good a := fun a ha => hg a (by rw [erow] at ha; unfold rowOf at ha; exact List.mem_of_mem_drop (List.mem_of_mem_take ha))
    have gstq : ∀ a ∈ stq.val, fqLaws.good a := fun a ha => hgq a (by rw [erowq] at ha; unfold rowOf at ha; exact List.mem_of_mem_drop (List.mem_of_mem_take ha))
    have hres : ∀ y ∈ Bits.residues fpLaws st.val, y < 2 ^ 44 := by
      intro y hy; simp only [Bits.residues, List.mem_map] at hy; obtain ⟨a, _, rfl⟩ := hy
      exact lt_trans (ZMod.val_lt _) hPm
    have hresq : ∀ y ∈ Bits.residues fqLaws stq.val, y < 2 ^ 23 := by
      intro y hy; simp only [Bits.residues, List.mem_map] at hy; obtain ⟨a, _, rfl⟩ := hy
      exact lt_trans (ZMod.val_lt _) hq
    have hf1 : cP.val * 44 ≤ Usize.max :=
      le_trans (Nat.mul_le_mul_right 44 (Nat.le_mul_of_pos_right _ (by omega))) hfit.1
    have hf2 : form_q.count.val * 23 ≤ Usize.max :=
      le_trans (Nat.mul_le_mul_right 23 (Nat.le_mul_of_pos_right _ (by omega))) hfit.2
    have hkm : (k.val - 1) * ((cP.val * 44 + 7) / 8 + (form_q.count.val * 23 + 7) / 8) +
        ((cP.val * 44 + 7) / 8 + (form_q.count.val * 23 + 7) / 8) ≤
        strings.val * ((cP.val * 44 + 7) / 8 + (form_q.count.val * 23 + 7) / 8) := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by omega)
    step with Bits.vector_write_values_spec fpLaws { count := cP, bits := bP, modulus := mP } o st gst
      (by simp [hbP]) (by simpa using lrow) (by simpa [hbP] using hres) (by simpa [hbP] using hf1)
      (by have hroom1 : o.val.length + (cP.val * 44 + 7) / 8 ≤ Usize.max := by omega
          simpa [hbP] using hroom1) as ⟨o1, ho1⟩
    have lo1 : o1.val.length = o.val.length + (cP.val * 44 + 7) / 8 := by
      have := congrArg List.length ho1; simp [bytes, lrow, hbP] at this; omega
    step with Bits.vector_write_values_spec fqLaws form_q o1 stq gstq (by rw [hbQ]; omega) (by simpa using lrowq)
      (by rw [hbQ]; exact hresq) (by rw [hbQ]; exact hf2) (by rw [lo1, hbQ]; omega) as ⟨o2, ho2⟩
    refine ⟨_, rfl, by omega, ?_, ?_⟩
    · rw [ho2, ho1, I2, show k.val + 1 - 1 = (k.val - 1) + 1 by omega, List.range'_1_concat, List.flatMap_append,
        List.flatMap_singleton, hbQ, show 1 + (k.val - 1) = k.val by omega, erow, erowq]
      simp [hF, List.append_assoc, hbP]
    · have := congrArg List.length ho2; simp [bytes, lrowq, hbQ] at this
      rw [show k.val + 1 - 1 = (k.val - 1) + 1 by omega, Nat.succ_mul]; omega
  · intro it it' o en I0
    simp only [engine.deal.Deal.send_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, I0.2.1⟩
end Refine.MoulinMajorityFull
