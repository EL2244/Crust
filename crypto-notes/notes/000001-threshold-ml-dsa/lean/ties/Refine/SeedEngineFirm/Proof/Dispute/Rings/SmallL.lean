import Refine.SeedEngineFirm.Proof.Dispute.Rings.Shared
import Refine.SeedEngineFirm.Proof.Dispute.Rings.Wide
/-! # Small values modulo 2^22 -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
open Two

theorem algebraL {P : Plan} (h : Valid P.terms) (w : firmBits P = 22) : Algebra (deadL (deg P)) P :=
  have hm : Degree (deg P) := (degree_of h).1
  { shape := ⟨degree_pos hm, hm.bounds.2.1, (by decide : 1 ≤ 3), le_rfl, (by norm_num : 2 ^ 22 ≤ 256 ^ 3), rfl, (by decide : 3 < 4), trivial,
      .inr (.inr (.inl ⟨_, rfl, by rw [word22]; omega, by rw [word22]; omega⟩))⟩
    coords := coordsL' hm
    zero := ⟨⟨List.length_replicate, fun c hc => List.eq_of_mem_replicate hc ▸ Nat.two_pow_pos 22, by
      rw [ofL, along]; exact sum_eq_zero fun c hc => by simp [show c < (deadL (deg P)).parts from mem_range.1 hc]⟩,
      (smallL hm 0).trans Nat.cast_zero, (smallL hm 1).trans Nat.cast_one, digits_zero (genL 22)⟩
    classes := fun r hr c => by
      rw [w] at hr
      rcases hr with (rfl | rfl | rfl | rfl) | (rfl | rfl) | ⟨n, h1, ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩ <;> try cases c
      · exact ⟨False.elim, fun _ => ⟨n, rfl, h1, h2⟩⟩
      · exact ⟨fun _ => congrArg _ (UScalar.eq_of_val_eq (h2.trans word22.symm)), fun k => absurd trivial k⟩
    weight := fun _ _ _ => rfl
    picks := ⟨fun _ => rfl, fun _ => rfl, (if_pos rfl : slotZ P.terms 22 0 = 0)⟩
    units := fun j hj l hl ne => by
      have := (degree_of h).2; have := h.2.2.2.2.1
      exact unit_digitsZ hm (by norm_num) (show j + 1 < 2 ^ degreeOf P.terms by omega) (show l + 1 < 2 ^ degreeOf P.terms by omega) (by omega)
    numbers := fun _ => smallL hm
    narrow := by rintro _ ⟨k, rfl, -⟩; exact ⟨id, rfl⟩
    sizes := ⟨rfl, by rw [show (deadL (deg P)).cls = 3 from rfl]; simp only [List.getD_cons_succ, List.getD_cons_zero]; rfl, (if_pos wideL).symm,
      fun l l' e => ofL_congr l l' fun c _ => e c⟩
    bits := fun _ => w }
theorem smallsL (W : Words64) {P : Plan} (h : Valid P.terms) (w : firmBits P = 22) {b} (hb : IsBase (deadL (deg P)) P b) :
    Smalls (deadL (deg P)) P b :=
  have hm : Degree (deg P) := (degree_of h).1
  have lt : P.terms.n.val + P.terms.slots.val - 1 < 2 ^ deg P := (degree_of h).2
  Core.smalls W (algebraL h w) hb
  { toSizes := (algebraL h w).sized rfl fun _ l => by
      rw [ofL, ofL, ← along_mod (n := 22) (two_pow_L le_rfl) _ _ (l[·]!)]
      refine along_congr _ fun c hc => congrArg _ ?_
      have hc : c < (deadL (deg P)).parts := hc
      by_cases k : c < l.length <;> simp [hc, k]
    sub := fun _ _ _ _ => subL hm hb.1
    mul := fun _ _ _ _ k k' => mulL hm hb.1 hb.2 k.1 k'.1
    inverse := fun _ _ k => inverseL hm hb.1 hb.2 k.1
    holder := fun j hj => holderL hm hb.1 j (by have := h.2.2.2.2.1; omega) (by have := h.2.2.1; omega)
    slot := fun s hs => by
      unfold field.Base.slot
      rw [show b.«class» = .Wide from hb.1]
      refine spec_bind (slot_spec _ s h hs) fun x hx => spec_mono (pt_digits hm hx.1) fun r hr => ?_
      have e : x.val = if s.val = 0 then 0 else P.terms.n.val + s.val := by
        refine inE_inj hm hx.1 (by split <;> omega) (hx.2.trans ?_)
        rw [slotE]; split
        exacts [(digits_zero _).symm, rfl]
      show (deadL _).IsPt r (slotZ P.terms 22 s.val)
      rw [e] at hr
      rw [slotZ]
      split <;> rename_i c
      · rwa [if_pos c, digits_zero] at hr
      · rwa [if_neg c] at hr
    power := fun k hk => powerL hm hb.1 k (by rwa [if_pos (.inr wideL)] at hk)
    lane := fun _ _ count i _ _ hr hp hv t _ => laneL hm hb.1 count i hr hp hv t
    factor := fun _ _ k => absurd wideL k
    wideFactor := fun _ _ _ k => ⟨by rw [Loose, if_pos wideL]; exact k.2 22 (by norm_num) (by norm_num), k.1⟩ }

end Refine.SeedEngineFirm.Dispute
