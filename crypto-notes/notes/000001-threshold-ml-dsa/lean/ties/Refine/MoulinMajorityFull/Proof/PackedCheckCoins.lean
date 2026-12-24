import Refine.MoulinMajorityFull.Proof.CheckTests
import Refine.MoulinMajorityFull.Proof.PackedCheckPlanCode
import Refine.MoulinMajorityFull.Proof.PointsSpecSmall
open Common Refine.MoulinMajorityFull.Check MoulinMajority
open moulin_majority_full.field.Fp.Insts
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset
open Refine.MoulinMajorityFull.Check (OpensP OpensQ Cols zeroOf quadAt)

open Classical
variable {G : Setup} {t : MoulinMajority.Task G} {L : link.received.Received} {l : Party G → Vals}

def zp (t : MoulinMajority.Task G) (l : Party G → Vals) (a : ℕ) (g : ℕ) : Moulin.Fp := zeroOf G.point t.dealers t.f fun j => (l j (a + g)).1
def zq (t : MoulinMajority.Task G) (l : Party G → Vals) (g : ℕ) : Fq := zeroOf G.point t.dealers t.f fun j => (l j g).2

theorem opened_first_spec (h0 : OpensP L t l .Dealers t.dealers 0#usize 0 8) (h1 : OpensP L t l .Dealers t.dealers 1#usize 8 8)
    (h2 : OpensQ L t l .Dealers t.dealers 2#usize 16) :
    packed.check.opened_first L ⦃ r =>
      if (Cols G.point t.dealers t.f 8 fun j g => (l j g).1) ∧ (Cols G.point t.dealers t.f 8 fun j g => (l j (8 + g)).1) ∧
        (Cols G.point t.dealers t.f 16 fun j g => (l j g).2) then
        (if quadAt (zp t l 8) 0 ≠ 0 then ∃ a b q, r = .Ok (a, b, q) ∧ Check.Is4 a (quadAt (zp t l 0) 0) ∧
          Check.Is4 b (quadAt (zp t l 8) 0) ∧ Check.Is8 q (coordsq.symm fun c => zq t l c) else r = .Err (.Failed .CoinRange))
      else r = .Err (.Failed .CoinDegree) ⦄ := by
  unfold packed.check.opened_first
  step with Check.listed_spec Moulin_majority_fullFieldExtendedExtFp87 fpLaws.ne h0
    (S := fun w => Check.Is4 w (quadAt (zp t l 0) 0)) (fun s hs => kp_at hs 0#usize (by decide)) as ⟨r0, hr0⟩
  split_ifs at hr0 with c0
  · obtain ⟨a, rfl, ha⟩ := hr0
    simp only [Check.branch_ok, bind_tc_ok]
    step with Check.listed_spec Moulin_majority_fullFieldExtendedExtFp87 fpLaws.ne h1
      (S := fun w => Check.Is4 w (quadAt (zp t l 8) 0)) (fun s hs => kp_at hs 0#usize (by decide)) as ⟨r1, hr1⟩
    split_ifs at hr1 with c1
    · obtain ⟨b, rfl, hb⟩ := hr1
      simp only [Check.branch_ok, bind_tc_ok]
      step with Check.listed_spec field.Fq.Insts.Moulin_majority_fullFieldExtendedExtFq165 fqLaws.ne h2
        (S := fun w => Check.Is8 w (coordsq.symm fun c => zq t l c)) (fun s hs => kq_read hs le_rfl)
        as ⟨r2, hr2⟩
      split_ifs at hr2 with c2
      · obtain ⟨q, rfl, hq⟩ := hr2
        simp only [Check.branch_ok, bind_tc_ok]
        refine spec_bind Check.is4_zero fun z0 hz0 => ?_
        step with kp_ne hb hz0 as ⟨bn, hbn⟩
        subst hbn
        have hc : (Cols G.point t.dealers t.f 8 fun j g => (l j g).1) ∧ (Cols G.point t.dealers t.f 8 fun j g => (l j (8 + g)).1) ∧
          (Cols G.point t.dealers t.f 16 fun j g => (l j g).2) := ⟨by simpa using c0, c1, c2⟩
        rw [Check.check_eq_ite _ (p := quadAt (zp t l 8) 0 ≠ 0) (by simp)]
        by_cases hz : quadAt (zp t l 8) 0 ≠ 0
        · rw [if_pos hz]
          simp only [Check.branch_ok, bind_tc_ok]
          refine (spec_ok _).2 ?_
          rw [if_pos hc, if_pos hz]
          exact ⟨a, b, q, rfl, ha, hb, hq⟩
        · simp [hc, hz]
      · have hc : ¬ ((Cols G.point t.dealers t.f 8 fun j g => (l j g).1) ∧ (Cols G.point t.dealers t.f 8 fun j g => (l j (8 + g)).1) ∧
          (Cols G.point t.dealers t.f 16 fun j g => (l j g).2)) := fun h => c2 h.2.2
        simp [hr2, hc]
    · have hc : ¬ ((Cols G.point t.dealers t.f 8 fun j g => (l j g).1) ∧ (Cols G.point t.dealers t.f 8 fun j g => (l j (8 + g)).1) ∧
        (Cols G.point t.dealers t.f 16 fun j g => (l j g).2)) := fun h => c1 h.2.1
      simp [hr1, hc]
  · have hc : ¬ ((Cols G.point t.dealers t.f 8 fun j g => (l j g).1) ∧ (Cols G.point t.dealers t.f 8 fun j g => (l j (8 + g)).1) ∧
      (Cols G.point t.dealers t.f 16 fun j g => (l j g).2)) := fun h => c0 (by simpa using h.1)
    simp [hr0, hc]

theorem second_fold_spec {P : Plan} (hP : Check.Sized P) (hPp : P = Packed.plan t) (tries k : Usize) (htr : tries.val = t.attempts)
    (hk : k.val = t.slots) (hk0 : 0 < t.slots) (hk1 : t.slots ≤ 256) (hK : t.attempts ≤ 64) (hD : Check.Apart t.dealers t.f)
    (hl : ∀ j ∈ t.dealers, l j = cut (8, 0) (l j)) (h0 : OpensP L t l .Dealers t.dealers 0#usize 0 8) :
    packed.check.second_fold L tries k ⦃ r => match Check.coinOf t l with
      | some ρ => if ∀ e ∈ Icc 1 P.k2, ρ.1 ≠ (e : Check.E4) then ∃ a, r = .Ok a ∧ Check.Is4 a ρ.1 else r = .Err (.Failed .CoinRange)
      | none => r = .Err (.Failed .CoinDegree) ⦄ := by
  unfold packed.check.second_fold
  step with packed_products_spec tries k htr hk hk0 hk1 hK as ⟨p, hp⟩
  exact Check.last_coin_spec hP p (by rw [hp, hPp]) hD hl h0
end Refine.MoulinMajorityFull.Packed
