import Refine.SeedEngine.Proof.Honest.WideBase
import Refine.SeedEngine.Proof.Honest.Draw
/-! # Drawn points modulo 2^n and P -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Wide
open Aeneas Aeneas.Std Rust seed_engine Classical Finset Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open HonestDraw

theorem drawWide_holds : DrawWide := by
  intro aes P setup seed k u rid x hP hD A w hw r a form G ho hu S hS X all On
  have hm := (degree_of hP.terms).1
  have n31 := hP.terms.2.2.1
  have lt : r.val < P.regions.val.length := by
    obtain ⟨-, -, -, -, N⟩ := hP.nodes w hw
    rcases ho with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at N <;> exact N.1
  have hs : G.slot.val < P.terms.slots.val := (hD.regions _ (region_eq lt ▸ List.getElem_mem lt : region P r.val ∈ _)).2.1
  have ft : ∀ j < P.terms.n.val, (k j).terms = P.terms ∧ (k j).me.val = j := fun j hj => ⟨(A.fit j hj).2.1, (A.fit j hj).2.2.1⟩
  have pts : ∀ j ∈ members S, (drawn aes P (k j) u rid (x j)).points w =
      total aes (k j) rid G (node P w) a.val (heldBits P w) form (phis P.terms G.slot.val j) ∧ (k j).terms.long = P.terms.long := fun j hj => by
    have := ft j (lt_of_member hS hj)
    refine ⟨?_, by rw [this.1]⟩
    rcases ho with ⟨e, rfl⟩ | ⟨e, rfl⟩ <;> simp only [drawn, drawnOn, e, G, hu, if_true, this.2]
  have cZ (h) (p : 1 ≤ h) := over_curve A rid G _ _ (fun u hu => slotZ_apart hP.terms p hs hu) hS
  cases e : (node P w).ring <;> simp only []
  · exact shares_of readQ (fun j hj => by rw [(pts j hj).1]; simp only [total, e, (pts j hj).2]; rfl)
      fun i _ => over_curve A rid G _ _ (fun u hu => slotQ_apart hP.terms hs hu) hS _
  · intro b p le
    refine shares_of (readZ P b) (Y := fun j i => down le (overSets (k j) rid G fun U κ => (phis P.terms G.slot.val j U).l (heldBits P w) * (X i κ : Lam (heldBits P w))))
      (fun j hj => ?_) fun i _ => ?_
    · rw [(pts j hj).1]
      simp only [total, e, (pts j hj).2, readZ, Vec.ls, List.map_map, Function.comp_def, down_eq, X]
    · refine (carry (down le) (down_zeta hm p le) (cZ _ (p.trans le) fun κ => X i κ)).congr (fun _ _ => rfl) ?_
      simp only [all, overAll, map_list_sum, List.map_map, Function.comp_def, map_natCast]
  · rename_i n
    intro p
    have eh : heldBits P w = n.val := by simp [heldBits, e]
    refine shares_of (readZ P n.val) (fun j hj => ?_) fun i _ => cZ _ p _
    rw [(pts j hj).1, eh]
    simp only [total, e, (pts j hj).2, readZ, Vec.ls_two, X, Nat.add_assoc]
    rfl
  · refine ⟨shares_of readP (fun j hj => by rw [(pts j hj).1]; simp only [total, e, (pts j hj).2]; rfl)
      fun i _ => over_curve A rid G _ _ (fun u hu => zeroP_apart (by omega)) hS _, fun j hj o own => ?_⟩
    obtain rfl : form = id := by
      rcases ho with ⟨-, f⟩ | ⟨o', -⟩
      exacts [f, by rw [o] at o'; cases o']
    have : (drawn aes P (k j) u rid (x j)).values w = total aes (k j) rid G (node P w) a.val 0 id 1 := by
      simp only [drawn, drawnOn, o, G, hu, (ft j hj).2, own, and_self, if_true]
    rw [this]
    simp only [total, e, Pi.one_apply, (ft j hj).1, show (1 : Weights).p = 1 from rfl, one_mul, over_owned A hj rid _ own]
    rfl
  · refine shares_of readSix (fun j hj => ?_) fun i _ => over_curve A rid G _ _
      (fun u hu => show IsUnit (0 - toSix (pointP u)) by simpa only [map_sub, map_zero] using (zeroP_apart (j := u) (by omega)).map toSix) hS _
    rw [(pts j hj).1]
    simp only [total, e, (pts j hj).2, phis, inSix_phi, X, Nat.add_assoc]
    rfl
  · exact shares_of readLarge (fun j hj => by rw [(pts j hj).1]; simp only [total, e, (pts j hj).2]; rfl)
      fun i _ => over_curve A rid G _ _ (fun u hu => zeroLarge_apart (by omega)) hS _
  · refine shares_of readLarge6 (fun j hj => ?_) fun i _ => over_curve A rid G _ _ (fun u hu => show IsUnit (0 - toLarge (Large.pointP u)) by
      simpa only [map_sub, map_zero] using (zeroLarge_apart (j := u) (by omega)).map toLarge) hS _
    rw [(pts j hj).1]
    simp only [total, e, (pts j hj).2, phis, inLarge_phi, X, Nat.add_assoc]
    rfl

end Refine.SeedEngine.Batch.Proof.Wide
