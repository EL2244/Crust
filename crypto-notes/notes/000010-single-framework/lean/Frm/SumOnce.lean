import Frm.SumNeed
import Frm.DlDef
namespace Frm.Sum
open Skel.Dist Comp Lean.Grind
variable {Pt K HX HY : Type} [CommRing K] {us : List K}

theorem unif_add (hn : us.Nodup) (hm : ∀ x, x ∈ us) (a : K) (G : K → Rat) : (unif us).E (fun y => G (y + a)) = (unif us).E G :=
  letI := selfMod (K := K)
  (Dl.unif_shift (K := K) hn hm a G).symm
/-- The mask of shared serves step 2 of the one slot. -/
noncomputable def sharedMasked (hn : us.Nodup) (hm : ∀ x, x ∈ us) (W : List Pt) (x0 : K × K) :
    Masked (X₀ := K) (shared W Unit HX HY 1) (fun _ => .sum) (unif us) (fun u _ x => (x, u)) x0 (unif us) where
  add y δ := y + δ
  sh _ n δ u := if n = 2 then u + δ else u
  mass := mass_unif (List.ne_nil_of_mem (hm 0))
  hide y G := by
    rw [← unif_add hn hm y G]; exact E_congr _ fun δ => congrArg G (by grind)
  pres _ n δ G := by
    by_cases e : n = 2
    · simp only [e, if_true]; exact unif_add hn hm δ G
    · simp only [e, if_false]
  own a p m vs φ h _ y c u δ hp _ := by
    have l : vs.length = 1 := by
      have : vs.length ≤ 1 := by
        generalize e : some φ = o at y; cases y; split at e
        · assumption
        · cases e
      cases vs with
      | nil => exact absurd rfl h
      | cons _ _ => simp only [List.length_cons] at this ⊢; omega
    obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (pubs_some ((pubs_lift ..).symm.trans hp) 1 List.mem_cons_self)
    rw [onOne_yields y]
    simp only [l, h, if_true, if_false, Cache.val, lift, hz, Option.map_some, Option.getD_some]; grind
  keep a n δ a' p m vs φ h y c u := by
    by_cases e : n = 2
    · obtain rfl : vs = [] := List.length_eq_zero_iff.1 (by have := h.resolve_left fun k => k rfl; omega)
      rw [onOne_yields y]
      simp only [List.length_nil, Nat.zero_ne_one, if_false, if_true, Semiring.zero_mul]
    · simp only [e, if_false]
/-- **One mask for one step of one slot is enough.** The system of mask_two_steps and mask_two_slots, with one slot and two steps
that are plain sums, realizes the ideal execution with error 0, for a mask that is uniform in a finite ring. -/
theorem mask_once (hn : us.Nodup) (hm : ∀ x, x ∈ us) (ks : List K) (W : List Pt) (P : Pol Pt) (uY : List HY)
    (B : BoxPar Pt (K × K) K) (hc : B.cor = P.cor) (hB : Reads B) :
    Realizes 0 (schemeS (shared W Unit HX HY 1) (fun _ => .sum) P uY ((gbox B fun _ => True).on (vaultM Pt ks us)))
      (simAll (shared W Unit HX HY 1) (fun _ => .sum) P B (fun _ => True) (unif us) (Simu.id _ _))
      (ideal (shared W Unit HX HY 1) P B.x0 uY (vaultM Pt ks us)) :=
  gated_realizes _ _ P rfl onOne_local B hc hB _ uY _ (sharedMasked hn hm W B.x0) (Realizes.refl _)

end Frm.Sum
