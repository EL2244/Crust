import MoulinHelped.Adaptive.Proof.PatchStagesRound
/-! # What the later stages of the patch keep -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Patch
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
variable {G : Setup} {D : Finset (Party G)} {j h : Party G} {X : Scene G} {δ : Bool → Vals}

namespace Stage
variable (S : SessionView G) (d : Transcript G) (κ : PrepResult G) (T : Table G) (e : Party G → Fin 64 → Pair) (y : Moved G) (ω : Coins G) {u : Use}
theorem third_off (hu : ∀ n, u ≠ .opening n) : SameAt u (mid D j S d κ h δ T) (third D j S d κ h δ T e) := by
  letI := Bad.of D
  refine (SameAt.refl _ _).add fun a b => ?_
  simp only [Finset.sum_apply]
  exact sum_eq_zero fun n _ => pads_off _ a b (hu n)
theorem third_at (n : Fin 32) : letI := Bad.of D; SameAt (.opening n) (mid D j S d κ h δ T +
    movePads (side d.task n) (.opening n) h (gap D S d T (mid D j S d κ h δ T) e n)) (third D j S d κ h δ T e) := by
  letI := Bad.of D
  intro a b
  simp only [third, Pi.add_apply, Finset.sum_apply]
  rw [sum_eq_single n (fun m _ hm => pads_off _ a b (by simpa using hm.symm)) (by simp)]
theorem fourth_off (hu : u ≠ .rounding) : SameAt u (third D j S d κ h δ T e) (fourth D j S d κ h δ T e) :=
  letI := Bad.of D; (SameAt.refl _ _).add fun a b => pads_off _ a b hu
theorem fifth_off (hu : u ≠ .rounding) : SameAt u (fourth D j S d κ h δ T e) (fifth D j S d κ h δ T e) :=
  letI := Bad.of D; (SameAt.refl _ _).add fun a b => pads_off _ a b hu
theorem late_off (hu : u ≠ .online) (a b : Party G) : late D j d h y ω a b u = 0 := by
  letI := Bad.of D
  simp only [late, Pi.add_apply]
  split_ifs <;> simp [lateOf_off _ a b hu, pads_off _ a b hu]
end Stage
open Stage

theorem patched_tail (H : Due D j X) (hh : (X.d.task.holders \ insert j D).min = h) (B : Base D j h δ X) (y : Moved G) (ω : Coins G) :
    Tail D j h δ y ω (patched D j X.crew X.d X.κ h δ y ω) X := by
  letI := Bad.of D
  have hc : G.corrupt = D := corrupt_of D
  have lead := H.lead_mem hh
  have held : h ∈ X.d.task.holders \ D := sdiff_subset_sdiff subset_rfl (subset_insert _ _) (Finset.mem_of_min hh)
  set ω' := patched D j X.crew X.d X.κ h δ y ω with e'
  have last {u : Use} (hu : u ≠ .online) : SameAt u (fifth D j X.crew X.d X.κ h δ ω.T ω.dith) ω'.T :=
    (SameAt.refl _ _).add (late_off X.d y ω hu)
  have p₃ {u : Use} (hu : ∀ n, u ≠ .opening n) := third_off (D := D) (j := j) (h := h) (δ := δ) X.crew X.d X.κ ω.T ω.dith hu
  have p₄ {u : Use} (hu : u ≠ .rounding) := fourth_off (D := D) (j := j) (h := h) (δ := δ) X.crew X.d X.κ ω.T ω.dith hu
  have p₅ {u : Use} (hu : u ≠ .rounding) := fifth_off (D := D) (j := j) (h := h) (δ := δ) X.crew X.d X.κ ω.T ω.dith hu
  have rest {u : Use} (h1 : u ≠ .rounding) (h2 : u ≠ .online) : SameAt u (third D j X.crew X.d X.κ h δ ω.T ω.dith) ω'.T :=
    same_trans (same_trans (p₄ h1) (p₅ h1)) (last h2)
  have deal (b : Bool) : SameAt (.point b) (mid D j X.crew X.d X.κ h δ ω.T) ω'.T ∧ SameAt (.deal b) (mid D j X.crew X.d X.κ h δ ω.T) ω'.T :=
    ⟨same_trans (p₃ (by simp)) (rest (by simp) (by simp)), same_trans (p₃ (by simp)) (rest (by simp) (by simp))⟩
  have core := round_core H hh ω.T ω.dith B (last (by simp))
    (same_trans (mid_off X.crew X.d X.κ δ ω.T _ (by simp) (by simp)) (p₃ (by simp))) (by
      rintro U (rfl | rfl | rfl) b
      · exact ⟨p₃ (by simp), p₃ (by simp)⟩
      · exact ⟨same_trans (p₃ (by simp)) (p₄ (by simp)), same_trans (p₃ (by simp)) (p₄ (by simp))⟩
      · exact deal b)
  refine ⟨deal, fun n hz i hi => ?_, fun i hi => ?_, fun i c hc' => ?_, fun h1 h2 => ⟨⟨rfl, rfl, rfl⟩, fun a b hab => ?_, fun _ _ => rfl, h1, h2,
    fun i hi n hn => ?_, fun h' hh' i hi => ?_, fun h' hh' => ?_⟩⟩
  · have s := same_trans (third_at (D := D) (j := j) (h := h) (δ := δ) X.crew X.d X.κ ω.T ω.dith n) (rest (by simp) (by simp))
    exact (s.pad X.crew i _).trans (pad_even (by rw [hc]; exact lead.2.2.2 n)
      (H.keyed.mono (side_subset _ _) (side_subset _ _)) _ (by rw [hc]; exact hz) (by rw [hc]; exact hi))
  · by_cases hR : i ∈ X.d.task.rounders
    · exact (core i (mem_sdiff.2 ⟨hR, (mem_sdiff.1 hi).2⟩)).2
    · simp only [Plan.roundingMessage, if_neg hR]
  · have : ¬ Live X.d c := fun l => l.2 hc'
    simp only [holds, ω', patched]
    split_ifs
    · unfold nth turned
      split_ifs <;> simp_all
    · rfl
  · have z {s : Finset (Party G)} (hs : s ⊆ X.d.task.parties) (m : h ∈ s \ D) (u : Use) (v : Party G → Vals) : movePads s u h v a b = 0 :=
      pads_rows (hc ▸ m) v (by
        rw [hc]
        exact hab.imp (mt fun x => sdiff_subset_sdiff hs subset_rfl x) (mt fun x => sdiff_subset_sdiff hs subset_rfl x))
    have l : late D j X.d h y ω a b = 0 := by
      simp only [late, Pi.add_apply]
      have sub : X.d.task.holders \ D ⊆ X.d.task.parties \ D := sdiff_subset_sdiff (Task.holders_subset _) subset_rfl
      rw [if_neg fun x => hab.elim (· (sub x.1)) (· (sub x.2.1)), zero_add]
      split_ifs
      · exact z (Task.holders_subset _) held _ _
      · rfl
    simp only [ω', patched, fifth, fourth, Pi.add_apply, l, z rounders_old lead.2.1, add_zero]
    rw [third, Pi.add_apply, Pi.add_apply, Finset.sum_apply, Finset.sum_apply, sum_eq_zero fun n _ => z (side_subset _ _) (lead.2.2.2 _) _ _,
      add_zero, mid_rows X.crew X.d X.κ δ ω.T hab]
  · rw [H.plan.1]
    exact (core i hi).1 n hn
  · obtain rfl : h = h' := WithTop.coe_injective (hh.symm.trans hh')
    intro v
    let P := X.d.task.holders \ D
    let π' : Table G := fun a b => if a ∈ P ∧ b ∈ P ∧ (a = j ∨ b = j) then ω.π a b else 0
    let R : Table G := if Role D j X.d then movePads X.d.task.holders .online h (Pi.single j (((1, -1) : Twin) • (wideOf (ω.wide h) - y.own))) else 0
    have o : SameAt .online ω.T (fifth D j X.crew X.d X.κ h δ ω.T ω.dith) := same_trans (same_trans (same_trans
      (mid_off X.crew X.d X.κ δ ω.T _ (by simp) (by simp)) (p₃ (by simp))) (p₄ (by simp))) (p₅ (by simp))
    have s : SameAt .online (ω.T + lateOf π' + R) ω'.T := fun a b => by
      simp only [ω', patched, late, Pi.add_apply, o a b, add_assoc, π', R, lateOf, if_true, P]
      split_ifs <;> simp [lateOf]
    have a := pad_late X.crew (H.keyed.mono (Task.holders_subset _) (Task.holders_subset _)) ω.T π' (hc ▸ hi)
    have b := late_split (u := .online) P j ω.π hi
    rw [hc] at a
    have c : padOver i X.d.task.holders (X.crew.holds (ω.T + lateOf π' + R) i).streams .online =
        padOver i X.d.task.holders (X.crew.holds (ω.T + lateOf π') i).streams .online +
          if Role D j X.d then (if i = j then v else if i = h then -v else 0) else 0 := by
      by_cases role : Role D j X.d
      swap
      · simp only [R, if_neg role, add_zero]
      have jm : j ∈ (X.d.task.holders \ G.corrupt).erase h := mem_erase.2 ⟨lead.2.2.1.symm, Finset.mem_of_min role.2⟩
      simp only [R, if_pos role]
      rw [pad_against (by rw [hc]; exact held) (H.keyed.mono (Task.holders_subset _) (Task.holders_subset _)) _ _ (by rw [hc]; exact hi), sum_pi_single', if_pos jm]
      congr 1
      by_cases e1 : i = h
      · rw [if_pos e1, if_neg (e1 ▸ lead.2.2.1), if_pos e1, ← cutL_apply, map_neg]; rfl
      · rw [if_neg e1, if_neg e1, Pi.single_apply]
        split_ifs
        · rfl
        · exact (cutL _).map_zero
    have er : X.d.task.holders \ insert j D = P.erase j := sdiff_insert _ _ _
    rw [er]
    show padOver i X.d.task.holders (X.crew.holds ω'.T i).streams .online + _ = padOver i X.d.task.holders (X.crew.holds ω.T i).streams .online + _ + _
    rw [s.pad, c, a, ← b]
    abel
  · obtain rfl : h = h' := WithTop.coe_injective (hh.symm.trans hh')
    rfl
end MoulinHelped.Adaptive.Patch
