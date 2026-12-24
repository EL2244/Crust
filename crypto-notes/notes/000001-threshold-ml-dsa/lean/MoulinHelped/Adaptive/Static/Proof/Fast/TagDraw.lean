-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.TagDraw`.
import MoulinHelped.Adaptive.Static.Proof.Fast.TagDrawStep
open MoulinMajority
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Tags
set_option exponentiation.threshold 400
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Hand
open scoped ENNReal
variable {G : Setup} {g : Oracles} {w : World G} {s : State G} {ds : List (Due G)} {Γ : Ghost G} {C : Crowd G} {i : Party G}
  {d : Transcript G} {k : ℕ} {v : Vals}
variable (hG : G.Ok) (good : Good s Γ g w ds) (hC : C ∈ crowds s w ds) (ht : Tests C) (re : s.Reached C i d) (st : C.at d = C.lag k)
  (hk : k ∈ Icc 3 5) (un : drew s C.no k = none)
include good hC ht hk un in
theorem budget_drawn (ns : ¬ Γ.stuck C.no) : budget (drawnState w s C d k v) Γ w ds + (if k = 5 then 2 else 0) = budget s Γ w ds := by
  have mem : C.no ∈ range ds.length := mem_range.2 ((List.getElem?_eq_some_iff.1 (good.at hC)).1.trans_eq List.length_mapIdx)
  have term (m : ℕ) : ((crowds (drawnState w s C d k v) w ds)[m]?.elim 0 fun C₂ => (if Shut (drawnState w s C d k v) C₂ Γ then 192 else 0) +
      if Tests C₂ ∧ ¬ Γ.stuck C₂.no ∧ drew (drawnState w s C d k v) m 5 = none then 2 else 0) = (crowds s w ds)[m]?.elim 0 fun C₂ =>
        (if Shut s C₂ Γ then 192 else 0) + if Tests C₂ ∧ ¬ Γ.stuck C₂.no ∧ drew (drawnState w s C d k v) m 5 = none then 2 else 0 := by
    rw [crowds_drawn good hk un]; cases (crowds s w ds)[m]? <;> rfl
  rw [budget, budget, sum_congr rfl fun m _ => term m, add_assoc, ← add_sum_erase _ _ mem, ← add_sum_erase _ _ mem,
    sum_congr rfl fun m hm => by rw [drew_else (by decide) (.inl (ne_of_mem_erase hm))], good.at hC, Option.elim, Option.elim]
  have : ((if Tests C ∧ ¬ Γ.stuck C.no ∧ drew (drawnState w s C d k v) C.no 5 = none then 2 else 0) + if k = 5 then 2 else 0) =
      if Tests C ∧ ¬ Γ.stuck C.no ∧ drew s C.no 5 = none then 2 else 0 := by
    by_cases c : k = 5
    · subst c; rw [drew_self, if_neg (fun x => nomatch x.2.2), if_pos rfl, if_pos (And.intro ht (And.intro ns un))]
    · rw [drew_else (by decide) (.inr (Ne.symm c)), if_neg c, add_zero]
  omega
include hG good hC ht re st hk un in
theorem bad_drawn (nb : ¬ Bad s Γ w ds) (coin : element v C.coinAt = 0) (h2 : element v 2 = 0)
    (h5 : k = 5 → (∀ m ∈ [0, 1, 2, 4], element v m = 0) ∧ element v 3 = 0) (h : Bad (drawnState w s C d k v) Γ w ds) :
    k = 5 ∧ let z := wide (C.z d) + element v 5; Dirty4 (errs s C d) ∧ z.1 = 0 ∨ Dirty8 (errs s C d) ∧ z.2 = 0 := by
  have ok := good.ok hC
  have k0 : k ≠ 0 := by have := mem_Icc.1 hk; omega
  have past : C.lag 2 < C.at d := st ▸ lag_lt (by decide) (mem_Icc.1 hk).1
  obtain ⟨C', h', ns, bad⟩ := h
  obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 h'
  rw [crowds_drawn good hk un] at hm
  obtain ⟨C₂, e, rfl⟩ := Option.map_eq_some_iff.1 hm
  have h₂ := List.mem_of_getElem? e
  obtain rfl : C₂.no = m := (good.well.tidy.crowds.2 _ _ e).1
  by_cases c : C₂.no = C.no
  · obtain rfl : C₂ = C := Option.some.inj (e.symm.trans (c ▸ good.at hC))
    rw [Pi.single_eq_same] at bad ns
    rcases bad with rt | ⟨dr, fl⟩
    · refine absurd ⟨C₂, hC, ns, .inl ⟨ht, rt.2.1, fun τ hτ at2 => ?_⟩⟩ nb
      have := rt.2.2 τ hτ at2
      rw [RootAt, errs_drawn hG ok ht k0 (rep_tag hG good.well.tidy hC ht re past hτ at2) h2, turned_r hG ok ht coin] at this
      exact this.imp_right fun x => ⟨x.1, hidden_turned hG ok ht x.2⟩
    · obtain rfl : k = 5 := by
        by_contra ne
        have un5 : drew s C₂.no 5 = none := by
          obtain rfl | rfl : k = 3 ∨ k = 4 := by have := mem_Icc.1 hk; omega
          exacts [good.before hC hG (k := 4) (by decide) (good.before hC hG (k := 3) (by decide) un), good.before hC hG (k := 4) (by decide) un]
        rw [show (turned v C₂).no = C₂.no from rfl, drew_else (by decide) (.inr (Ne.symm ne)), un5] at dr
        cases dr
      have rep := rep_coin hG good.well.tidy hC ht re past
      rw [coin_drawn, show coinDigest s (turned v C₂) = coinDigest s C₂ from rfl, errs_drawn hG ok ht k0 rep h2, errs_congr rep,
        turned_z hG ok ht coin (h5 rfl).1 (h5 rfl).2, z_congr rep] at fl
      exact ⟨rfl, fl⟩
  · rw [Pi.single_eq_of_ne c, turned_zero] at bad ns
    have er (t₂ : Tests C₂) (d') : errs (drawnState w s C d k v) C₂ d' = errs s C₂ d' := by
      rw [errs, errs, first, first, base_other good hC hk ht h₂ t₂ c]
    refine absurd ⟨C₂, h₂, ns, bad.imp (fun rt => ⟨rt.1, rt.2.1, fun τ hτ at2 => ?_⟩) fun ⟨dr, fl⟩ => ?_⟩ nb
    · have := rt.2.2 τ hτ at2
      rwa [RootAt, er rt.1] at this
    · rw [drew_else (by decide) (.inl c)] at dr
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 dr
      rw [coin_drawn, er (good.drawn h₂ (by decide) hy).2.1] at fl
      exact ⟨dr, fl⟩
include hG good hC ht re st hk un in
theorem pot_drawn (enters : Enters) (nb : ¬ Bad s Γ w ds) :
    avg (unif (Fin 128 → Twin)) (fun u => pot (after w s C d k u) Γ w ds) + (if k = 5 then 1 / 2 ^ 346 else 0) ≤ pot s Γ w ds := by
  have hk' : k = 3 ∨ k = 4 ∨ k = 5 := by have := mem_Icc.1 hk; omega
  have ns := good.unstuck hC hG ht re enters (st ▸ lag_lt (by decide) (mem_Icc.1 hk).1)
  have bad (u) := bad_drawn (v := noted (C.t.receivers ≠ ∅) k C.r (errs s C d) u) hG good hC ht re st hk un nb (coin_noted ht hk' ..)
    (noted_off _ hk' _ _ _ (by decide) nofun (by split_ifs <;> omega)) (by
      rintro rfl
      exact ⟨fun m hm => noted_off _ hk' _ _ _ (by simp at hm; omega) (by simp at hm; omega) (by simp at hm ⊢; omega),
        noted_off _ hk' _ _ _ (by decide) nofun (by simp)⟩)
  have bud (u) := budget_drawn (d := d) (v := noted (C.t.receivers ≠ ∅) k C.r (errs s C d) u) good hC ht hk un ns
  rw [pot, if_neg nb, zero_add]
  by_cases c : k = 5
  · subst c
    have le : ∀ u, pot (after w s C d 5 u) Γ w ds + 2 * (1 / 2 ^ 346) ≤ (let z := wide (C.z d) + element (picked (C.t.receivers ≠ ∅) 5 (errs s C d) (nth u)) 5
        if Dirty4 (errs s C d) ∧ z.1 = 0 ∨ Dirty8 (errs s C d) ∧ z.2 = 0 then 1 else 0) + budget s Γ w ds * (1 / 2 ^ 346) := fun u => by
      rw [pot, ← bud (nth u), if_pos rfl, Nat.cast_add, add_mul, add_assoc]
      refine add_le_add ?_ le_rfl
      dsimp only
      split_ifs with h1 h2
      exacts [le_rfl, absurd ((element_noted _ _ hk' _ _ (n := 5) (by decide)).1 ▸ (bad _ h1).2) h2, zero_le, le_rfl]
    have := Up.mean_mono (unif (Fin 128 → Twin)) fun u _ => le u
    rw [Up.mean_add, Up.mean_add, Up.mean_const, Up.mean_const, two_mul, ← add_assoc] at this
    rw [if_pos rfl]
    exact (ENNReal.add_le_add_iff_right (by simp)).1 (this.trans ((add_le_add (test_rare ..) le_rfl).trans_eq (add_comm ..)))
  · rw [if_neg c, add_zero]
    refine Up.mean_le _ fun u _ => ?_
    rw [pot, after, if_neg fun h => c (bad _ h).1, zero_add, ← bud (nth u), if_neg c, add_zero]

theorem draws_of (enters : Enters) : Draws := by
  intro G g s Γ w ds C a k Φ hG good nb hC ht re st hk un one L
  have mem := List.mem_of_getElem? hC
  have no : C.no = a.own.1 := (good.well.tidy.crowds.2 _ _ hC).1
  have law : L s a = (unif (Fin 128 → Twin)).map (after w s C a.transcript k) := by
    refine (retag_eq hG good.well hC ht re st hk un).trans (congrArg (PMF.map · _) (funext fun u => ?_))
    dsimp only
    rw [virt, shift_world]; rfl
  refine ⟨?_, fun n => ⟨?_, fun s' hs => ?_⟩⟩
  · rw [law, Up.mean_map, Up.mean_map]
    have p := pot_drawn hG good mem ht re st.2 hk un enters nb
    obtain rfl | rfl | rfl : k = 3 ∨ k = 4 ∨ k = 5 := by have := mem_Icc.1 hk; omega
    · exact add_le_add (mean_third hG good mem ht re Φ st.2 un).le (le_self_add.trans p)
    · exact add_le_add (mean_fourth hG good mem ht re Φ st.2 un).le (le_self_add.trans p)
    · refine (add_le_add (mean_fifth enters hG good mem ht re Φ nb st.2 un one) le_rfl).trans ?_
      rw [add_assoc, add_comm (1 / 2 ^ 346)]
      exact add_le_add le_rfl p
  · let ε := mask s Γ (crowds s w ds) n
    have z : ε a.own.1 = 0 := no ▸ (mask_at (good.at mem)).trans (if_neg fun c => c.2.2
      (some_tag hG good.well.tidy mem ht re (by decide) (st.2 ▸ lag_lt (by decide) (mem_Icc.1 hk).1)))
    have W := well_shift (ε := ε) hG good.well (fun m C₂ h => ?_) s.fast.drawn
    swap
    · obtain rfl : C₂.no = m := (good.well.tidy.crowds.2 _ _ h).1
      by_cases c : Shut s C₂ Γ
      · exact .inr ⟨2, c.1, by decide, fun τ hτ x => c.2.2 ⟨τ, hτ, x⟩, ⟨nofun, nofun, nofun⟩, .inl (cut_mask h)⟩
      · exact .inl ((mask_at h).trans (if_neg c))
    have hC' : (((shift (virt w s) ε).world (virt w s)).crowds ds)[a.own.1]? = some C := by
      rw [crowds_shift good.well.owes, hC, z, Option.map_some, turned_zero]
    have := retag_eq hG W hC' ht ⟨re.1, re.2, re.3, re.4, re.5, re.6⟩ st hk un
    rw [virt, shift_world] at this
    rw [law, PMF.map_comp]
    refine Eq.trans this (congrArg (PMF.map · _) (funext fun u => ?_))
    show _ = (shift w (mask (after w s C a.transcript k u) Γ _ n)).state (after w s C a.transcript k u)
    dsimp only
    rw [after, mask_drawn good hk un, shift_world, shift_world]
    exact congrArg (fun x : State G => ({ x with fast.drawn := drawnAt s C a.transcript k _ } : State G))
      ((state_add w _ _ s).trans ((congrArg (fun e => (shift w e).state s) (add_comm ..)).trans (state_add w _ _ s).symm))
  · rw [law] at hs
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hs
    exact mask_drawn good hk un
end MoulinHelped.Adaptive.Tags
