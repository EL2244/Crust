import Aggregate.Circuit.Proof.Slot.Count
import Aggregate.Circuit.Proof.Slot.Main
import Aggregate.Unregistered.Proof.Key.SigFullIx

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered.SigFull

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8 Aggregate.Circuit.Rounds.Circ.Slot

theorem glue_of (z : ℕ → W) (h : ∀ g < 96, (row1W g).Ok z)
    (hx : ∀ k n, k < 6 → n < 256 → xB z k n = true → kP z k n = 0) : ∀ x ∈ glueAnds, x.Ok z := by
  have key : ∀ g < 96, ∀ e : Fin 16, nRow2 (nib (z (jw g)) e) (nib (z (mw g)) e) (nib (z (cw g)) e) := by
    intro g hg e
    have he := e.isLt
    have e1 : 16 * (g / 16) + (16 * (g % 16) + e) / 16 = g := by omega
    have e2 : (16 * (g % 16) + e) % 16 = e := by omega
    have hj : jN z (g / 16) (16 * (g % 16) + e) = nib (z (jw g)) e := by
      unfold jN; rw [e1]; congr 1; exact Fin.ext e2
    have hm : mN z (g / 16) (16 * (g % 16) + e) = nib (z (mw g)) e := by
      unfold mN; rw [e1]; congr 1; exact Fin.ext e2
    have := hx (g / 16) (16 * (g % 16) + e) (by omega) (by omega)
    unfold xB kP at this
    rw [hj, hm] at this
    obtain ⟨-, h2, h3⟩ := nib_complete _ _ this
    rw [h3 _ ((row1_iff _ _ _).1 ((row1W_ok z g).1 (h g hg)) e)]
    exact h2
  intro x hx
  simp only [glueAnds, List.mem_flatMap, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hx
  obtain ⟨p, hp, rfl | rfl | rfl⟩ := hx
  · exact h _ (by omega)
  · exact h _ (by omega)
  · exact (row2W_ok z p).2 ((row2_iff _ _ _ _ _ _).2 ⟨key _ (by omega), key _ (by omega)⟩)

theorem sel_zero (z : ℕ → W) (h : ∀ x ∈ row0 [], x.Ok z) : z selW = 0 := by
  have hs := row0_sel [] z h
  rwa [sw26, if_neg (by simp)] at hs

theorem cap_of (z : ℕ → W) (h : z selW = 0) : capRow.Ok z := by
  rw [capRow, pushW_ok, eval_wd, h, eval_kc]
  simp

theorem stream_eq (z : ℕ → W) (hs : z selW = 0) (h : ∀ x ∈ selAnds, x.Ok z) (hu1 : (u1 []).Ok tl z)
    (hu3 : ∀ u ∈ u3, u.Ok tl z) : Shake.shake256 (bytesToBits (ctB z)) 264 = lanesBytes (xofLanes8 sL z) 33 := by
  obtain ⟨hsel, -, -⟩ := sel_rows z h
  have hA := slot_absorb z hu3
  have h47 := unit_out (u1 []) tl z (u1_rc []) hu1
  rw [u1_t0] at h47
  have hinp : (u1 []).inp z = state tl z tXof := by
    rw [u1_inp]
    funext x y s
    have hl25 : (Circ.lane x y).val < 25 := (Circ.lane x y).isLt
    rw [hsel _ hl25, hs, pick0, state_apply]
    split_ifs with h17
    · rw [sw_hi [] (by simp) _ (by omega) (by omega)]; simp
    · simp
  rw [hinp] at h47
  rw [shake256_264, ← hA, ← h47, show (33 : ℕ) = 17 + 16 from rfl, lanesBytes_add]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine Shake.lanesBytes_congr fun l hl => ?_
    rw [stLanes_state _ _ _ _ (by omega), xofLanes8_sL z l (by omega), if_pos hl]
    rfl
  · refine Shake.lanesBytes_congr fun l hl => ?_
    rw [stLanes_state _ _ _ _ (by omega), xofLanes8_sL z (17 + l) (by omega), if_neg (by omega),
      Nat.add_sub_cancel_left]
    rfl

theorem borrow_none (z : ℕ → W) : ∀ (xs : List WordExpr) (c : Cx) (om : ℕ) (b : Option WordExpr),
    (∀ p ∈ (borrowP c xs om b).1, p.Ok z) → om < 2 ^ xs.length → val z 0 xs + bB z b ≤ om →
    (((borrowP c xs om b).2.getD (kc 0)).eval z).getLsbD 0 = false
  | [], c, om, none, _, _, _ => by simp [borrowP]
  | [], c, om, some e, _, ho, hb => by
      simp only [borrowP, Option.getD_some]
      simp only [val, bB, List.length_nil] at hb ho
      cases g : (e.eval z).getLsbD 0
      · rfl
      · rw [g] at hb; simp at hb; omega
  | x :: xs, c, om, none, hp, ho, hb => by
      simp only [borrowP] at hp ⊢
      simp only [val, bB, List.length_cons, pow_succ] at hb ho
      refine borrow_none z xs c (om / 2) _ hp (by omega) ?_
      have hx := Bool.toNat_le ((x.eval z).getLsbD 0)
      split_ifs <;> simp only [bB] <;> omega
  | x :: xs, c, om, some e, hp, ho, hb => by
      simp only [borrowP] at hp ⊢
      simp only [val, bB, List.length_cons, pow_succ] at hb ho
      refine borrow_none z xs _ (om / 2) _ (fun p hpm => hp p (List.mem_cons_of_mem _ hpm)) (by omega) ?_
      have h1 := hp _ (List.mem_cons_self ..) 0 (by unfold borrowOne; split_ifs <;> simp [mkP])
      have o1 : (1 : W).getLsbD 0 = true := by decide
      simp only [bB]
      rw [h1]
      unfold borrowOne
      split_ifs <;> simp only [mkP, bit_xor, bit_kc, zero_bit, o1] <;>
        rcases Bool.eq_false_or_eq_true ((x.eval z).getLsbD 0) with hx | hx <;>
        rcases Bool.eq_false_or_eq_true ((e.eval z).getLsbD 0) with he | he <;>
        simp only [hx, he, Bool.toNat_true, Bool.toNat_false] at hb ⊢ <;> simp <;> omega

theorem countList_eq : countList = countRows ++ [pushW (kc 0) (kc 0) (chain.2.getD (kc 0)) 1] := by
  rw [countList, countRows]

theorem count_of (z : ℕ → W) (h : ∀ x ∈ countRows, x.Ok z) (hh : hintCount z ≤ 55) : ∀ x ∈ countList, x.Ok z := by
  have hG : Slot.Good z countRows := h
  unfold countRows at hG
  rw [good_append] at hG
  obtain ⟨hcsa, hpk⟩ := hG
  have hp := pack_sem z _ hpk
  obtain ⟨-, hw⟩ := csaAll_sem z 0 _ _ hcsa
  have hhv := halve_sem z 6 (le_refl _) csaRun.1 num0 (fun p hpm => hp p (List.mem_append_left _ hpm))
  have hheads : ∀ p, wsum z p csaRun.2 = val z p num0 := fun p => wsum_heads z p _ csa_heads
  have e1 : ∑ p ∈ Finset.range 64, F z p hintLanes = ∑ p ∈ Finset.range 64, val z p num0 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← hheads]
    unfold csaRun
    rw [hw p (Finset.mem_range.1 hp)]
    simp [wsum]
  rw [← hint_total, e1, show (64 : ℕ) = 2 ^ 6 by norm_num, ← hhv] at hh
  have hb : ((chain.2.getD (kc 0)).eval z).getLsbD 0 = false :=
    borrow_none z halved.2.2 halved.1 55 none (fun p hpm => hp p (List.mem_append_right _ hpm))
      (by rw [halved_len.1]; norm_num) (by simp only [bB, add_zero]; exact hh)
  rw [countList_eq]
  intro x hx
  rcases List.mem_append.1 hx with hx | hx
  · exact h x hx
  · rw [List.mem_singleton.1 hx]
    refine (AndW.ok_push_iff _ _ _ _ z).2 fun i hi hm => ?_
    have : i = 0 := by
      by_contra g
      rw [show (1 : W) = 1#64 from rfl, BitVec.getLsbD_one] at hm
      simp [g] at hm
    rw [this, bit_kc, zero_bit, Bool.false_and]
    exact hb.symm

end Aggregate.Circuit.Unregistered.SigFull
