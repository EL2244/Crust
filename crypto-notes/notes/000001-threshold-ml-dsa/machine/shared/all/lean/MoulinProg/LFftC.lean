import MoulinProg.LFftB
/-! Contracts for the transforms modulo P. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.JCode Lean.Grind Classical
variable (O : Oracle) {p : Nat} [FermatPrime p]
attribute [local instance] Semiring.natCast Ring.intCast

theorem lf_mont_val {r : Nat} {x : FP} (h : r < 16291530649) (e : (nat r : FP) * sc Fields.P = sc Fields.P * x) : r = x.val := by
  have z := sc_ne Md.P
  have k : ((nat r : FP) - x) * sc Fields.P = 0 := by grind
  rcases Field.of_mul_eq_zero k with k | k
  · rw [← val_nat (p := Fields.P) h]; congr 1; grind
  · exact absurd k z
theorem lf_nat_eq {r : Nat} {x : FP} (h : r < 16291530649) (e : (nat r : FP) = x) : r = x.val := by rw [← e, val_nat h]
theorem roots_spec {t : Vec} {n : Nat} {ω : FP} (ht : t.size = 2 * n) (hn : n < 2 ^ 30) : j_roots.Does O [ω.val] [t] fun _ out => IsRoots (out 0) n ω := by
  have bw : ω.val < 16291530649 := val_lt ω
  have c0 : (nat 3424937442 : FP) = sc Fields.P * (2 : FP) ^ 22 := by rw [sc_P]; decide +kernel
  have c1 : (nat 4373834064 : FP) = sc Fields.P * (2 : FP) ^ 43 := by rw [sc_P]; decide +kernel
  have hp := Md.P
  vc_start
  vc
  obtain ⟨bb, eb⟩ := h_j_up
  rw [nat_val] at eb
  vc_for r = (ω ^ k).val ∧ ∀ z, z < 2 * k → rd t z = (ω ^ (z / 2) * (2 : FP) ^ (22 + 21 * (z % 2))).val
  · exact ⟨by rw [Semiring.pow_zero, Zp.val_one], nofun⟩
  · have br : r < 16291530649 := inv.1 ▸ val_lt _
    have er : (nat r : FP) = ω ^ k := by rw [inv.1, nat_val]
    vc
    refine ⟨lf_mont_val h_j_montp.1 (by rw [h_j_montp.2, er, eb, Semiring.pow_succ]; grind), fun z hz => ?_⟩
    rw [rd_wr]; split
    · next e => rw [e.1, show (2 * k + 1) / 2 = k by omega, show (2 * k + 1) % 2 = 1 by omega]
                exact lf_mont_val h_j_montp_1.1 (by rw [h_j_montp_1.2, er, c1]; generalize (2 : FP) ^ 43 = T; grind)
    rw [rd_wr]; split
    · next e => rw [e.1, show (2 * k) / 2 = k by omega, show (2 * k) % 2 = 0 by omega]
                exact lf_mont_val h_j_montp_0.1 (by rw [h_j_montp_0.2, er, c0]; generalize (2 : FP) ^ 22 = T; grind)
    · exact inv.2 z (by simp only [size_wr] at *; omega)
  · vc
    exact ⟨sz_t, fun z hz => inv.2 z (by omega)⟩
section
variable {y a t u : Vec} {c n : Nat} {f : Nat → FP}
theorem norm_spec (ha : IsL a n f) : j_norm.Does O [] [a] fun _ out => IsV (out 0) n f := by
  obtain ⟨h1, h2, h3⟩ := ha
  vc_start
  vc_for Fill a a₀ (fun k => (f k).val) i
  · exact Fill.start
  · have e := inv.here
    have b : rd a i < 2 ^ 42 := e ▸ h2 i
    vc
    refine inv.wr (by omega) (lf_nat_eq h_j_redp.2 ?_)
    rw [h_j_redp.1, ← h3 i (by omega), ← e]
    exact nat_of_mod (p := Fields.P) _
  · vc
    exact inv.is (by omega)
theorem turn_spec {s : Nat → FP} (ha : a.size = c * n) (hy : IsL y (c * n) f) (hu : IsV u n fun k => sc Fields.P * s k) (hc : c < 2 ^ 20) (hn : n < 2 ^ 20) :
    j_turn.Does O [c] [a, y, u] fun _ out => IsV (out 0) (c * n) fun z => s (z / c) * f (c * opp n (z / c) + z % c) := by
  obtain ⟨h1, h2, h3⟩ := hy
  have su := hu.size
  have sa : c * n ≤ 2 ^ 20 * 2 ^ 20 := Nat.mul_le_mul (by omega) (by omega)
  vc_start
  vc_for Fill a a₀ (fun z => (s (z / c) * f (c * opp n (z / c) + z % c)).val) (c * k)
  · exact Fill.start
  · have kn : k < n := by omega
    have l := @lf_row_le c k n kn
    have on : opp n k < n := by unfold opp; split <;> omega
    have l' := @lf_row_le c _ n on
    have uk := hu.get (i := k) kn
    have bu : rd u k < 16291530649 := uk ▸ val_lt _
    have eo : (if k = 0 then 0 else u.size - k) = opp n k := by rw [su]; rfl
    have lo : c * (if k = 0 then 0 else u.size - k) ≤ 2 ^ 40 := by rw [eo]; omega
    vc_step 2
    subst hw
    obtain rfl : o = c * opp n k := by rw [ho]; rfl
    vc_for Fill a a_0 (fun z => (s (z / c) * f (c * opp n (z / c) + z % c)).val) (c * k + z)
    · exact inv
    · have b := h2 (c * opp n k + z)
      vc
      exact inv.wr (by omega) (lf_mont_val h_j_montw.1 (by
        rw [h_j_montw.2, h3 _ (by omega), uk, nat_val, (lf_row_div hi_z).1, (lf_row_div hi_z).2]; grind))
    · vc
      exact inv.cast (by rw [Nat.mul_add]; omega)
  · vc
    exact inv.is (by omega)
/-- The tables of j_odd. -/
def IsOdd (t u : Vec) : Prop := IsRoots t 972 (zetaL ^ 2) ∧ IsV u 972 fun k => sc Fields.P * (zetaL ^ k * (nat 972)⁻¹)
theorem oddtab_spec (ht : t.size = 1944) (hu : u.size = 972) : j_oddtab.Does O [] [t, u] fun _ out => IsOdd (out 0) (out 1) := by
  have hp := Md.P
  have r := roots_spec O (ω := zetaL ^ 2) (n := 972) ht (by omega)
  rw [show (zetaL ^ 2).val = 7225472427 by decide +kernel] at r
  have pw := @powers_spec O _ _ Md.P u zetaL
  rw [show zetaL.val = 16190263251 by decide +kernel] at pw
  vc_start
  vc_call r
  vc_call pw
  vc_call vscale_spec O Md.P (x := (nat 972)⁻¹) h_j_powers (by rw [sc_P]; decide +kernel)
  vc
  exact ⟨h_j_roots, hu ▸ h_j_vscale.congr fun k _ => by grind⟩
theorem lf_zeta2 : (zetaL ^ 2) ^ (972 / 2) = -1 ∧
    (zetaL ^ 2) ^ (972 / 3) * (zetaL ^ 2) ^ (972 / 3) + (zetaL ^ 2) ^ (972 / 3) + 1 = 0 := by decide +kernel
theorem lf_om : om ^ (648 / 2) = -1 ∧ om ^ (648 / 3) * om ^ (648 / 3) + om ^ (648 / 3) + 1 = 0 := by decide +kernel
theorem lf_odd_val {ζ : FP} {N : Nat} (h1 : ζ ^ (2 * N) = 1) (inj : ∀ a b, a < N → b < N → ζ ^ (2 * a) = ζ ^ (2 * b) → a = b)
    (nz : (nat N : FP) ≠ 0) (y : Nat → FP) (l : Nat) :
    lsum (List.range N) (fun k => (ζ ^ 2) ^ (k * l) * (ζ ^ k * (nat N)⁻¹ * lsum (List.range N) fun j => (ζ ^ 2) ^ (j * opp N k) * y j)) =
    interp (fun j => ζ ^ (2 * j)) (List.range N) y (ζ ^ (2 * l + 1)) := by
  have iv := Lean.Grind.Field.mul_inv_cancel nz
  have k := interp_poly (Distinct.of_inj List.nodup_range fun a ha b hb => inj a b (List.mem_range.1 ha) (List.mem_range.1 hb))
    (IsPoly.of_coeffs N fun k => (nat N)⁻¹ * lsum (List.range N) fun j => (ζ ^ 2) ^ (j * opp N k) * y j)
    (by simp) (ζ ^ (2 * l + 1))
  rw [interp_congr (w := y) fun i hi => by
    have e := inv_dft (w := ζ ^ 2) (by rw [← pw_mul, h1]) (fun a b ha hb e => inj a b ha hb (by rwa [pw_mul, pw_mul]))
      (List.mem_range.1 hi) y
    rw [← nat_cast] at e
    rw [pw_mul, lsum_congr fun k _ => Semiring.mul_assoc .., lsum_mul_left, e]; grind] at k
  rw [k]
  refine lsum_congr fun k _ => ?_
  rw [← pw_mul, ← pw_mul, show (2 * l + 1) * k = 2 * (k * l) + k by grind, Semiring.pow_add]; grind
theorem oddl_spec (ha : IsV a (c * 972) f) (hy : y.size = c * 972) (h : IsOdd t u) (hc : c < 2 ^ 20) :
    j_oddl.Does O [c] [y, a, t, u] fun _ out => (IsL (out 0) (c * 972) fun z =>
      interp (fun j => zetaL ^ (2 * j)) (List.range 972) (fun j => f (c * j + z % c)) (zetaL ^ (2 * (z / c) + 1))) ∧ (out 1).size = c * 972 := by
  have su : u.size = 972 := h.2.size
  have st : t.size = 1944 := IsV.size h.1
  vc_start
  vc_call dft_spec O ha hy h.1 (.inl rfl) lf_zeta2.1 lf_zeta2.2 hc
  obtain ⟨d1, d2⟩ := h_j_dft
  vc_call turn_spec O d2 d1 h.2 hc (by omega)
  vc_call dft_spec O h_j_turn d1.1 h.1 (.inl rfl) lf_zeta2.1 lf_zeta2.2 hc
  vc
  obtain ⟨⟨e1, e2, e3⟩, e4⟩ := h_j_dft
  refine ⟨⟨e1, e2, fun z hz => (e3 z hz).trans ?_⟩, e4⟩
  have hz' := (row_of hz).2.1
  dsimp only
  rw [← lf_odd_val (N := 972) zetaL_pow (fun a b ha hb e => by have := zetaL_pow_inj _ _ (by omega) (by omega) e; omega) (by decide +kernel)]
  exact lsum_congr fun k _ => by simp only [(lf_row_div hz').1, (lf_row_div hz').2]
theorem odd_spec (ha : IsV a (c * 972) f) (hy : y.size = c * 972) (h : IsOdd t u) (hc : c < 2 ^ 20) :
    j_odd.Does O [c] [y, a, t, u] fun _ out => (IsV (out 0) (c * 972) fun z =>
      interp (fun j => zetaL ^ (2 * j)) (List.range 972) (fun j => f (c * j + z % c)) (zetaL ^ (2 * (z / c) + 1))) ∧ (out 1).size = c * 972 := by
  have su : u.size = 972 := h.2.size
  have st : t.size = 1944 := IsV.size h.1
  vc_start
  vc_call oddl_spec O ha hy h hc
  vc_call norm_spec O h_j_oddl.1
  vc
  exact ⟨h_j_norm, h_j_oddl.2⟩
def IsSlot (t : Vec) : Prop := IsRoots t 648 om
theorem slottab_spec (ht : t.size = 1296) : j_slottab.Does O [] [t] fun _ out => IsSlot (out 0) := by
  have r := roots_spec O (ω := om) (n := 648) ht (by omega)
  rw [show om.val = 14924693152 by decide +kernel] at r
  vc_start
  vc_call r
  vc
  exact h_j_roots
theorem slots_spec (ha : a.size = c * 648 ∧ ∀ z, z < c * 256 → rd a z = (f z).val) (hy : y.size = c * 648) (ht : IsSlot t) (hc : c < 2 ^ 20) :
    j_slots.Does O [c] [y, a, t] fun _ out => (IsV (out 0) (c * 648) fun z => slotL (z / c) fun j => f (c * j + z % c)) ∧ (out 1).size = c * 648 := by
  obtain ⟨sa, ha⟩ := ha
  have st : t.size = 1296 := IsV.size ht
  have v : IsV (splice a (256 * c) (Lang.zeros (392 * c))) (c * 648) fun z => if z < c * 256 then f z else 0 := by
    refine ⟨by rw [size_splice, sa], fun z hz => ?_⟩
    rw [rd_splice, size_zeros]
    dsimp only
    by_cases e : z < c * 256
    · rw [if_neg (by omega), if_pos e]; exact ha z e
    · rw [if_pos (by omega), if_neg e, rd_zeros]; rfl
  have z : (slice a (256 * c) (392 * c)).size = 392 * c := size_slice (by omega)
  vc_start
  vc_step 1
  first
    | vc_call dft_spec O v hy ht (.inr rfl) lf_om.1 lf_om.2 hc
    | (rw [← z] at v; vc_call dft_spec O v hy ht (.inr rfl) lf_om.1 lf_om.2 hc)
  vc_call norm_spec O h_j_dft.1
  vc
  refine ⟨h_j_norm.congr fun z hz => ?_, h_j_dft.2⟩
  have hz' := (row_of hz).2.1
  rw [slotL, ← lsum_sumTo, show 648 = 256 + 392 from rfl, lsum_range_add, lsum_congr (l := List.range 392) (g := fun _ => 0) fun k _ => by
    rw [if_neg (by rw [Nat.mul_add]; omega)]; grind, lsum_zero]
  refine (Semiring.add_zero _).trans (lsum_congr fun j hj => ?_)
  have := @lf_row_le c j 256 (List.mem_range.1 hj)
  rw [if_pos (by omega), Nat.mul_comm j]
theorem slot1_spec (ha : IsV a 256 f) (hy : y.size = 648) (ht : IsSlot t) :
    j_slot1.Does O [] [y, a, t] fun _ out => IsV (out 0) 648 fun k => slotL k f := by
  have sa := ha.size
  have st : t.size = 1296 := IsV.size ht
  have v : (splice (Lang.zeros 648) 0 a).size = 1 * 648 ∧ ∀ z, z < 1 * 256 → rd (splice (Lang.zeros 648) 0 a) z = (f z).val :=
    ⟨by rw [size_splice, size_zeros], fun z hz => by
      rw [rd_splice, if_pos (by first | omega | (simp only [size_zeros]; omega)), Nat.sub_zero]; exact ha.get (by omega)⟩
  vc_start
  vc_step 2
  vc_call slots_spec O (c := 1) v hy ht (by omega)
  vc
  exact IsV.congr h_j_slots.1 fun k _ => by simp only [Nat.div_one, Nat.mod_one, Nat.one_mul, Nat.add_zero]
theorem unslots_spec {r : Vec} (hr : r.size = 256) (ha : IsV a 648 f) (ht : IsSlot t) :
    j_unslots.Does O [] [r, a, t] fun _ out => IsV (out 0) 256 (unslot f).coeff ∧ (out 1).size = 648 := by
  have sa := ha.size
  have st : t.size = 1296 := IsV.size ht
  have hp := Md.P
  have c0 : (nat 15281764781 : FP) = sc Fields.P * (648 : FP)⁻¹ := by rw [sc_P]; decide +kernel
  have o1 : om ^ 648 = 1 := by decide +kernel
  vc_start
  vc_step 1
  vc_call dft_spec O (c := 1) (n := 648) ha size_zeros ht (.inr rfl) lf_om.1 lf_om.2 (by omega)
  vc_call norm_spec O h_j_dft.1
  have N := h_j_norm
  have sy : y.size = 648 := N.size
  have bY : Bnd y 16291530649 := N.bnd
  vc_for Fill r r₀ (fun m => ((unslot f).coeff m).val) m
  · exact Fill.start
  · have i1 : (if m = 0 then 0 else 648 - m) < 648 := by split <;> omega
    have b1 := bY (if m = 0 then 0 else 648 - m)
    have b2 := bY (256 - m)
    have g1 := N.nat_rd (i := if m = 0 then 0 else 648 - m) (by omega)
    have g2 := N.nat_rd (i := 256 - m) (by omega)
    simp only [Nat.div_one, Nat.mod_one, Nat.one_mul, Nat.add_zero] at g1 g2
    have e1 : lsum (List.range 648) (fun j => om ^ (j * if m = 0 then 0 else 648 - m) * f j) = Sig.sumTo 648 fun k => om ^ (k * (648 - m)) * f k := by
      rw [← lsum_sumTo]
      refine lsum_congr fun j _ => ?_
      split
      · next e => rw [e, Nat.mul_zero, Nat.sub_zero, Nat.mul_comm, pw_mul, o1, one_pw, Semiring.pow_zero]
      · rfl
    rw [e1] at g1
    rw [lsum_sumTo] at g2
    vc
    refine inv.wr (by omega) (lf_mont_val h_j_montp.1 ?_)
    rw [unslot, Sig.NP.coeff_ofCoeffs _ hi_m, laurent, laurent, show 648 - (m + 392) = 256 - m by omega, ← g1, ← g2, h_j_montp.2, h_j_sub.2, c0]
    grind
    all_goals infer_instance
  · vc
    exact ⟨inv.is (by omega), h_j_dft.2⟩
end
end Threshold.JPf
