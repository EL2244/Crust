import Nunatak.Band.Proof.Dealer.Coords
/-! # The windows of the high bits of one coefficient of the commitment

Fix the known points `X'_A` and `X'_B` of one coefficient of the commitment and the hidden dither. As the coefficient `w`
of the whole commitment runs over `Fq`, the hidden point is `X'_C = 16 (w - W_A - W_B) + u'_C + 8G`, and by coverage
the high bits `w₁` and the representative `N` of the remainder in its window `[a₀, a₀ + q)` fix it. For one value of
the high bits, `N` runs over one class modulo 16 of the window and `w` moves by one for each step of 16. So the values of
`w` with given high bits form a window of 523,776 or 523,777 consecutive values, and along it the sum of the three points
modulo `q` moves by 16 a step. -/
noncomputable section
namespace Nunatak.Band.Dealer
open Classical Finset Function Common Common.Regularity
open scoped BigOperators

section
variable (A : Mat) (n : Named) (u : Dither) (k : Fin (6 * 256))

/-- The three points of the commitment at one coefficient, with the hidden one left at zero. -/
def pts : Fin 3 → ZMod (16 * q) := ![xA' A n k, xB' A n k, 0]
/-- The start of the coverage window of the commitment at one coefficient. -/
def a0W : ℤ := start3 16 2 (pts A n k)
/-- The representative of the remainder at a value `w` of the coefficient of the commitment. -/
def repW (w : Fq) : ℤ := repFrom 16 (a0W A n k) (rem3 16 16 (update (pts A n k) 2 (xC' A n u k w)))
/-- The class modulo 16 of the representatives for the high bits `a`. -/
def kapW (a : ZMod 16) : ℤ := (xA' A n k).val + (xB' A n k).val + ((u k : ℕ) : ℤ) + 8 * (G : ℤ) - (q : ℤ) * a.val

theorem update_pts (x : ZMod (16 * q)) : update (pts A n k) 2 x = ![xA' A n k, xB' A n k, x] := by
  funext K
  fin_cases K <;> rfl

theorem a0W_bounds : -128 ≤ a0W A n k ∧ a0W A n k ≤ 128 := by
  have h := (cover3 16 16 (Or.inr rfl) 2 (pts A n k)).1
  have c : cell 16 = 128 := by unfold cell; norm_num [q]
  rw [c] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

theorem repW_bounds (w : Fq) : a0W A n k ≤ repW A n u k w ∧ repW A n u k w < a0W A n k + q :=
  (cover3 16 16 (Or.inr rfl) 2 (pts A n k)).2.1 (xC' A n u k w)

theorem rnd3_pts (w : Fq) : rnd3 16 16 (update (pts A n k) 2 (xC' A n u k w)) = cellW A n u k w := by
  rw [update_pts]
  rfl

end

/-- A representative is congruent to its value. -/
theorem repFrom_cast (a : ℤ) (v : ZMod (16 * q)) : ((repFrom 16 a v : ℤ) : ZMod (16 * q)) = v := by
  unfold repFrom
  rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val]
  ring

theorem xC'_eq (A : Mat) (n : Named) (u : Dither) (k : Fin (6 * 256)) (w : Fq) : xC' A n u k w =
    ((16 * (w - wA A n k - wB A n k).val + (u k : ℕ) + 8 * G : ℕ) : ZMod (16 * q)) := by
  unfold xC' x'Of
  rw [if_pos rfl]
  push_cast
  ring

section
variable (A : Mat) (n : Named) (u : Dither) (k : Fin (6 * 256))

theorem rem3_pts (w : Fq) : rem3 16 16 (update (pts A n k) 2 (xC' A n u k w)) =
    xA' A n k + xB' A n k + xC' A n u k w - (q : ZMod (16 * q)) * ((cellW A n u k w).val : ZMod (16 * q)) := by
  rw [update_pts]
  rfl

/-- The representative is the sum of the three points less `q w₁`, over the integers up to a multiple of `16 q`. -/
theorem repW_sum (w : Fq) : ∃ m : ℤ, repW A n u k w = (xA' A n k).val + (xB' A n k).val + (xC' A n u k w).val -
    (q : ℤ) * (cellW A n u k w).val + 16 * q * m := by
  have h := repFrom_cast (a0W A n k) (rem3 16 16 (update (pts A n k) 2 (xC' A n u k w)))
  rw [rem3_pts] at h
  have h2 : ((repW A n u k w : ℤ) : ZMod (16 * q)) = ((((xA' A n k).val + (xB' A n k).val + (xC' A n u k w).val -
      (q : ℤ) * (cellW A n u k w).val : ℤ)) : ZMod (16 * q)) := by
    rw [repW, rem3_pts, h]
    push_cast
    rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  obtain ⟨m, hm⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 h2.symm
  refine ⟨m, ?_⟩
  push_cast at hm
  have hq : ((q : ℕ) : ℤ) = 8380417 := rfl
  rw [hq]
  linarith

/-- The representative is `κ + 16 (w - W_A - W_B)` up to a multiple of `16 q`. -/
theorem repW_kap (w : Fq) : ∃ m : ℤ, repW A n u k w = kapW A n u k (cellW A n u k w) +
    16 * ((w - wA A n k - wB A n k).val : ℤ) + 16 * q * m := by
  obtain ⟨m, hm⟩ := repW_sum A n u k w
  have hx := congrArg ZMod.val (xC'_eq A n u k w)
  rw [ZMod.val_natCast] at hx
  refine ⟨m - ((16 * (w - wA A n k - wB A n k).val + (u k : ℕ) + 8 * G) / (16 * q) : ℕ), ?_⟩
  rw [hm, hx, kapW]
  have hd := Nat.div_add_mod (16 * (w - wA A n k - wB A n k).val + (u k : ℕ) + 8 * G) (16 * q)
  have hq : ((q : ℕ) : ℤ) = 8380417 := rfl
  generalize (16 * (w - wA A n k - wB A n k).val + (u k : ℕ) + 8 * G) / (16 * q) = D at hd ⊢
  generalize (16 * (w - wA A n k - wB A n k).val + (u k : ℕ) + 8 * G) % (16 * q) = R at hd ⊢
  have hd' : ((16 * q : ℕ) : ℤ) * D + R = ((16 * (w - wA A n k - wB A n k).val + (u k : ℕ) + 8 * G : ℕ) : ℤ) := by
    exact_mod_cast hd
  push_cast at hd' ⊢
  linarith

/-- The first representative of the class of the high bits `a` in the window, the number of the class, and the first
value of `w`. -/
def nstW (a : ZMod 16) : ℤ := a0W A n k + (kapW A n u k a - a0W A n k) % 16
def cntW (a : ZMod 16) : ℕ := ((a0W A n k + q - 1 - nstW A n u k a) / 16 + 1).toNat
def wstW (a : ZMod 16) : ℤ := (nstW A n u k a - kapW A n u k a) / 16 + (wA A n k).val + (wB A n k).val

theorem cntW_cases (a : ZMod 16) : cntW A n u k a = if (kapW A n u k a - a0W A n k) % 16 = 0 then 523777 else 523776 := by
  unfold cntW nstW
  have hq : ((q : ℕ) : ℤ) = 8380417 := rfl
  rw [hq]
  have h0 := Int.emod_nonneg (kapW A n u k a - a0W A n k) (by norm_num : (16 : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos (kapW A n u k a - a0W A n k) (by norm_num : (0 : ℤ) < 16)
  generalize (kapW A n u k a - a0W A n k) % 16 = o at h0 h1 ⊢
  split_ifs with h <;> omega

end

/-- The arithmetic of the window: a representative in the window and in the class of `K` modulo 16 lies at a step
`j` from the first one, and `V` moves with it. -/
theorem window_arith (N K a0 V m : ℤ) (hm : N = K + 16 * V + 134086672 * m) (hb0 : a0 ≤ N) (hb1 : N < a0 + 8380417) :
    0 ≤ (N - (a0 + (K - a0) % 16)) / 16 ∧
      (N - (a0 + (K - a0) % 16)) / 16 < (a0 + 8380417 - 1 - (a0 + (K - a0) % 16)) / 16 + 1 ∧
      N = a0 + (K - a0) % 16 + 16 * ((N - (a0 + (K - a0) % 16)) / 16) ∧
      V = (a0 + (K - a0) % 16 - K) / 16 + (N - (a0 + (K - a0) % 16)) / 16 - 8380417 * m := by
  omega

section
variable (A : Mat) (n : Named) (u : Dither) (k : Fin (6 * 256))

theorem qF : ((8380417 : ℤ) : Fq) = 0 := by
  rw [show (8380417 : ℤ) = ((q : ℕ) : ℤ) from rfl, Int.cast_natCast, ZMod.natCast_self]

theorem fq_step {V nst K j m : ℤ} {wa wb w : Fq} (hW : ((V : ℤ) : Fq) = w - wa - wb)
    (hV : V = (nst - K) / 16 + j - 8380417 * m) :
    w = ((((nst - K) / 16 + (wa.val : ℤ) + (wb.val : ℤ) + j : ℤ)) : Fq) := by
  have h1 : ((V : ℤ) : Fq) = ((((nst - K) / 16 + j : ℤ)) : Fq) := by
    rw [hV, Int.cast_sub, Int.cast_mul, qF, zero_mul, sub_zero]
  have h2 : w = ((V : ℤ) : Fq) + wa + wb := by rw [hW]; ring
  rw [h2, h1]
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  ring

/-- A value with the high bits `a` lies in the window of `a`, at the place that its representative names. -/
theorem mem_window {a : ZMod 16} {w : Fq} (hw : cellW A n u k w = a) : ∃ j : ℕ, j < cntW A n u k a ∧
    w = ((wstW A n u k a + j : ℤ) : Fq) ∧ repW A n u k w = nstW A n u k a + 16 * j := by
  obtain ⟨m, hm⟩ := repW_kap A n u k w
  rw [hw] at hm
  have hb := repW_bounds A n u k w
  have hq : ((q : ℕ) : ℤ) = 8380417 := rfl
  rw [hq] at hb hm
  have hv' : (((w - wA A n k - wB A n k).val : ℕ) : ℤ) < 8380417 := by exact_mod_cast ZMod.val_lt _
  have key := window_arith (repW A n u k w) (kapW A n u k a) (a0W A n k) ((w - wA A n k - wB A n k).val : ℤ) m
    (by rw [hm]; ring) hb.1 hb.2
  obtain ⟨j0, j1, hN, hV⟩ := key
  refine ⟨((repW A n u k w - nstW A n u k a) / 16).toNat, ?_, ?_, ?_⟩
  · unfold cntW nstW
    rw [hq]
    clear hm hb hv' hN hV
    omega
  · have hW : ((((w - wA A n k - wB A n k).val : ℤ)) : Fq) = w - wA A n k - wB A n k := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
    have ht : (((repW A n u k w - nstW A n u k a) / 16).toNat : ℤ) = (repW A n u k w - nstW A n u k a) / 16 := by
      unfold nstW
      clear hm hb hv' hV j1 hN
      omega
    unfold wstW
    rw [ht]
    exact fq_step hW (by unfold nstW; exact hV)
  · unfold nstW
    clear hm hb hv' hV j1
    omega

theorem filter_sub_span (a : ZMod 16) : (univ.filter fun w => cellW A n u k w = a) ⊆ span (wstW A n u k a) (cntW A n u k a) := by
  intro w hw
  obtain ⟨j, hj, e, -⟩ := mem_window A n u k (mem_filter.1 hw).2
  rw [mem_span]
  exact ⟨wstW A n u k a + j, by omega, by omega, e⟩

theorem cntW_le (a : ZMod 16) : cntW A n u k a ≤ q := by
  rw [cntW_cases]; split_ifs <;> norm_num [q]

theorem cond_iff (C : ℤ) (v : ℕ) (hv : v < 16) : (C - 8380417 * v) % 16 = 0 ↔ v = (C % 16).toNat := by
  omega

theorem card_cond : #(univ.filter fun a : ZMod 16 => (kapW A n u k a - a0W A n k) % 16 = 0) = 1 := by
  set C : ℤ := (xA' A n k).val + (xB' A n k).val + ((u k : ℕ) : ℤ) + 8 * (G : ℤ) - a0W A n k with hC
  have hk (a : ZMod 16) : kapW A n u k a - a0W A n k = C - 8380417 * (a.val : ℤ) := by
    rw [hC]; unfold kapW; rw [show ((q : ℕ) : ℤ) = 8380417 from rfl]; ring
  rw [Finset.card_eq_one]
  refine ⟨((C % 16).toNat : ZMod 16), ?_⟩
  ext a
  simp only [mem_filter, mem_univ, true_and, mem_singleton]
  rw [hk, cond_iff C a.val (ZMod.val_lt a)]
  have h16 : (C % 16).toNat < 16 := by omega
  constructor
  · intro h
    apply ZMod.val_injective
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt h16, h]
  · rintro rfl
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt h16]

theorem sum_cntW : ∑ a : ZMod 16, cntW A n u k a = q := by
  simp only [cntW_cases]
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, card_cond, Finset.filter_not, Finset.card_sdiff_of_subset
    (filter_subset _ _), card_cond, card_univ, ZMod.card]
  norm_num [q]

theorem sum_filters : ∑ a : ZMod 16, #(univ.filter fun w => cellW A n u k w = a) = q := by
  rw [← Finset.card_eq_sum_card_fiberwise (f := cellW A n u k) (s := univ) (t := univ) fun _ _ => mem_univ _,
    card_univ, ZMod.card]

theorem filter_eq_span (a : ZMod 16) : (univ.filter fun w => cellW A n u k w = a) = span (wstW A n u k a) (cntW A n u k a) := by
  have le (b : ZMod 16) : #(univ.filter fun w => cellW A n u k w = b) ≤ cntW A n u k b :=
    (card_le_card (filter_sub_span A n u k b)).trans_eq (card_span _ (cntW_le A n u k b))
  have eq := (Finset.sum_eq_sum_iff_of_le fun b _ => le b).1 ((sum_filters A n u k).trans (sum_cntW A n u k).symm)
    a (mem_univ a)
  exact eq_of_subset_of_card_le (filter_sub_span A n u k a) (by rw [card_span _ (cntW_le A n u k a), eq])

/-- The sum of the three points at a value is its representative modulo `q`. -/
theorem sum_pts_eq (w : Fq) : ((xA' A n k).val : Fq) + ((xB' A n k).val : Fq) + ((xC' A n u k w).val : Fq) =
    ((repW A n u k w : ℤ) : Fq) := by
  obtain ⟨m, hm⟩ := repW_sum A n u k w
  rw [hm]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul, mul_zero,
    sub_zero, add_zero, Int.cast_ofNat]

/-- **The windows of the high bits.** The values of a coefficient of the commitment with given high bits are
`cnt` consecutive values from `wst`, and along them the sum of the three points moves by 16 a step from `t0`. -/
theorem cell_window (a : ZMod 16) : ∃ (wst t0 : ℤ) (cnt : ℕ), 523776 ≤ cnt ∧ cnt ≤ q ∧
    (∀ inst : DecidablePred fun w : Fq => cellW A n u k w = a,
      @Finset.filter Fq (fun w => cellW A n u k w = a) inst univ = span wst cnt) ∧
    -128 ≤ t0 ∧ t0 + 16 * ((cnt : ℤ) - 1) < q + 128 ∧
    ∀ j : ℕ, j < cnt → ((xA' A n k).val : Fq) + ((xB' A n k).val : Fq) + ((xC' A n u k ((wst + j : ℤ) : Fq)).val : Fq) =
      ((t0 + 16 * j : ℤ) : Fq) := by
  have hq : ((q : ℕ) : ℤ) = 8380417 := rfl
  have ha0 := a0W_bounds A n k
  have h0 := Int.emod_nonneg (kapW A n u k a - a0W A n k) (by norm_num : (16 : ℤ) ≠ 0)
  have h1 := Int.emod_lt_of_pos (kapW A n u k a - a0W A n k) (by norm_num : (0 : ℤ) < 16)
  refine ⟨wstW A n u k a, nstW A n u k a, cntW A n u k a, ?_, cntW_le A n u k a, fun inst => ?_, ?_, ?_, fun j hj => ?_⟩
  · rw [cntW_cases]; split_ifs <;> norm_num
  · ext w
    rw [← filter_eq_span A n u k a]
    simp only [Finset.mem_filter, mem_univ, true_and]
  · unfold nstW; omega
  · unfold cntW nstW; rw [hq]; omega
  · have hw : ((wstW A n u k a + j : ℤ) : Fq) ∈ univ.filter fun w => cellW A n u k w = a := by
      rw [filter_eq_span A n u k a, mem_span]
      exact ⟨wstW A n u k a + j, le_refl _ |>.trans (by omega), by omega, rfl⟩
    obtain ⟨j', hj', e, hr⟩ := mem_window A n u k (mem_filter.1 hw).2
    have hjj : j = j' := span_injOn (wstW A n u k a) (cntW_le A n u k a) (mem_range.2 hj) (mem_range.2 hj') e
    rw [sum_pts_eq, hr, hjj]

end
end Nunatak.Band.Dealer
