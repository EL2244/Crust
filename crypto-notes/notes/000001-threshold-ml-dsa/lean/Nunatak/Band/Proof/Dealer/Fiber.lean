import Nunatak.Band.Proof.Dealer.Coords
import Nunatak.Band.Proof.OneLaw.Count
import Nunatak.Proof.OneLaw.Cover
/-! # The hidden nonce piece as a dither and a nonce in its window

At a coefficient of the nonce, coverage at precision 17 maps the hidden nonce piece of the fiber one to one onto the
representatives `N` of a window `[a₀, a₀ + q)`, with `|a₀| ≤ 64`. The dither `d` of the hidden piece fixes the class of `N`
modulo 8, and within that class `y = (N - U + g)/8 - G` runs over about `q/8` consecutive values. So the fiber is the
disjoint union, over the dithers, of products of windows of the nonce, and a mean over the fiber is a mixture of means
over these products. -/
noncomputable section
set_option maxRecDepth 100000
namespace Nunatak.Band.Dealer
open Classical Finset Function Common Common.Regularity
open Nunatak (at3 at3_update start3 rem3 rnd3 cover3 rep_dvd8 cell)
open scoped BigOperators

variable (n : Named)

/-- The start of the window of the representatives at a coefficient of the nonce. -/
def a0Y (i : Fin (5 * 256)) : ℤ := start3 17 2 (at3 n.X i)
/-- `U - g` for the dither `r` of the hidden nonce piece. -/
def ugY (r : ZMod 8) (i : Fin (5 * 256)) : ℤ :=
  (dither (n.X 0) i).val + (dither (n.X 1) i).val + r.val - (n.g i).val
/-- The least representative of the class of `U - g` in the window. -/
def nstY (r : ZMod 8) (i : Fin (5 * 256)) : ℤ := a0Y n i + (ugY n r i - a0Y n i) % 8
/-- The number of representatives of that class in the window. -/
def cntY (r : ZMod 8) (i : Fin (5 * 256)) : ℕ := ((a0Y n i + q - 1 - nstY n r i) / 8 + 1).toNat
/-- The first nonce of the window. -/
def ystY (r : ZMod 8) (i : Fin (5 * 256)) : ℤ := (nstY n r i - ugY n r i) / 8 - G
/-- The window of the nonce at a coefficient, given the dither `r` of the hidden nonce piece. -/
def winY (i : Fin (5 * 256)) (r : ZMod 8) : Finset Fq := span (ystY n r i) (cntY n r i)

theorem a0Y_bounds (i : Fin (5 * 256)) : -64 ≤ a0Y n i ∧ a0Y n i ≤ 64 := by
  have h := (cover3 8 17 (Or.inl rfl) 2 (at3 n.X i)).1
  have c : cell 17 = 64 := by unfold cell; norm_num
  rw [c] at h
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

theorem cntY_bounds (r : ZMod 8) (i : Fin (5 * 256)) : 1047552 ≤ cntY n r i ∧ cntY n r i ≤ 1047553 := by
  unfold cntY nstY
  simp only [q]
  omega

theorem cntY_le (r : ZMod 8) (i : Fin (5 * 256)) : cntY n r i ≤ q := by
  have := (cntY_bounds n r i).2
  simp only [q]
  omega

theorem nonce_window_arith {a0 N ug T g m : ℤ} (_ha0 : -64 ≤ a0 ∧ a0 ≤ 64) (hN : a0 ≤ N ∧ N < a0 + 8380417)
    (hrel : N - ug = 8 * (T - 2 * 523776 * g - 8380417 * m)) :
    (a0 + (ug - a0) % 8 - ug) / 8 - 523776 ≤ (N - ug) / 8 - 523776 ∧
      (N - ug) / 8 - 523776 < (a0 + (ug - a0) % 8 - ug) / 8 - 523776 +
        (((a0 + 8380417 - 1 - (a0 + (ug - a0) % 8)) / 8 + 1).toNat : ℤ) ∧
      (N - ug) / 8 - 523776 = T - 2 * 523776 * g - 523776 - 8380417 * m := by
  omega

/-- **The nonce lies in its window.** -/
theorem nonce_mem {x : NoncePiece} (hx : gOf (update n.X 2 x) = n.g) (i : Fin (5 * 256)) :
    nonceOf (update n.X 2 x) i ∈ winY n i (dither x i) := by
  have hb := a0Y_bounds n i
  have hw := (cover3 8 17 (Or.inl rfl) 2 (at3 n.X i)).2.1 (x i)
  have hP : update (at3 n.X i) 2 (x i) = fun K => update n.X 2 x K i := by
    rw [← at3_update]; rfl
  have h0 : update n.X 2 x 0 = n.X 0 := update_of_ne (by decide) _ _
  have h1 : update n.X 2 x 1 = n.X 1 := update_of_ne (by decide) _ _
  have h2 : update n.X 2 x 2 = x := update_self _ _ _
  have hrem : rem3 8 17 (update (at3 n.X i) 2 (x i)) = rem 8 17 (n.X 0 i) (n.X 1 i) (x i) := by
    rw [hP]; simp only [rem3, h0, h1, h2]
  rw [hrem] at hw
  have hdvd := rep_dvd8 (b := 17) (a0Y n i) (n.X 0 i) (n.X 1 i) (x i)
  have hg : rnd 8 17 (n.X 0 i) (n.X 1 i) (x i) = n.g i := by
    have := congrFun hx i
    simp only [gOf, h0, h1, h2] at this
    exact this
  rw [hg] at hdvd
  change a0Y n i ≤ Nunatak.repFrom 8 (a0Y n i) (rem 8 17 (n.X 0 i) (n.X 1 i) (x i)) ∧
    Nunatak.repFrom 8 (a0Y n i) (rem 8 17 (n.X 0 i) (n.X 1 i) (x i)) < a0Y n i + q at hw
  generalize Nunatak.repFrom 8 (a0Y n i) (rem 8 17 (n.X 0 i) (n.X 1 i) (x i)) = N at hw hdvd
  obtain ⟨m, hm⟩ := hdvd
  have v0 := Nat.div_add_mod (n.X 0 i).val 8
  have v1 := Nat.div_add_mod (n.X 1 i).val 8
  have v2 := Nat.div_add_mod (x i).val 8
  have d0 : (dither (n.X 0) i).val = (n.X 0 i).val % 8 := by simp only [dither]; rw [ZMod.val_natCast]
  have d1 : (dither (n.X 1) i).val = (n.X 1 i).val % 8 := by simp only [dither]; rw [ZMod.val_natCast]
  have d2 : (dither x i).val = (x i).val % 8 := by simp only [dither]; rw [ZMod.val_natCast]
  set T : ℤ := (((n.X 0 i).val / 8 : ℕ) : ℤ) + (((n.X 1 i).val / 8 : ℕ) : ℤ) + (((x i).val / 8 : ℕ) : ℤ) with hT
  have hrel : N - ugY n (dither x i) i = 8 * (T - 2 * 523776 * ((n.g i).val : ℤ) - 8380417 * m) := by
    unfold ugY
    rw [d0, d1, d2, hT]
    have e0 : ((n.X 0 i).val : ℤ) = 8 * (((n.X 0 i).val / 8 : ℕ) : ℤ) + (((n.X 0 i).val % 8 : ℕ) : ℤ) := by
      exact_mod_cast v0.symm
    have e1 : ((n.X 1 i).val : ℤ) = 8 * (((n.X 1 i).val / 8 : ℕ) : ℤ) + (((n.X 1 i).val % 8 : ℕ) : ℤ) := by
      exact_mod_cast v1.symm
    have e2 : ((x i).val : ℤ) = 8 * (((x i).val / 8 : ℕ) : ℤ) + (((x i).val % 8 : ℕ) : ℤ) := by
      exact_mod_cast v2.symm
    push_cast at hm
    linear_combination -hm + e0 + e1 + e2
  have hN : a0Y n i ≤ N ∧ N < a0Y n i + 8380417 := hw
  obtain ⟨l, u, e⟩ := nonce_window_arith hb hN hrel
  rw [winY, mem_span]
  refine ⟨(N - ugY n (dither x i) i) / 8 - G, ?_, ?_, ?_⟩
  · exact l
  · exact u
  · simp only [nonceOf, modq, Fin.sum_univ_three, h0, h1, h2, congrFun hx i, top]
    have eG : ((G : ℕ) : ℤ) = 523776 := rfl
    rw [eG, e]
    push_cast
    have hq0 : ((8380417 : ℤ) : Fq) = 0 := by exact_mod_cast ZMod.natCast_self q
    rw [hT]
    push_cast
    rw [show ((8380417 : ℤ) : Fq) = (8380417 : Fq) by norm_num] at hq0
    linear_combination (m : Fq) * hq0

theorem cntY_eq (r : ZMod 8) (i : Fin (5 * 256)) :
    (cntY n r i : ℤ) = if (ugY n r i - a0Y n i) % 8 = 0 then 1047553 else 1047552 := by
  have hq : ((q : ℕ) : ℤ) = 8380417 := rfl
  rcases Classical.em ((ugY n r i - a0Y n i) % 8 = 0) with h | h
  · rw [if_pos h]; unfold cntY nstY; omega
  · rw [if_neg h]; unfold cntY nstY; omega

theorem ugY_eq (r : ZMod 8) (i : Fin (5 * 256)) : ugY n r i = ugY n 0 i + r.val := by
  unfold ugY
  simp only [ZMod.val_zero, Nat.cast_zero, add_zero]
  ring

/-- The counts of the eight classes add up to `q`. -/
theorem sum_cntY (i : Fin (5 * 256)) : ∑ r : ZMod 8, (cntY n r i : ℤ) = q := by
  have hc : ∀ r : ZMod 8, (cntY n r i : ℤ) = (fun k : ℕ => if k = 0 then (1047553 : ℤ) else 1047552)
      ((((ugY n 0 i - a0Y n i : ℤ) : ZMod 8) + r).val) := by
    intro r
    rw [cntY_eq, ugY_eq n r i]
    have key (c : ℤ) : ((((c : ℤ) : ZMod 8) + r).val : ℤ) = (c + r.val) % 8 := by
      rw [ZMod.val_add, Int.natCast_mod, Nat.cast_add, ZMod.val_intCast]
      omega
    have hv := key (ugY n 0 i - a0Y n i)
    dsimp only
    have e : ((ugY n 0 i + (r.val : ℤ) - a0Y n i) % 8 = 0) ↔
        ((((ugY n 0 i - a0Y n i : ℤ) : ZMod 8) + r).val = 0) := by
      constructor <;> intro h <;> omega
    simp only [e]
  rw [Finset.sum_congr rfl fun r _ => hc r]
  rw [Fintype.sum_equiv (Equiv.addLeft (((ugY n 0 i - a0Y n i : ℤ) : ZMod 8)))
    (fun r : ZMod 8 => (fun k : ℕ => if k = 0 then (1047553 : ℤ) else 1047552) ((((ugY n 0 i - a0Y n i : ℤ) : ZMod 8) + r).val))
    (fun r : ZMod 8 => (fun k : ℕ => if k = 0 then (1047553 : ℤ) else 1047552) r.val) (fun r => rfl)]
  show ∑ r : Fin 8, (if (r : ℕ) = 0 then (1047553 : ℤ) else 1047552) = q
  simp only [Fin.sum_univ_eight]
  norm_num [q]

/-- `ψ` along the window of the nonce: `8 (y + G) + U - g` is the representative. -/
theorem psi_window (r : ZMod 8) (i : Fin (5 * 256)) (j : ℕ) :
    8 * (((ystY n r i + j : ℤ) : Fq) + G) + (ugY n r i : Fq) = ((nstY n r i + 8 * j : ℤ) : Fq) := by
  have h : 8 * (ystY n r i + G) + ugY n r i = nstY n r i := by
    unfold ystY nstY
    omega
  have h' : 8 * (((ystY n r i : ℤ) : Fq) + ((G : ℤ) : Fq)) + (ugY n r i : Fq) = ((nstY n r i : ℤ) : Fq) := by
    rw [← h]; push_cast; ring
  push_cast at h' ⊢
  linear_combination h'

theorem nstY_bounds (r : ZMod 8) (i : Fin (5 * 256)) :
    a0Y n i ≤ nstY n r i ∧ nstY n r i ≤ a0Y n i + 7 ∧
      nstY n r i + 8 * ((cntY n r i : ℤ) - 1) ≤ a0Y n i + q - 1 := by
  unfold cntY nstY
  simp only [q]
  omega

/-- The products of the windows, one for each dither of the hidden nonce piece. -/
def winsY (d : Vec 5 (ZMod 8)) : Finset (Vec 5 Fq) := Fintype.piFinset fun i => winY n i (d i)

theorem card_winsY (d : Vec 5 (ZMod 8)) : #(winsY n d) = ∏ i, cntY n (d i) i := by
  rw [winsY, Fintype.card_piFinset]
  exact prod_congr rfl fun i _ => card_span _ (cntY_le n _ _)

theorem sum_card_winsY : ∑ d : Vec 5 (ZMod 8), #(winsY n d) = q ^ 1280 := by
  simp only [card_winsY]
  rw [← Fintype.prod_sum (fun i (r : ZMod 8) => cntY n r i)]
  have h (i : Fin (5 * 256)) : ∑ r : ZMod 8, cntY n r i = q := by
    have := sum_cntY n i
    exact_mod_cast this
  simp only [h, prod_const, card_univ, Fintype.card_fin]

theorem nonceOf_eq_nonceAt {x : NoncePiece} (hx : gOf (update n.X 2 x) = n.g) :
    nonceOf (update n.X 2 x) = nonceAt n.g (update n.X 2 x) := by
  simp only [nonceOf, nonceAt, hx]

theorem nonce_injOn (d : Vec 5 (ZMod 8)) :
    Set.InjOn (fun x => nonceOf (update n.X 2 x)) ((fib17 2 n.X n.g).filter (dither · = d)) := by
  intro a ha b hb h
  have ha' := mem_filter.1 ha
  have hb' := mem_filter.1 hb
  have h2 : nonceOf (update n.X 2 a) = nonceOf (update n.X 2 b) := h
  rw [nonceOf_eq_nonceAt n (mem_fib17.1 ha'.1), nonceOf_eq_nonceAt n (mem_fib17.1 hb'.1)] at h2
  apply nonceAt_injective n.g n.X 2
  show (nonceAt n.g (update n.X 2 a), dither a) = (nonceAt n.g (update n.X 2 b), dither b)
  rw [h2, ha'.2, hb'.2]

theorem nonce_mapsTo (d : Vec 5 (ZMod 8)) {x : NoncePiece} (hx : x ∈ (fib17 2 n.X n.g).filter (dither · = d)) :
    nonceOf (update n.X 2 x) ∈ winsY n d := by
  have hx' := mem_filter.1 hx
  refine Fintype.mem_piFinset.2 fun i => ?_
  rw [← hx'.2]
  exact nonce_mem n (mem_fib17.1 hx'.1) i

theorem card_fiber_dither (d : Vec 5 (ZMod 8)) : #((fib17 2 n.X n.g).filter (dither · = d)) = #(winsY n d) := by
  have hle : ∀ d : Vec 5 (ZMod 8), #((fib17 2 n.X n.g).filter (dither · = d)) ≤ #(winsY n d) := fun d =>
    card_le_card_of_injOn _ (fun x hx => nonce_mapsTo n d hx) (nonce_injOn n d)
  have htot : ∑ d : Vec 5 (ZMod 8), #((fib17 2 n.X n.g).filter (dither · = d)) = ∑ d : Vec 5 (ZMod 8), #(winsY n d) := by
    rw [sum_card_winsY, ← card_fib17 2 n.X n.g]
    exact (card_eq_sum_card_fiberwise fun x _ => by simp).symm
  exact ((sum_eq_sum_iff_of_le fun d _ => hle d).1 htot) d (by simp)

theorem sum_fib (F : Vec 5 (ZMod 8) → Vec 5 Fq → ℝ) :
    ∑ x ∈ fib17 2 n.X n.g, F (dither x) (nonceOf (update n.X 2 x)) = ∑ d : Vec 5 (ZMod 8), ∑ y ∈ winsY n d, F d y := by
  rw [← sum_fiberwise (fib17 2 n.X n.g) dither]
  refine sum_congr rfl fun d _ => ?_
  have surj : Set.SurjOn (fun x => nonceOf (update n.X 2 x)) ((fib17 2 n.X n.g).filter (dither · = d)) (winsY n d) := by
    intro y hy
    obtain ⟨x, hx, e⟩ := surj_on_of_inj_on_of_card_le (fun x _ => nonceOf (update n.X 2 x))
      (fun x hx => nonce_mapsTo n d hx) (fun a b ha hb h => nonce_injOn n d ha hb h)
      (le_of_eq (card_fiber_dither n d).symm) y hy
    exact ⟨x, hx, e.symm⟩
  refine sum_nbij (fun x => nonceOf (update n.X 2 x)) (fun x hx => nonce_mapsTo n d hx) (nonce_injOn n d) surj
    fun x hx => ?_
  rw [(mem_filter.1 hx).2]

/-- **A mean over the fiber is a mixture, over the dithers of the hidden piece, of means over products of windows.** -/
theorem mean_fib (hJ : n.J = 2) (F : Vec 5 (ZMod 8) → Vec 5 Fq → ℝ) :
    𝔼 x : {x // x ∈ fib17 n.J n.X n.g}, F (dither x.1) (nonceOf (update n.X n.J x.1)) =
      ∑ d : Vec 5 (ZMod 8), ((#(winsY n d) : ℝ) / (q : ℝ) ^ 1280) * 𝔼 y ∈ winsY n d, F d y := by
  rw [hJ, Fintype.expect_eq_sum_div_card, Fintype.card_coe, card_fib17,
    sum_coe_sort (fib17 2 n.X n.g) (fun x => F (dither x) (nonceOf (update n.X 2 x))), sum_fib, sum_div]
  refine sum_congr rfl fun d _ => ?_
  rw [expect_eq_sum_div_card]
  rcases Nat.eq_zero_or_pos #(winsY n d) with h0 | hpos
  · rw [h0, Nat.cast_zero, zero_div, zero_mul, card_eq_zero.1 h0, sum_empty, zero_div]
  · have hc : (#(winsY n d) : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
    push_cast
    field_simp

end Nunatak.Band.Dealer
