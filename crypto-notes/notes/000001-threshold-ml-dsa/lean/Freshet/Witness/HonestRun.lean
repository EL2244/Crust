import Freshet.Statement.Views
import Mathlib.LinearAlgebra.Lagrange
/-! # An honest run of the views: the shares of a response assemble to it

The specification assembles a response from the shares of any `e + 1 = f + ν` parties by interpolation at the slots. This
file shows that the game's packed shares (`Views.shareOf`) do that: the polynomial through the slots and the corrupt
parties' shares is the sharing polynomial, and any `f + ν` parties' shares give it back. -/
noncomputable section
namespace Freshet.Witness.HonestRun
open Common Freshet.Views Polynomial Finset

variable {St : Setting}

/-- The points of the sharing polynomial, as a family: the slots, then the corrupt parties. -/
def bpt : Fin St.ν ⊕ St.C → Fq := Sum.elim slotq (fun c => ptq c.1)
/-- The values of coordinate `idx` of a lot `v` there: the lot's values at the slots and the corrupt parties' shares. -/
def bval (v : Vec 5 Fq) (coins : St.C → Share St) (idx : Fin (St.Gp * 256)) : Fin St.ν ⊕ St.C → Fq :=
  Sum.elim (fun u => slotVal v idx.divNat u idx.modNat) (fun c => coins c idx)
/-- The sharing polynomial of coordinate `idx`. -/
def sharePoly (v : Vec 5 Fq) (coins : St.C → Share St) (idx : Fin (St.Gp * 256)) : Fq[X] :=
  Lagrange.interpolate univ bpt (bval v coins idx)

theorem q_eq : Common.q = 8380417 := rfl

theorem natCast_inj_small {a b : ℕ} (ha : a < Common.q) (hb : b < Common.q) (h : ((a : ℕ) : Fq) = (b : Fq)) : a = b := by
  have := (ZMod.natCast_eq_natCast_iff' a b Common.q).mp h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this

theorem ptq_injective (h : St.N < Common.q) : Function.Injective (ptq (St := St)) := by
  intro i j hij
  unfold ptq at hij
  exact Fin.ext (by have := natCast_inj_small (by omega) (by omega) hij; omega)

theorem slotq_injective (h : St.ν < Common.q) : Function.Injective (slotq (St := St)) := by
  intro u w huw
  unfold slotq at huw
  have := natCast_inj_small (by omega) (by omega) (neg_inj.mp huw)
  exact Fin.ext (by omega)

theorem slotq_ne_ptq (h : St.N + St.ν < Common.q) (u : Fin St.ν) (i : Fin St.N) : slotq u ≠ ptq i := by
  intro hu
  unfold slotq ptq at hu
  have h2 : (((u : ℕ) + 1 + ((i : ℕ) + 1) : ℕ) : Fq) = 0 := by
    push_cast at hu ⊢; linear_combination -1 * hu
  rw [ZMod.natCast_eq_zero_iff] at h2
  have hpos : 0 < (u : ℕ) + 1 + ((i : ℕ) + 1) := by omega
  have := Nat.le_of_dvd hpos h2
  omega

theorem bpt_injective (h : St.N + St.ν < Common.q) : Function.Injective (bpt (St := St)) := by
  rintro (u | c) (w | d) e <;> simp only [bpt, Sum.elim_inl, Sum.elim_inr] at e
  · rw [slotq_injective (by omega) e]
  · exact absurd e (slotq_ne_ptq h u d.1)
  · exact absurd e.symm (slotq_ne_ptq h w c.1)
  · rw [Subtype.ext (ptq_injective (by omega) e)]

theorem basePts_eq : basePts St = univ.image (bpt (St := St)) := by
  ext z
  simp only [basePts, bpt, mem_union, mem_image, mem_univ, true_and, Sum.exists, Sum.elim_inl, Sum.elim_inr,
    Subtype.exists, exists_prop]

theorem eval_basisDivisor (x y z : Fq) : (Lagrange.basisDivisor x y).eval z = (z - y) / (x - y) := by
  unfold Lagrange.basisDivisor
  simp only [eval_mul, eval_C, eval_sub, eval_X]
  rw [div_eq_inv_mul]

theorem lagq_eq (h : St.N + St.ν < Common.q) (k : Fin St.ν ⊕ St.C) (z : Fq) :
    lagq St (bpt k) z = (Lagrange.basis univ bpt k).eval z := by
  unfold lagq Lagrange.basis
  rw [basePts_eq, ← image_erase (bpt_injective h), prod_image (fun a _ b _ e => bpt_injective h e), eval_prod]
  exact prod_congr rfl fun j _ => (eval_basisDivisor _ _ _).symm

/-- A party's packed share is the sharing polynomial at its point. -/
theorem shareOf_eq_eval (h : St.N + St.ν < Common.q) (v : Vec 5 Fq) (coins : St.C → Share St) (i : Fin St.N)
    (idx : Fin (St.Gp * 256)) : shareOf v coins i idx = (sharePoly v coins idx).eval (ptq i) := by
  unfold shareOf sharePoly
  rw [Lagrange.interpolate_apply, eval_finset_sum, Fintype.sum_sum_type]
  congr 1
  · refine sum_congr rfl fun u _ => ?_
    rw [eval_mul, eval_C, ← lagq_eq h]; simp only [bval, bpt, Sum.elim_inl]; ring
  · refine sum_congr rfl fun c _ => ?_
    rw [eval_mul, eval_C, ← lagq_eq h]; simp only [bval, bpt, Sum.elim_inr]; ring

/-- **Any `f + ν` shares give the lot back.** Interpolating the packed shares of any `f + ν` parties at slot `u` gives the
lot's value there. -/
theorem assemble (h : St.N + St.ν < Common.q) (v : Vec 5 Fq) (coins : St.C → Share St) (P : Finset (Fin St.N))
    (hP : P.card = St.ν + St.C.card) (idx : Fin (St.Gp * 256)) (u : Fin St.ν) :
    (Lagrange.interpolate P ptq (fun p => shareOf v coins p idx)).eval (slotq u) = slotVal v idx.divNat u idx.modNat := by
  have hdeg : (sharePoly v coins idx).degree < P.card := by
    have h1 := Lagrange.degree_interpolate_lt (s := (univ : Finset (Fin St.ν ⊕ St.C))) (bval v coins idx)
      (bpt_injective h).injOn
    have h2 : (univ : Finset (Fin St.ν ⊕ St.C)).card = P.card := by
      rw [hP, card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    unfold sharePoly; rw [← h2]; exact h1
  have e := Lagrange.eq_interpolate (s := P) (v := ptq) (ptq_injective (by omega)).injOn hdeg
  simp_rw [shareOf_eq_eval h]
  rw [← e]
  unfold sharePoly
  rw [show slotq u = bpt (Sum.inl u) from rfl, Lagrange.eval_interpolate_at_node _ (bpt_injective h).injOn (mem_univ _)]
  rfl

/-! ## The shares of a response -/

theorem divNat_fpf {n : ℕ} (j : Fin n) (k : Fin 256) : (finProdFinEquiv (j, k)).divNat = j :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (j, k))
theorem modNat_fpf {n : ℕ} (j : Fin n) (k : Fin 256) : (finProdFinEquiv (j, k)).modNat = k :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (j, k))

/-- The sign and coefficient of `c` in a product in `R_q = F_q[X]/(X^256 + 1)`. -/
def tw (c : Fin 256 → ℤ) (k e : Fin 256) : Fq := if e ≤ k then (c (k - e) : Fq) else -(c (k - e) : Fq)

theorem scale_apply {n : ℕ} (c : Fin 256 → ℤ) (v : Vec n Fq) (j : Fin n) (k : Fin 256) :
    scale c v (finProdFinEquiv (j, k)) = ∑ e, tw c k e * v (finProdFinEquiv (j, e)) := by
  simp only [scale, ringMul, divNat_fpf, modNat_fpf, tw]

theorem slotVal_scale (c : Fin 256 → ℤ) (v : Vec 5 Fq) (m : ℕ) (u : Fin St.ν) (k : Fin 256) :
    slotVal (scale c v) m u k = ∑ e, tw c k e * slotVal v m u e := by
  unfold slotVal
  split_ifs with h
  · exact scale_apply c v _ k
  · simp

theorem slotVal_add (v v' : Vec 5 Fq) (m : ℕ) (u : Fin St.ν) (k : Fin 256) :
    slotVal (v + v') m u k = slotVal v m u k + slotVal v' m u k := by
  unfold slotVal; split_ifs <;> simp

theorem fpf_eta {n : ℕ} (idx : Fin (n * 256)) : finProdFinEquiv (idx.divNat, idx.modNat) = idx :=
  finProdFinEquiv.apply_symm_apply idx

/-- **Packed shares commute with the product by a ring element.** -/
theorem shareOf_scale (c : Fin 256 → ℤ) (v : Vec 5 Fq) (coins : St.C → Share St) (i : Fin St.N) :
    shareOf (scale c v) (fun x => scale c (coins x)) i = scale c (shareOf v coins i) := by
  funext idx
  rw [← fpf_eta idx, scale_apply]
  simp only [shareOf, divNat_fpf, modNat_fpf, slotVal_scale, scale_apply, mul_add, sum_add_distrib, mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

set_option maxRecDepth 8000 in
/-- **Packed shares are additive.** -/
theorem shareOf_add (v v' : Vec 5 Fq) (coins coins' : St.C → Share St) (i : Fin St.N) :
    shareOf (v + v') (fun x => coins x + coins' x) i = shareOf v coins i + shareOf v' coins' i := by
  funext idx
  simp only [shareOf, slotVal_add, Pi.add_apply, mul_add, sum_add_distrib]
  ring

theorem modq_add {n : ℕ} (y y' : Vec n ℤ) : modq (y + y') = modq y + modq y' := by
  funext i; simp [modq]

theorem modq_scale {n : ℕ} (c : Fin 256 → ℤ) (y : Vec n ℤ) : modq (scale c y) = scale c (modq y) := by
  funext i
  simp only [modq, scale, ringMul, Int.cast_sum, Int.cast_mul, apply_ite (Int.cast (R := Fq)), Int.cast_neg, Int.cast_id]

/-- **The shares of a response.** A party's share of `X^g y + c X^r s` is `X^g` times its share of `y` plus `c X^r` times
its share of `s`, with the corrupt parties' shares formed alike. -/
theorem response_shares (y s : Vec 5 ℤ) (g r : ZMod 512) (c : Fin 256 → ℤ) (cy cs : St.C → Share St) (i : Fin St.N) :
    rot g (shareOf (modq y) cy i) + scale c (rot r (shareOf (modq s) cs i)) =
      shareOf (modq (rot g y + scale c (rot r s))) (fun x => rot g (cy x) + scale c (rot r (cs x))) i := by
  simp only [rot, modq_add, modq_scale]
  rw [shareOf_add, shareOf_scale, shareOf_scale, shareOf_scale]

/-- **Any `f + ν` shares of a response give the response.** Interpolating at slot `u` the shares of `X^g y + c X^r s`
that any `f + ν` parties hold gives the response's value there. -/
theorem assemble_response (h : St.N + St.ν < Common.q) (y s : Vec 5 ℤ) (g r : ZMod 512) (c : Fin 256 → ℤ)
    (cy cs : St.C → Share St) (P : Finset (Fin St.N)) (hP : P.card = St.ν + St.C.card) (idx : Fin (St.Gp * 256))
    (u : Fin St.ν) :
    (Lagrange.interpolate P ptq
      (fun p => (rot g (shareOf (modq y) cy p) + scale c (rot r (shareOf (modq s) cs p))) idx)).eval (slotq u) =
      slotVal (modq (rot g y + scale c (rot r s))) idx.divNat u idx.modNat := by
  simp_rw [response_shares]
  exact assemble h _ _ P hP idx u

end Freshet.Witness.HonestRun
