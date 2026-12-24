import Resets.Statement
import Common.Tools.Challenge
import Common.Tools.Law
import Fips204.Proof.Ring
/-! # Two signatures on one commitment -/
noncomputable section
namespace Resets
open Finset Common Fips204.Ntt
open Fips204 (mul1 ringMul_eq elt_scale elt_scale_int)
variable {n : ℕ}

/-! ## Z[X]/(X^256 + 1) has no zero divisors -/
def zeta : ℂ := Complex.exp (2 * Real.pi * Complex.I / (512 : ℕ))
theorem zeta_prim : IsPrimitiveRoot zeta 512 := Complex.isPrimitiveRoot_exp 512 (by norm_num)
theorem zeta_half : zeta ^ 256 = -1 :=
  (zeta_prim.pow (by norm_num) (show 512 = 256 * 2 from rfl)).eq_neg_one_of_two_right
def evC (a : Fin 256 → ℤ) : ℂ := ∑ k, (a k : ℂ) * zeta ^ (k : ℕ)

theorem evC_mul (a f : Fin 256 → ℤ) : evC (mul1 a f) = evC a * evC f := by
  have shift (y : ℂ) (m e : Fin 256) :
      (if e ≤ m + e then y else -y) * zeta ^ ((m + e : Fin 256) : ℕ) = y * zeta ^ (m : ℕ) * zeta ^ (e : ℕ) := by
    have hm := m.isLt
    have he := e.isLt
    rw [mul_assoc, ← pow_add]
    by_cases h : (m : ℕ) + e < 256
    · have h1 : ((m + e : Fin 256) : ℕ) = m + e := by rw [Fin.val_add]; omega
      rw [if_pos (by rw [Fin.le_def]; omega), h1]
    · have h1 : ((m + e : Fin 256) : ℕ) + 256 = m + e := by rw [Fin.val_add]; omega
      rw [if_neg (by rw [Fin.le_def]; omega), ← h1, pow_add, zeta_half]
      ring
  simp only [evC, mul1, Int.cast_sum, Int.cast_mul, sum_mul]
  rw [sum_comm]
  simp only [mul_sum]
  rw [sum_comm (s := univ) (t := univ)
    (f := fun m e : Fin 256 => (a m : ℂ) * zeta ^ (m : ℕ) * ((f e : ℂ) * zeta ^ (e : ℕ)))]
  refine sum_congr rfl fun e _ => ?_
  rw [← Equiv.sum_comp (Equiv.addRight e)]
  refine sum_congr rfl fun m _ => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, apply_ite (Int.cast : ℤ → ℂ), Int.cast_neg]
  rw [mul_right_comm, shift]
  ring

theorem evC_zero {a : Fin 256 → ℤ} (h : evC a = 0) : a = 0 := by
  have hd : (minpoly ℚ zeta).natDegree = 256 := by
    rw [← Polynomial.cyclotomic_eq_minpoly_rat zeta_prim (by norm_num), Polynomial.natDegree_cyclotomic,
      show 512 = 2 ^ (8 + 1) from rfl, Nat.totient_prime_pow_succ Nat.prime_two]
    rfl
  have li := linearIndependent_pow (K := ℚ) zeta
  rw [hd, Fintype.linearIndependent_iff] at li
  funext k
  have := li (fun k => (a k : ℚ)) (by simpa [evC, Algebra.smul_def] using h) k
  exact_mod_cast this

theorem ext_elt {S : Type} {u v : Vec n S} (h : ∀ j, elt u j = elt v j) : u = v := by
  funext i
  have := congrFun (h i.divNat) i.modNat
  simpa only [elt, pair_div_mod] using this

theorem scale_sub {S : Type} [CommRing S] (c : Fin 256 → ℤ) (u v : Vec n S) : scale c (u - v) = scale c u - scale c v := by
  funext i; simp only [scale, ringMul, Pi.sub_apply, mul_sub, sum_sub_distrib]
theorem scale_add {S : Type} [CommRing S] (c : Fin 256 → ℤ) (u v : Vec n S) : scale c (u + v) = scale c u + scale c v := by
  funext i; simp only [scale, ringMul, Pi.add_apply, mul_add, sum_add_distrib]
theorem sub_scale {S : Type} [CommRing S] (c c' : Fin 256 → ℤ) (v : Vec n S) : scale (c - c') v = scale c v - scale c' v := by
  funext i
  simp only [scale, ringMul, Pi.sub_apply, ← sum_sub_distrib, Int.cast_sub]
  refine sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

/-- A ring element other than zero cancels over the integers. -/
theorem scale_cancel {c : Fin 256 → ℤ} (hc : c ≠ 0) {u v : Vec n ℤ} (h : scale c u = scale c v) : u = v := by
  rw [← sub_eq_zero, ← scale_sub] at h
  rw [← sub_eq_zero]
  refine ext_elt fun j => ?_
  have h1 : evC (elt (scale c (u - v)) j) = 0 := by rw [h]; simp [evC, elt]
  rw [elt_scale_int, evC_mul] at h1
  exact evC_zero ((mul_eq_zero.1 h1).resolve_left fun h0 => hc (evC_zero h0))

/-! ## Norms and linearity -/
theorem size_le {m : ℕ} {v : Fin m → ℤ} {b : ℕ} : size v ≤ b ↔ ∀ i, |v i| ≤ b := by
  simp only [size, Finset.sup_le_iff, mem_univ, forall_const]
  exact forall_congr' fun i => by rw [← Int.natCast_natAbs, Nat.cast_le]
theorem abs_scale {c : Fin 256 → ℤ} {v : Vec n ℤ} {a b : ℤ} (hc : ∑ k, |c k| ≤ a) (hv : ∀ i, |v i| ≤ b) (i) :
    |scale c v i| ≤ a * b := by
  have hb : 0 ≤ b := (abs_nonneg _).trans (hv i)
  calc |scale c v i| ≤ ∑ e, |c (i.modNat - e)| * b := by
        simp only [scale, ringMul]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => ?_)
        rw [abs_mul]
        refine mul_le_mul (le_of_eq ?_) (hv _) (abs_nonneg _) (abs_nonneg _)
        split_ifs <;> simp
    _ = (∑ k, |c k|) * b := by
        rw [← sum_mul]; congr 1; exact Equiv.sum_comp (Equiv.subLeft i.modNat) fun k => |c k|
    _ ≤ a * b := mul_le_mul_of_nonneg_right hc hb
theorem modq_scale (c : Fin 256 → ℤ) (v : Vec n ℤ) : modq (scale c v) = scale c (modq v) := by
  funext i
  simp only [modq, scale, ringMul, Int.cast_sum, Int.cast_mul, apply_ite (Int.cast : ℤ → Fq), Int.cast_neg, Int.cast_id]
theorem modq_centred (v : Vec n Fq) : modq (centred v) = v := funext fun _ => ZMod.coe_valMinAbs _
theorem centred_le (y : Vec n ℤ) {b : ℕ} (h : ∀ i, |y i| ≤ b) : size (centred (modq y)) ≤ b := by
  refine Finset.sup_le fun i _ => ?_
  have h1 := ZMod.natAbs_min_of_le_div_two q (centred (modq y) i) (y i) (ZMod.coe_valMinAbs _) (ZMod.natAbs_valMinAbs_le _)
  have h2 := h i
  rw [← Int.natCast_natAbs, Nat.cast_le] at h2
  exact h1.trans h2
theorem app_sub (A : Mat) (u v : Vec 5 Fq) : A.app (u - v) = A.app u - A.app v := by
  funext i; simp only [Mat.app, ringMul, Pi.sub_apply, mul_sub, sum_sub_distrib]
theorem app_scale (A : Mat) (c : Fin 256 → ℤ) (v : Vec 5 Fq) : A.app (scale c v) = scale c (A.app v) := by
  refine ext_elt fun r => ntt_injective ?_
  have e {m : ℕ} (w : Vec m Fq) (j : Fin m) : ntt (elt (scale c w) j) = ntt (fun k => (c k : Fq)) * ntt (elt w j) := by
    rw [elt_scale, ← ringMul_eq, carries]
  rw [e, ntt_app, ntt_app, mul_sum]
  exact sum_congr rfl fun j _ => by rw [e]; ring

/-! ## Rounding -/
theorem hint_close (h : Bool) (r : Fq) : ∃ e : ℤ, |e| ≤ 523777 ∧ r = 523776 * ((useHint h r).val : Fq) + e := by
  have hr : r.val < 8380417 := ZMod.val_lt r
  have key : ∃ e k : ℤ, |e| ≤ 523777 ∧ (r.val : ℤ) = 523776 * ((useHint h r).val : ℤ) + e + 8380417 * k := by
    have hv : ∃ d : ℤ, ((useHint h r).val : ℤ) = d % 16 ∧ d = if h then (if 0 < (decompose r).2 then (decompose r).1 + 1
        else (decompose r).1 - 1) else (decompose r).1 := by
      refine ⟨_, ?_, rfl⟩
      rw [← show ((16 : ℕ) : ℤ) = 16 from rfl, ← ZMod.val_intCast]
      congr 2
      simp only [useHint_form]
      split_ifs <;> push_cast <;> rfl
    obtain ⟨d, h1, h2⟩ := hv
    rw [h1]
    generalize hD : (r.val : ℤ) - 523776 * (d % 16) = D
    have hb : -523777 ≤ D ∧ D ≤ 523777 ∨ -523777 ≤ D - 8380417 ∧ D - 8380417 ≤ 523777 ∨
        -523777 ≤ D + 8380417 ∧ D + 8380417 ≤ 523777 := by
      simp only [decompose_form, modpm, q] at h2
      split_ifs at h2 <;> simp only [] at * <;> omega
    rcases hb with b | b | b
    · exact ⟨D, 0, abs_le.2 b, by omega⟩
    · exact ⟨D - 8380417, 1, abs_le.2 b, by omega⟩
    · exact ⟨D + 8380417, -1, abs_le.2 b, by omega⟩
  obtain ⟨e, k, he, hk⟩ := key
  refine ⟨e, he, ?_⟩
  have := congrArg (Int.cast : ℤ → Fq) hk
  have hq : ((8380417 : ℤ) : Fq) = 0 := by exact_mod_cast ZMod.natCast_self 8380417
  rw [Int.cast_add, Int.cast_mul (8380417 : ℤ), hq] at this
  simpa using this
theorem high_low (t : Vec 6 Fq) : t = scaleUp (high t) + modq (low t) := by
  funext i
  have hr : (t i).val < 8380417 := ZMod.val_lt _
  have : ((t i).val : ℤ) = ((high t i).val : ℤ) * 2 ^ 13 + low t i := by
    simp only [high_form, low_form, modpm, Fin.val_ofNat]
    split_ifs <;> omega
  have h2 := congrArg (Int.cast : ℤ → Fq) this
  rw [Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
    Int.cast_ofNat] at h2
  exact h2
theorem abs_low (t : Vec 6 Fq) (i) : |low t i| ≤ 4096 := by
  simp only [low_form, modpm, abs_le]
  split_ifs <;> omega

theorem reuse_holds : Reuse := by
  intro A s η c c' z z' h h' hη hs1 hs2 hc hc' hne hz hz' hw
  have hd : ∑ k, |(c - c') k| ≤ 98 := by
    calc ∑ k, |(c - c') k| ≤ ∑ k, (|c k| + |c' k|) := sum_le_sum fun k _ => abs_sub _ _
      _ ≤ 98 := by rw [sum_add_distrib]; omega
  have hz1 := size_le.1 (Nat.le_of_lt_succ (n := 524091) hz)
  have hz2 := size_le.1 (Nat.le_of_lt_succ (n := 524091) hz')
  have a1 := abs_scale hd (size_le.1 hs1)
  set y : Vec 5 ℤ := centred z - centred z' - scale (c - c') s.1 with hy
  have yb (i) : |y i| ≤ (1048182 + 98 * η : ℕ) := by
    have := hz1 i; have := hz2 i; have := a1 i
    simp only [hy, Pi.sub_apply, abs_le] at *
    push_cast at *
    omega
  have ym : modq y = z - z' - scale (c - c') (modq s.1) := by
    rw [← modq_scale]
    conv_rhs => rw [← modq_centred z, ← modq_centred z']
    funext i; simp only [hy, modq, Pi.sub_apply, Int.cast_sub]
  by_cases h0 : z - z' - scale (c - c') (modq s.1) = 0
  · left
    have y0 : scale (c - c') s.1 = centred z - centred z' := by
      rw [eq_comm, ← sub_eq_zero]
      funext i
      have h1 : ((y i : ℤ) : Fq) = 0 := congrFun (ym.trans h0) i
      have h2 := yb i
      refine Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1) ?_
      change |y i| < ((8380417 : ℕ) : ℤ)
      push_cast at *
      omega
    exact fun x => ⟨fun hx => scale_cancel (sub_ne_zero.2 hne) (hx.trans y0.symm), fun hx => hx ▸ y0⟩
  · right
    refine ⟨h0, ym ▸ centred_le y yb, ?_⟩
    choose e he he' using fun i => hint_close (h i) ((A.app z - scale c (scaleUp (high (image A s)))) i)
    choose f hf hf' using fun i => hint_close (h' i) ((A.app z' - scale c' (scaleUp (high (image A s)))) i)
    have a2 : ∀ i, |scale (c - c') (s.2 - low (image A s)) i| ≤ 98 * (η + 4096) := abs_scale hd fun i => by
      have := size_le.1 hs2 i; have := abs_low (image A s) i
      simp only [Pi.sub_apply, abs_le] at *
      omega
    have key : -A.app (z - z' - scale (c - c') (modq s.1)) = modq (f - e - scale (c - c') (s.2 - low (image A s))) := by
      have t1 : A.app (modq s.1) = scaleUp (high (image A s)) + modq (low (image A s)) - modq s.2 := by
        rw [← high_low, Common.image, add_sub_cancel_right]
      have m1 : modq (f - e - scale (c - c') (s.2 - low (image A s))) =
          modq f - modq e - (scale (c - c') (modq s.2) - scale (c - c') (modq (low (image A s)))) := by
        rw [scale_sub, ← modq_scale, ← modq_scale]
        funext i; simp only [modq, Pi.sub_apply, Int.cast_sub]
      rw [m1, app_sub, app_sub, app_scale, t1, scale_sub, scale_add, sub_scale c c' (scaleUp _)]
      funext i
      have w := congrFun hw i
      have e1 := he' i
      have f1 := hf' i
      simp only [recomputed] at w
      rw [w] at e1
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, modq] at *
      linear_combination f1 - e1
    rw [key]
    refine centred_le _ fun i => ?_
    have := he i; have := hf i; have := a2 i
    simp only [Pi.sub_apply, abs_le] at *
    push_cast at *
    omega

theorem twice_holds : Twice := by
  intro W X η hη
  let p : W.Prog _ := do let a ← W.matrix; let r ← X.run W a; pure (a, r)
  have key := W.env.pr_le_add_of_imp p
    (A := fun (_, s, (σ, w, c), (σ', w', c')) => size s.1 ≤ η ∧ size s.2 ≤ η ∧ size (centred σ.z) < 524288 - 196 ∧
      size (centred σ'.z) < 524288 - 196 ∧ w = w' ∧ c ≠ c')
    (B := fun (_, s, (σ, _, c), (σ', _, c')) => quotient c c' σ.z σ'.z = s.1)
    (C := fun (a, s, (σ, _, c), (σ', _, c')) => let x := σ.z - σ'.z - scale (c - c') (modq s.1)
      (x, -a.2.app x) ≠ 0 ∧ a.2.app x + -a.2.app x = 0 ∧ size (centred x) ≤ 1048182 + 98 * η ∧
        size (centred (-a.2.app x)) ≤ 1047554 + 98 * (η + 4096)) ?_
  · simpa only [p, World.Pr, World.msis, System.solver, map_bind, map_pure, bind_assoc, pure_bind] using key
  have form : Leaves (fun (a, s, (σ, w, c), (σ', w', c')) => ∃ o o', c = sampleInBall o ∧ c' = sampleInBall o' ∧
      w = recomputed a.2 s c σ.z σ.h ∧ w' = recomputed a.2 s c' σ'.z σ'.h) p := by
    have all : ∀ {β γ : Type} {P : γ → Prop} (q : W.Prog β) {k : β → W.Prog γ}, (∀ b, Leaves P (k b)) → Leaves P (q >>= k) := by
      intro β γ P q k hk
      induction q with
      | ret a => exact hk a
      | draw l f ih => exact ih
      | ask x f ih => exact ih
    simp only [p, System.run, recompute, digest, bind_assoc, pure_bind]
    exact all _ fun a => all _ fun ⟨s, ⟨m, σ⟩, m', σ'⟩ => all _ fun _ => all _ fun _ => all _ fun o => all _ fun _ =>
      all _ fun _ => all _ fun o' => by
        simp only [pure, Leaves]
        exact ⟨o, o', rfl, rfl, funext fun _ => rfl, funext fun _ => rfl⟩
  rintro ⟨a, s, ⟨σ, w, c⟩, σ', w', c'⟩ hr ⟨h1, h2, h3, h4, h5, h6⟩
  simp only [Env.law, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
  obtain ⟨e, -, r, hr, e2⟩ := hr
  have := lawWith_leaves form e r hr
  rw [e2] at this
  obtain ⟨o, o', rfl, rfl, rfl, rfl⟩ := this
  rcases reuse_holds a.2 s η _ _ σ.z σ'.z σ.h σ'.h hη h1 h2 (sampleInBall_sum o) (sampleInBall_sum o') h6 h3 h4 h5
    with k | k
  · exact .inl ((k _).1 (Classical.epsilon_spec (p := fun x => scale _ x = centred σ.z - centred σ'.z) ⟨s.1, (k _).2 rfl⟩))
  · exact .inr ⟨fun y => k.1 (Prod.mk.inj y).1, add_neg_cancel _, k.2⟩
end Resets
