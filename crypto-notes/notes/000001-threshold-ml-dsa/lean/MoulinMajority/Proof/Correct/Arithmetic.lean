import Moulin.Proof.Signer.Whole.Base
import MoulinMajority.Model.Correct
import MoulinMajority.Proof.Packed.Base
open Common Moulin
noncomputable section
namespace MoulinMajority.Correct
open Classical Finset Shared.Games Moulin.Proof Common
open Shared.Gauss (Chal)
open Moulin.Proof.Box (Ora X)

theorem q_zero : (8380417 : Fq) = 0 := by exact_mod_cast ZMod.natCast_self q
theorem val_of_int {x : Fq} {m : ℤ} (hx : x = (m : Fq)) (h0 : 0 ≤ m) (h1 : m < 8380417) : (x.val : ℤ) = m := by
  rw [hx, ZMod.val_intCast]; exact Int.emod_eq_of_lt h0 h1
theorem useHint_back {r : Fq} {w : ZMod 16} {e : ℤ} {h : Bool} (hr : r = 523776 * (w.val : Fq) + e)
    (e0 : -523776 < e) (e1 : e < 523776) (hh : h = true ↔ useHint false r ≠ w) : useHint h r = w := by
  cases h with
  | false => by_contra c; simpa using hh.2 c
  | true =>
    have ne := hh.1 rfl
    have hw : w.val < 16 := ZMod.val_lt w
    have hv : (r.val : ℤ) = 523776 * w.val + e ∨ (r.val : ℤ) = 523776 * w.val + e + 8380417 := by
      by_cases c : 0 ≤ 523776 * (w.val : ℤ) + e
      · exact .inl (val_of_int (by push_cast; exact hr) c (by omega))
      · refine .inr (val_of_int ?_ (by omega) (by omega))
        push_cast; rw [q_zero, add_zero]; exact hr
    have hlt : (r.val : ℤ) < 8380417 := by exact_mod_cast ZMod.val_lt r
    have cast : ∀ j : ℤ, (j : ZMod 16) = w ↔ j % 16 = w.val := fun j => by
      rw [← ZMod.val_injective 16 |>.eq_iff, ← Int.natCast_inj, ZMod.val_intCast]; rfl
    have plus : ∀ j : ℤ, (j : ZMod 16) + 1 = ((j + 1 : ℤ) : ZMod 16) := by intro j; push_cast; rfl
    have minus : ∀ j : ℤ, (j : ZMod 16) - 1 = ((j - 1 : ℤ) : ZMod 16) := by intro j; push_cast; rfl
    (rewrite [useHint_fun] at ne ⊢; beta_reduce at ne ⊢; rewrite [decompose_fun] at ne ⊢; beta_reduce at ne ⊢; unfold modpm at ne ⊢)
    simp only [plus, minus, q, if_true, Bool.false_eq_true, if_false, ne_eq, cast, Nat.cast_ofNat] at ne ⊢
    split_ifs at ne ⊢ <;> rw [cast] <;> simp only at * <;> omega
theorem power2Round (t : Vec 6 Fq) : (fun i => ((high t i).val * 2 ^ 13 : Fq)) = t - modq (low t) := by
  funext i
  have hlt : (t i).val < 8380417 := ZMod.val_lt (t i)
  have e : (((high t i).val : ℤ)) * 2 ^ 13 = (t i).val - low t i := by
    simp only [high_form, low_form, modpm, Fin.val_ofNat]; split_ifs <;> omega
  have := congrArg (Int.cast : ℤ → Fq) e
  simpa only [modq, Pi.sub_apply, Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat,
    ZMod.natCast_zmod_val] using this
theorem abs_le_size {n : ℕ} (v : Fin n → ℤ) (k : Fin n) : |v k| ≤ size v := by
  have : (v k).natAbs ≤ size v := le_sup (f := fun i => (v i).natAbs) (mem_univ k)
  rw [Int.abs_eq_natAbs]; exact_mod_cast this

theorem picked_iff {g : Tables} {r pk m wt p} : Picked g r pk m wt p ↔ Up.Table.pick g r pk.A (Up.Table.mu g pk m) wt = some p := by
  have e : fixed g (do pickOffset r hash pk.A (← digest hash pk m) wt) = .pure (Up.Table.pick g r pk.A (Up.Table.mu g pk m) wt) := by
    rw [Up.fixed_bind, show fixed g (digest hash pk m) = PMF.pure (Up.Table.mu g pk m) from rfl, PMF.pure_bind]
    exact Up.fixed_steer g r pk.A _ wt
  rw [Picked, e]
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have := congrArg PMF.support h
  simpa using this
theorem pick_spec {g : Tables} {r A mu wt p} (h : Up.Table.pick g r A mu wt = some p) :
    p.ct = take 48 (g (.h (mu ++ w1Encode (bucket (moved A wt p.k))))) ∧ p.c = sampleInBall (g (.h p.ct)) := by
  obtain ⟨j, -, rfl⟩ := Option.map_eq_some_iff.1 h
  exact ⟨by simp only [points], by simp only⟩
theorem accepts_eq (g : Tables) (pk m σ) : fixed g (KeyOnly.accepts hash 55 pk m σ) = .pure ((size (centred σ.z) < 524288 - 196 ∧
    σ.ct = take 48 (g (.h (Up.Table.mu g pk m ++ w1Encode fun i => useHint (σ.h i) (recomputed pk (sampleInBall (g (.h σ.ct))) σ.z i))))) ∧
    KeyOnly.weight σ.h ≤ 55) := rfl
theorem assembles' {g : Tables} {r pk m wt p z} (hp : Picked g r pk m wt p) (hz : size (centred z) < 524288 - 196)
    (hw : ∀ k, ∃ e : ℤ, |e| < 523776 ∧ recomputed pk p.c z k = 523776 * (bucket (moved pk.A wt p.k) k).val + e)
    (hh : KeyOnly.weight (assemble pk wt p z).h ≤ 55) : Accepted g pk m (assemble pk wt p z) := by
  obtain ⟨h1, h2⟩ := pick_spec (picked_iff.1 hp)
  have back : (fun i => useHint ((assemble pk wt p z).h i) (recomputed pk p.c z i)) = bucket (moved pk.A wt p.k) := by
    funext k
    obtain ⟨e, he, hr⟩ := hw k
    exact useHint_back hr (abs_lt.1 he).1 (abs_lt.1 he).2 (by simp only [assemble]; exact @decide_eq_true_iff _ _)
  rw [Accepted, accepts_eq]
  refine congrArg PMF.pure (eq_true ⟨⟨hz, ?_⟩, hh⟩)
  show p.ct = take 48 (g (.h (_ ++ w1Encode fun i => useHint _ (recomputed pk (sampleInBall (g (.h p.ct))) z i))))
  rw [← h2, back]; exact h1
theorem assembles : Assembles := fun g r pk m wt p z hp hz hw hh => by
  refine assembles' hp hz (fun k => ⟨centred (recomputed pk p.c z - fun i => (523776 * (bucket (moved pk.A wt p.k) i).val : Fq)) k, ?_, ?_⟩) hh
  · exact_mod_cast (abs_le_size _ k).trans_lt (Int.ofNat_lt.2 hw)
  · simp [centred]

theorem buckets (a b c : Vec 6 Fq) (k) : ∃ d : ℤ, |d| ≤ 262657 ∧
    (a + b + c) k = 523776 * (bucket (enc' 14 a + enc' 14 b + enc' 14 c) k).val + d := by
  let ph (w : Vec 6 Fq) : ℕ := (2 ^ 15 * (w k).val + q) / (2 * q)
  have hp : (enc' 14 a + enc' 14 b + enc' 14 c) k + 512 = ((ph a + ph b + ph c + 512 : ℕ) : ZMod (2 ^ 14)) := by
    simp only [Pi.add_apply, enc', ph, Nat.cast_add, Nat.cast_ofNat]
  have hw : (a + b + c) k = (((a k).val + (b k).val + (c k).val : ℕ) : Fq) := by
    simp only [Nat.cast_add, ZMod.natCast_val, ZMod.cast_id', id_eq, Pi.add_apply]
  have hb : (bucket (enc' 14 a + enc' 14 b + enc' 14 c) k).val = (ph a + ph b + ph c + 512) % 16384 / 1024 := by
    rw [bucket, hp, ZMod.val_natCast (2 ^ 14), ZMod.val_natCast_of_lt (by omega)]; rfl
  have h1 : 2 * q * (ph a + ph b + ph c) ≤ 2 ^ 15 * ((a k).val + (b k).val + (c k).val) + 3 * q := by simp only [ph, q]; omega
  have h2 : 2 ^ 15 * ((a k).val + (b k).val + (c k).val) ≤ 2 * q * (ph a + ph b + ph c) + 3 * q := by simp only [ph, q]; omega
  rw [hb, hw]
  generalize ph a + ph b + ph c = S at *
  generalize (a k).val + (b k).val + (c k).val = W at *
  refine ⟨W - q * ((S + 512) / 16384 : ℕ) - 523776 * ((S + 512) % 16384 / 1024 : ℕ), ?_, ?_⟩
  · unfold q at *; rw [abs_le]; omega
  · have hq : ((q : ℕ) : Fq) = 0 := ZMod.natCast_self q
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, hq, Int.cast_ofNat]; ring
theorem app_add (A : Mat) (v w : Vec 5 Fq) : A.app (v + w) = A.app v + A.app w := by
  funext c; simp only [Mat.app, ringMul, Pi.add_apply, mul_add, sum_add_distrib]
theorem ringMul_swap (a b : Fin 256 → Fq) (k : Fin 256) :
    ∑ e, (if e ≤ k then a (k - e) else -a (k - e)) * b e = ∑ e, (if e ≤ k then b (k - e) else -b (k - e)) * a e := by
  refine sum_equiv (Equiv.subLeft k) (by simp) fun e _ => ?_
  have : k - e ≤ k ↔ e ≤ k := by
    rw [Fin.le_def, Fin.le_def, Fin.val_sub]; have := e.2; have := k.2; omega
  simp only [Equiv.subLeft_apply, this, sub_sub_cancel]; split_ifs <;> ring
theorem app_offset (A : Mat) (k : Fin 8192) :
    A.app (offset k) = rot (k.val : ZMod 512) (column A 0) + rot (k.val / 512 : ℕ) (column A 1) := by
  funext c
  have v0 : ((k.val : ZMod 512)).val = k.val % 512 := ZMod.val_natCast ..
  have v1 : (((k.val / 512 : ℕ) : ZMod 512)).val = k.val / 512 := ZMod.val_natCast_of_lt (by have := k.2; omega)
  have dm (j : Fin 5) (e : Fin 256) : (finProdFinEquiv (j, e)).divNat = j ∧ (finProdFinEquiv (j, e)).modNat = e :=
    Prod.ext_iff.1 (finProdFinEquiv.symm_apply_apply (j, e))
  have dm6 (j : Fin 6) (e : Fin 256) : (finProdFinEquiv (j, e)).divNat = j ∧ (finProdFinEquiv (j, e)).modNat = e :=
    Prod.ext_iff.1 (finProdFinEquiv.symm_apply_apply (j, e))
  simp only [Mat.app, rot, scale, ringMul, Pi.add_apply, column, offset, (dm _ _).1, (dm _ _).2, (dm6 _ _).1, (dm6 _ _).2, v0, v1,
    Fin.sum_univ_five]
  rw [ringMul_swap (A c.divNat 0), ringMul_swap (A c.divNat 1)]
  simp
theorem recomputed_eq (rho A) (s : Pair) (y : Both Fq) (p : Pick) : recomputed ⟨rho, A, high (Common.image A s)⟩ p.c (y.1 + offset p.k + scale p.c (modq s.1)) =
    A.app y.1 + y.2 + rot (p.k.val : ZMod 512) (column A 0) + rot (p.k.val / 512 : ℕ) (column A 1) - gap A s p.c y.2 := by
  have ht : scale p.c (Common.image A s) = scale p.c (A.app (modq s.1)) + scale p.c (modq s.2) := scale_add ..
  simp only [recomputed, power2Round, gap, scale_sub, ht]
  rw [app_add, app_add, app_offset, app_scale]
  abel
theorem honest : Honest := by
  intro g r rho A s m y p pk wt σ hp ⟨h1, h2, h3⟩
  refine assembles' hp h1 (fun j => ?_) h3
  obtain ⟨d, hd, e⟩ := buckets (A.app y.1 + y.2) (rot (p.k.val : ZMod 512) (column A 0)) (rot (p.k.val / 512 : ℕ) (column A 1)) j
  have hr : recomputed pk p.c _ = _ := recomputed_eq rho A s y p
  have hg : |centred (gap A s p.c y.2) j| ≤ 261118 := (abs_le_size _ j).trans (by exact_mod_cast h2)
  refine ⟨d - centred (gap A s p.c y.2) j, ?_, ?_⟩
  · rw [abs_le] at hd hg; rw [abs_lt]; omega
  · rw [hr, Pi.sub_apply, e]; simp only [centred, Int.cast_sub, ZMod.coe_valMinAbs, moved, wt, pk]; ring

def roundDiv (a : ℤ) : ℤ := (2 * a + Moulin.P) / (2 * Moulin.P)
theorem roundDiv_spec (a : ℤ) : -(Moulin.P : ℤ) < (Moulin.P * roundDiv a - a) * 2 ∧ (Moulin.P * roundDiv a - a) * 2 ≤ Moulin.P := by
  unfold roundDiv Moulin.P; push_cast; omega
theorem lift_form (Λ : ℕ) (x : Fp) (e : ℤ) :
    ((e + (-(q * Λ) * x - e : Fp).valMinAbs : ℤ) : Fq) = (roundDiv (q * ((Λ : Fp) * x).val + e) : ℤ) := by
  let a : ℤ := q * ((Λ : Fp) * x).val + e
  have hr : (-(q * Λ) * x - e : Fp).valMinAbs = Moulin.P * roundDiv a - a := by
    refine (ZMod.valMinAbs_spec _ _).2 ⟨?_, roundDiv_spec a⟩
    have hP : ((Moulin.P : ℕ) : Fp) = 0 := ZMod.natCast_self Moulin.P
    simp only [a, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_natCast, hP, ZMod.natCast_zmod_val]
    ring
  rw [hr, eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]
  exact ⟨1966080 * roundDiv a - ((Λ : Fp) * x).val, by simp only [a, Moulin.P, q]; push_cast; ring⟩
theorem lifts {g Λ : ℕ} (hP : Moulin.P = 2 * g * q * Λ + 1) {ι : Type} (s : Finset ι) (X : ι → Fp) (e : ι → ℤ) (x : ℤ) (hx : ∑ i ∈ s, X i = x) :
    ∃ y : ℤ, ∑ i ∈ s, ((e i + (-(q * Λ) * X i - e i : Fp).valMinAbs : ℤ) : Fq) = y ∧
      |(y : ℝ) - x / (2 * g)| ≤ #s / 2 + |((∑ i ∈ s, e i : ℤ) : ℝ)| / Moulin.P + |(x : ℝ)| / (2 * g * Moulin.P) := by
  have hg : (0 : ℝ) < g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · rw [h] at hP; exact absurd hP (by unfold Moulin.P; omega)
    · exact_mod_cast h
  obtain ⟨k, hk⟩ : (Moulin.P : ℤ) ∣ ∑ i ∈ s, (((Λ : Fp) * X i).val : ℤ) - Λ * x := by
    rw [← ZMod.intCast_eq_intCast_iff_dvd_sub]
    push_cast; simp only [ZMod.natCast_val, ZMod.cast_id', id_eq, ← mul_sum, hx]
  let a (i : ι) : ℤ := q * ((Λ : Fp) * X i).val + e i
  refine ⟨∑ i ∈ s, roundDiv (a i) - q * k, ?_, ?_⟩
  · have hq : ((q : ℕ) : Fq) = 0 := ZMod.natCast_self q
    simp only [lift_form, a, Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast, hq, zero_mul, sub_zero]
  · have hP0 : (0 : ℝ) < Moulin.P := by unfold Moulin.P; norm_num
    have hPR : (Moulin.P : ℝ) = 2 * g * q * Λ + 1 := by exact_mod_cast hP
    let ε (i : ι) : ℤ := Moulin.P * roundDiv (a i) - a i
    have hε : |∑ i ∈ s, (ε i : ℝ)| ≤ #s * (Moulin.P / 2) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun i _ => ?_
      obtain ⟨h1, h2⟩ := roundDiv_spec (a i)
      have h1' : -(Moulin.P : ℝ) < (ε i : ℝ) * 2 := by exact_mod_cast h1
      have h2' : (ε i : ℝ) * 2 ≤ Moulin.P := by exact_mod_cast h2
      clear_value ε; clear h1 h2 hPR hP0; generalize (Moulin.P : ℝ) = p at *
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have hy : (Moulin.P : ℤ) * (∑ i ∈ s, roundDiv (a i) - q * k) = q * Λ * x + ∑ i ∈ s, e i + ∑ i ∈ s, ε i := by
      simp only [ε, a, sum_sub_distrib, sum_add_distrib, ← mul_sum]
      linear_combination (q : ℤ) * hk
    have hyR : (Moulin.P : ℝ) * ((∑ i ∈ s, roundDiv (a i) - q * k : ℤ) : ℝ) = q * Λ * x + ((∑ i ∈ s, e i : ℤ) : ℝ) + ∑ i ∈ s, (ε i : ℝ) := by
      exact_mod_cast hy
    generalize ((∑ i ∈ s, roundDiv (a i) - q * k : ℤ) : ℝ) = y at hyR ⊢
    generalize ((∑ i ∈ s, e i : ℤ) : ℝ) = E at hyR ⊢
    have e1 : y - x / (2 * g) = (∑ i ∈ s, (ε i : ℝ)) / Moulin.P + E / Moulin.P - x / (2 * g * Moulin.P) := by
      field_simp; linear_combination 2 * g * hyR - x * hPR
    rw [e1]
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_div, abs_of_pos hP0, div_le_iff₀ hP0]; linarith
    · rw [abs_div, abs_of_pos hP0]
    · rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * g * Moulin.P)]
end MoulinMajority.Correct
