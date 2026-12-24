import Sylvanite.Proof.Math.PkCert.Slots
import Sylvanite.Spec.Lemmas.Math.PkCert.CertMore
import Sylvanite.Proof.Defs.Lemmas.Eqns.Math.PkCert.Cert
/-!
# One group of the pi_pk certificate, from the constraints modulo `q`
-/

namespace Sylvanite.Math.PkCert
open Sylvanite.Neg Finset
variable {N h q : ℕ} [NeZero N] {ι : Type} [Fintype ι]

theorem IsBits.exists_nat {A : Type} [CommRing A] [IsDomain A] {n : ℕ} {v : A} (hv : IsBits n v) :
    ∃ b : ℕ, b < 2 ^ n ∧ v = b := by
  obtain ⟨b, hb, rfl⟩ := hv
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨c, hc, e⟩ := ih fun t ht => hb t (by omega)
    rw [sum_range_succ, e]
    rcases eq_zero_or_one_of_sq_eq_self (x := b n) (by rw [sq]; exact hb n (by omega)) with h0 | h1
    · exact ⟨c, by rw [pow_succ]; omega, by simp [h0]⟩
    · exact ⟨c + 2 ^ n, by rw [pow_succ]; omega, by simp [h1]⟩

/-- A range check that cannot wrap holds over the integers. -/
theorem nonneg_of_isBits [Fact q.Prime] {n : ℕ} {v : ℤ} (hv : IsBits n (v : ZMod q))
    (hlo : (2 : ℤ) ^ n ≤ q + v) : 0 ≤ v := by
  obtain ⟨b, hb, e⟩ := hv.exists_nat
  have hb' : (b : ℤ) < 2 ^ n := by exact_mod_cast hb
  have hd : (q : ℤ) ∣ b - v := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 (by simpa using e)
  by_contra hneg
  have := Int.le_of_dvd (by omega) hd
  omega

theorem cf_gram_lift [NeZero q] (P : ι → Neg (ZMod q) N) (j : ℕ) (hj : j < N) :
    ((cf (gram fun a => lift (P a)) j : ℤ) : ZMod q) = cf (gram P) j :=
  coeff_gram_lift P ⟨j, hj⟩

namespace Grp
variable (G : Grp)

variable {G} {n κ : ℕ} {T : ℕ → ℤ} {B2 : ℤ}

/-- Soundness modulo `q`: under the guard bound nothing wraps. -/
theorem Rel.le [Fact q.Prime] {ψ : ZMod q} (hψ : IsPrimitiveRoot ψ (2 * N)) (hn : N = 2 ^ n)
    (hN : N = 2 * h) (hT : CosTable N κ T) (hok : G.ok h q κ B2 = true) {E : ι → Neg (ZMod q) N}
    (H : G.Rel hψ n h κ T E) (hB : nsqV (fun a => lift (E a)) ≤ B2) :
    G.Le h κ T fun a => lift (E a) := by
  have hN0 := NeZero.ne N
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true, List.mem_range] at hok
  set L := fun a => lift (E a) with hL
  have norm : IsBits G.fb ((G.F2 : ZMod q) - cf (gram E) 0) → nsqV L ≤ G.F2 := fun hb => by
    rw [← cf_gram_lift E 0 (by omega), cf_gram_zero, ← Int.cast_sub, ← hL] at hb
    have := nonneg_of_isBits hb (by have := hok.1; omega)
    omega
  rw [Rel] at H
  split_ifs at H with hs
  · obtain ⟨g, hg, hF, hbits⟩ := H
    have hg' := cf_gram_of_pairSum hψ hn hN E g hg
    rw [hg' 0 (by omega)] at hF
    have hF := norm hF
    refine ⟨hF, fun _ k hk => ?_⟩
    have hFr : (nsqV L : ℝ) ≤ G.F2 := by exact_mod_cast hF
    have hall : ∀ k, frobSq L _ (root_pow (N := N) k) ≤ h * (G.F2 : ℝ) := fun k =>
      (frobSq_le_half hN L _).trans (mul_le_mul_of_nonneg_left hFr (Nat.cast_nonneg _))
    have h1 := tabSum_err hN L hT hall hFr k
    set E0 : ℤ := (h * G.F2 + 1) / 2 with hE0
    have hF0 : (0 : ℝ) ≤ G.F2 := le_trans (by exact_mod_cast nsqV_nonneg L) hFr
    have hE : (h : ℝ) * G.F2 ≤ 2 * E0 := by exact_mod_cast (by omega : h * G.F2 ≤ 2 * E0)
    have hhF : 0 ≤ (h : ℝ) * G.F2 := by positivity
    have h2 : ((h : ℝ) - 1) * (h * G.F2) * G.F2 ≤ 8 * (E0 : ℝ) ^ 2 := by
      nlinarith [mul_nonneg hhF hF0, mul_le_mul hE hE hhF (hhF.trans hE), sq_nonneg (E0 : ℝ)]
    have h3 := (abs_le_of_sq_le_sq' (by linarith :
      (((tabSum N h κ T (cf (gram L)) k : ℤ) : ℝ) - 2 ^ κ * frobSq L _ (root_pow k)) ^ 2
        ≤ (E0 : ℝ) ^ 2) (by linarith)).2
    have h4 : (2 : ℝ) ^ κ * frobSq L _ (root_pow k) ≤ 2 ^ κ * (h * G.F2) :=
      mul_le_mul_of_nonneg_left (hall k) (by positivity)
    have h5 : tabSum N h κ T (cf (gram L)) k ≤ 2 ^ κ * (h * G.F2) + E0 := by
      have : ((tabSum N h κ T (cf (gram L)) k : ℤ) : ℝ) ≤ 2 ^ κ * (h * G.F2) + E0 := by linarith
      exact_mod_cast this
    have hb := hbits k hk
    rw [tabSum_cast (g' := cf (gram L)) (by omega)
      (fun j hj => by rw [hg' j hj, cf_gram_lift E j (by omega)]), ← Int.cast_sub] at hb
    have hw := ((hok.2.resolve_left (by simp [hs])).2 k hk).2
    have := nonneg_of_isBits hb (by omega)
    omega
  · rw [cf_gram_zero_pairSum hψ hn hN] at H
    exact ⟨norm H, fun h => absurd h hs⟩

end Grp
end Sylvanite.Math.PkCert
