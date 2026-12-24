import Sylvanite.Proof.Impl.NizkPkDefs
/-! The certificate tests modulo `q` are the integer tests when nothing wraps. -/
open Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Math.PkCert Neg

theorem val_of_range {q : ℕ} [NeZero q] {v : ℤ} (h0 : 0 ≤ v) (h1 : v < q) : (v : ZMod q).val = v.toNat := by
  have := ZMod.val_intCast (n := q) v
  rw [Int.emod_eq_of_lt h0 h1] at this; omega

theorem range_of_val {q n : ℕ} [NeZero q] {v : ℤ} (hlo : (2 : ℤ) ^ n ≤ q + v) (hhi : v < q)
    (h : (v : ZMod q).val < 2 ^ n) : 0 ≤ v ∧ v < 2 ^ n := by
  have h' : (((v : ZMod q).val : ℕ) : ℤ) < 2 ^ n := by exact_mod_cast h
  have hp : (0 : ℤ) < 2 ^ n := by positivity
  by_cases h0 : 0 ≤ v
  · rw [val_of_range h0 hhi] at h'; omega
  · have e : (v : ZMod q) = ((v + q : ℤ) : ZMod q) := by simp
    rw [e, val_of_range (by omega) (by omega)] at h'; omega

variable {N h κ q : ℕ} [NeZero N] [NeZero q] {ι : Type} [Fintype ι] {T : ℕ → ℤ} {G : Grp} {B2 : ℤ}

theorem tabSum_range (hN : N = 2 * h) (hT : CosTable N κ T) (E : ι → Neg ℤ N) {F2 : ℤ} (hF : nsqV E ≤ F2)
    (k : ℕ) : -(h * F2) ≤ tabSum N h κ T (Math.PkCert.cf (gram E)) k ∧
      tabSum N h κ T (Math.PkCert.cf (gram E)) k ≤ 2 ^ κ * (h * F2) + (h * F2 + 1) / 2 := by
  have hFr : (nsqV E : ℝ) ≤ F2 := by exact_mod_cast hF
  have hall : ∀ k, frobSq E _ (root_pow (N := N) k) ≤ h * (F2 : ℝ) := fun k =>
    (frobSq_le_half hN E _).trans (mul_le_mul_of_nonneg_left hFr (Nat.cast_nonneg _))
  have h1 := tabSum_err hN E hT hall hFr k
  set E0 : ℤ := (h * F2 + 1) / 2 with hE0
  have hF0 : (0 : ℝ) ≤ F2 := le_trans (by exact_mod_cast nsqV_nonneg E) hFr
  have hE : (h : ℝ) * F2 ≤ 2 * E0 := by exact_mod_cast (by omega : h * F2 ≤ 2 * E0)
  have hhF : 0 ≤ (h : ℝ) * F2 := by positivity
  have hz : 0 ≤ (h : ℤ) * F2 := by exact_mod_cast hhF
  have hE' : (E0 : ℝ) ≤ h * F2 := by exact_mod_cast (by omega : E0 ≤ h * F2)
  have h2 : ((h : ℝ) - 1) * (h * F2) * F2 ≤ 8 * (E0 : ℝ) ^ 2 := by
    nlinarith [mul_nonneg hhF hF0, mul_le_mul hE hE hhF (hhF.trans hE), sq_nonneg (E0 : ℝ)]
  have h3 := abs_le_of_sq_le_sq' (by linarith :
    (((tabSum N h κ T (Math.PkCert.cf (gram E)) k : ℤ) : ℝ) - 2 ^ κ * frobSq E _ (root_pow k)) ^ 2
      ≤ (E0 : ℝ) ^ 2) (by linarith)
  have h4 : (2 : ℝ) ^ κ * frobSq E _ (root_pow k) ≤ 2 ^ κ * (h * F2) :=
    mul_le_mul_of_nonneg_left (hall k) (by positivity)
  have h5 : 0 ≤ (2 : ℝ) ^ κ * frobSq E _ (root_pow (N := N) k) := by unfold frobSq; positivity
  constructor
  · have : -((h : ℝ) * F2) ≤ ((tabSum N h κ T (Math.PkCert.cf (gram E)) k : ℤ) : ℝ) := by linarith [h3.1]
    exact_mod_cast this
  · have : ((tabSum N h κ T (Math.PkCert.cf (gram E)) k : ℤ) : ℝ) ≤ 2 ^ κ * (h * F2) + E0 := by linarith [h3.2]
    exact_mod_cast this

/-- The test that the code runs on one group. -/
def ModTest (q h κ : ℕ) (T : ℕ → ℤ) (G : Grp) (E : ι → Neg ℤ N) : Prop :=
  ((G.F2 - Math.PkCert.cf (gram E) 0 : ℤ) : ZMod q).val < 2 ^ G.fb ∧ (G.spectral → ∀ i < h,
    ((G.bd i - tabSum N h κ T (Math.PkCert.cf (gram E)) i : ℤ) : ZMod q).val < 2 ^ G.nb)

/-- The residues are the integers themselves. -/
def Exact (q h κ : ℕ) (T : ℕ → ℤ) (G : Grp) (E : ι → Neg ℤ N) : Prop :=
  ((G.F2 - Math.PkCert.cf (gram E) 0 : ℤ) : ZMod q).val = (G.F2 - Math.PkCert.cf (gram E) 0).toNat ∧ (G.spectral → ∀ i < h,
    ((G.bd i - tabSum N h κ T (Math.PkCert.cf (gram E)) i : ℤ) : ZMod q).val = (G.bd i - tabSum N h κ T (Math.PkCert.cf (gram E)) i).toNat)

theorem modTest_iff (hN : N = 2 * h) (hT : CosTable N κ T) (hok : G.ok h q κ B2 = true) (E : ι → Neg ℤ N)
    (hB : nsqV E ≤ B2) (hF : G.F2 < q) (room : G.spectral = true → ∀ i < h, G.bd i + h * G.F2 < q) :
    (ModTest q h κ T G E ↔ G.Test h κ T E) ∧ (G.Test h κ T E → Exact q h κ T G E) := by
  simp only [Grp.ok, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true, List.mem_range] at hok
  have g0 := cf_gram_zero E
  have n0 := nsqV_nonneg E
  have ex : G.Test h κ T E → Exact q h κ T G E := fun H =>
    ⟨val_of_range H.1.1 (by omega), fun hs i hi => val_of_range (H.2 hs i hi).1 (by
      have := (tabSum_range hN hT E H.le.1 i).1; have := room hs i hi; omega)⟩
  refine ⟨⟨fun H => ?_, fun H => ⟨?_, fun hs i hi => ?_⟩⟩, ex⟩
  · have a := range_of_val (by have := hok.1; omega) (by omega) H.1
    refine ⟨a, fun hs i hi => ?_⟩
    have := tabSum_range hN hT E (F2 := G.F2) (by omega) i
    have hw := ((hok.2.resolve_left (by simp [hs])).2 i hi).2
    exact range_of_val (by omega) (by have := room hs i hi; omega) (H.2 hs i hi)
  · rw [(ex H).1]; have := H.1; zify; rw [Int.toNat_of_nonneg this.1]; exact this.2
  · rw [(ex H).2 hs i hi]; have := H.2 hs i hi; zify; rw [Int.toNat_of_nonneg this.1]; exact this.2

end Sylvanite.Impl
