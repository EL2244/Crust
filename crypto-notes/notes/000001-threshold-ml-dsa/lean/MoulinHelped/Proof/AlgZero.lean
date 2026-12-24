import MoulinMajority.Proof.AlgFit
import MoulinHelped.Model.Claims
import MoulinHelped.Proof.AlgSeats
open Common Moulin MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset Moulin.Proof
variable {G : Setup} {ι V : Type} [AddCommGroup V] [Module Twin V]

def zAt (G : Setup) (ρ e : ℕ) : Twin := ∏ c ∈ G.members ρ ∩ G.corrupt, (1 - (e : Twin) * (G.point c : Twin)⁻¹)
theorem Z_eq (ρ : ℕ) (j : Party G) : vanishing ρ j = zAt G ρ (G.point j) := rfl
theorem zAt_zero (ρ : ℕ) : zAt G ρ 0 = 1 := by simp [zAt]
theorem natCast_mul_inv {e : ℕ} (h1 : 1 ≤ e) (h2 : e ≤ 128) : (e : Twin) * (e : Twin)⁻¹ = 1 := by
  have hP : (e : Fp) ≠ 0 := fun h => by
    have := (ZMod.natCast_eq_natCast_iff' e 0 Moulin.P).1 (by simpa using h)
    rw [Nat.mod_eq_of_lt (by norm_num [Moulin.P]; omega), Nat.zero_mod] at this; omega
  have hq : (e : Fq) ≠ 0 := fun h => by
    have := (ZMod.natCast_eq_natCast_iff' e 0 q).1 (by simpa using h)
    rw [Nat.mod_eq_of_lt (by norm_num [q]; omega), Nat.zero_mod] at this; omega
  ext
  · simp [mul_inv_cancel₀ hP]
  · simp [mul_inv_cancel₀ hq]
theorem Z_corrupt (hG : G.Ok) {ρ : ℕ} {c : Party G} (hc : c ∈ G.members ρ ∩ G.corrupt) : vanishing ρ c = 0 :=
  prod_eq_zero hc (by rw [natCast_mul_inv (point_le hG c).1 (point_le hG c).2, sub_self])
theorem zAt_deg (hG : G.Ok) (ρ : ℕ) : Deg (G.f ρ) (zAt G ρ) := by
  have key (u : Finset (Party G)) : Deg #u fun e : ℕ => ∏ c ∈ u, (1 - (e : Twin) * (G.point c : Twin)⁻¹) := by
    induction u using Finset.induction_on with
    | empty => simpa using Deg.const 0 (1 : Twin)
    | insert k u hk ih =>
      have one : Deg 1 fun e : ℕ => 1 - (e : Twin) * (G.point k : Twin)⁻¹ :=
        ⟨fun m => if m = 0 then 1 else -(G.point k : Twin)⁻¹, fun e => by
          simp [curve, Finset.sum_range_succ, sub_eq_add_neg]⟩
      simp only [prod_insert hk, card_insert_of_notMem hk]
      exact (one.mul ih).mono (by omega)
  exact (key _).mono ((hG.2 ρ).2.1)

theorem leads_mem {t : Task G} (hG : G.Ok) (ht : t.Ok) {j : Party G} (h : t.IsLeader j) :
    j ∈ t.parties \ G.corrupt ∧ j ∈ t.rounders ∧ j ∈ t.dealers :=
  ⟨sdiff_subset_sdiff t.holders_subset subset_rfl (Finset.mem_of_min h),
    least_honest hG ht (Finset.mem_of_min h) fun _ hk => Finset.min_le_of_eq hk h⟩
theorem leads_exists {t : Task G} (hG : G.Ok) (ht : t.Ok) : ∃ j, t.IsLeader j := Finset.min_of_nonempty (honest_holder hG ht)
theorem leads_unique {t : Task G} {j k : Party G} (hj : t.IsLeader j) (hk : t.IsLeader k) : j = k :=
  Option.some.inj (hj.symm.trans hk)

def lead (K : Finset ι) (x : ι → ℕ) (w : ℕ) (δ : ℕ → V) (j : ι) (g : ℕ) : V :=
  ∑ r ∈ range w, coefW x K r j • δ (w * g + r)
theorem lead_add (K : Finset ι) (x : ι → ℕ) (w : ℕ) (δ δ' : ℕ → V) (j : ι) (g : ℕ) :
    lead K x w (δ + δ') j g = lead K x w δ j g + lead K x w δ' j g := by
  simp only [lead, Pi.add_apply, smul_add, sum_add_distrib]
theorem lead_smul (K : Finset ι) (x : ι → ℕ) (w : ℕ) (a : Twin) (δ : ℕ → V) (j : ι) (g : ℕ) :
    lead K x w (a • δ) j g = a • lead K x w δ j g := by
  simp only [lead, Pi.smul_apply, smul_sum, smul_comm a]
theorem sum_lead {K : Finset ι} {x : ι → ℕ} (hx : Set.InjOn x K) (h128 : ∀ a ∈ K, x a ≤ 128) {w : ℕ} (hw : #K = w)
    (δ : ℕ → V) (g : ℕ) {r : ℕ} (hr : r < w) : ∑ j ∈ K, (x j : Twin) ^ r • lead K x w δ j g = δ (w * g + r) := by
  simp only [lead, smul_sum, smul_smul]
  rw [sum_comm]
  simp only [← sum_smul, mul_comm ((x _ : Twin) ^ r)]
  rw [sum_eq_single r]
  · rw [sum_coefW_pow hx h128 (by omega), if_pos rfl, one_smul]
  · intro m hm hmr; rw [sum_coefW_pow hx h128 (by omega), if_neg (Ne.symm hmr), zero_smul]
  · intro h; exact absurd (mem_range.2 hr) h
end MoulinHelped
