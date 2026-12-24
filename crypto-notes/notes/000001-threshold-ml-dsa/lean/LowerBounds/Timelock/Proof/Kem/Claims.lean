import LowerBounds.Timelock.Proof.Kem.Horizon
/-! From uniform draws to the weighted averages of the proof, and the three claims. -/
namespace LowerBounds.Timelock
open Finset LowerBounds.Timelock.Count LowerBounds.Timelock.Views
open scoped Classical

theorem sum_emb {K Pb : Type*} [Fintype K] [Fintype Pb] (f : (K → Pb) → ℝ) :
    ∑ Γ : K ↪ Pb, f Γ = ∑ Γ ∈ Inj K Pb, f Γ := by
  rw [← sum_coe_sort (Inj K Pb)]
  refine Fintype.sum_bijective (fun Γ : K ↪ Pb => (⟨Γ, mem_filter.2 ⟨mem_univ _, Γ.injective⟩⟩ : Inj K Pb))
    ⟨fun a b h => DFunLike.coe_injective (congrArg Subtype.val h), fun Γ => ⟨⟨Γ.1, (mem_filter.1 Γ.2).2⟩, rfl⟩⟩ _ _
    fun _ => rfl

theorem card_emb {K Pb : Type*} [Fintype K] [Fintype Pb] : (Fintype.card (K ↪ Pb) : ℝ) = (Inj K Pb).card := by
  simpa using sum_emb (K := K) (Pb := Pb) fun _ => 1

theorem Pr_eq_sum {Ω : Type*} [Fintype Ω] (E : Ω → Prop) :
    Pr E = (∑ ω, if E ω then (1 : ℝ) else 0) / Fintype.card Ω := by
  rw [Pr, sum_boole]

namespace Kem
variable {K Pb Rho Ct Sk Pub Rel Seed Msg Rw Wr : Type*} [Fintype K] [Fintype Pb] [Fintype Rho] [Fintype Ct]
  [Fintype Sk] [Fintype Pub] [Fintype Seed] [Fintype Msg] [Fintype Rw]

/-- The uniform weight on a finite type. -/
noncomputable def unifW (α : Type*) [Fintype α] : α → ℝ := fun _ => (Fintype.card α : ℝ)⁻¹

theorem unifW_sum (α : Type*) [Fintype α] [Nonempty α] : ∑ a, unifW α a = 1 := by
  simp [unifW]

omit [Fintype Pub] in
theorem chance_eq (E : (K → Pb) → Encaps Pb Rho Ct Sk × Seed → (Pb → Rho) × Msg × Rw → Prop) :
    chance E = AvgI (Scheme.wθ (unifW Seed)) fun Γ θ => Pw (Scheme.wc (unifW (Msg × Rw))) (E Γ θ) := by
  rw [chance, Pr_eq_sum, Fintype.sum_prod_type,
    sum_emb fun Γ => ∑ y : (Encaps Pb Rho Ct Sk × Seed) × (Pb → Rho) × Msg × Rw, if E Γ y.1 y.2 then (1 : ℝ) else 0]
  simp only [AvgI, Pw, Scheme.wθ, Scheme.wc, unifW, ← mul_sum, Fintype.sum_prod_type (α₁ := Encaps Pb Rho Ct Sk × Seed)]
  rw [sum_comm, Fintype.card_prod (K ↪ Pb), Fintype.card_prod (_ × Seed), Fintype.card_prod _ Seed,
    Fintype.card_prod (Pb → Rho)]
  push_cast
  rw [card_emb]
  simp only [div_eq_mul_inv, mul_inv]
  ring

omit [Fintype K] [Fintype Ct] [Fintype Sk] [Fintype Pub] [Fintype Seed] in
theorem tests_weight (R m : ℕ) (cs : Fin (R + 1) → Fin m → (Pb → Rho) × Msg × Rw) :
    ∏ j, Wm (Scheme.wc (unifW (Msg × Rw))) m (cs j) =
      (Fintype.card (Fin (R + 1) → Fin m → (Pb → Rho) × Msg × Rw) : ℝ)⁻¹ := by
  rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_prod (Pb → Rho)]
  simp only [Wm, Scheme.wc, unifW, prod_const, card_univ]
  push_cast
  simp only [mul_inv, inv_pow, mul_pow]

/-- A bound at each point bounds the mean. -/
theorem mean_le {A : Type*} [Fintype A] [Nonempty A] {f : A → ℝ} {a : ℝ} (h : ∀ x, f x ≤ a) :
    (∑ x, f x) / Fintype.card A ≤ a := by
  rw [div_le_iff₀ (by exact_mod_cast Fintype.card_pos)]
  simpa [mul_comm] using sum_le_card_nsmul univ f a fun x _ => h x
end Kem

theorem sparse_holds : ClaimSparse := by
  intro K Pb Pub _ _ _ P advice b lam len u r h1 h2 h3 h4 h5 h6
  have : Nonempty Pb := Fintype.card_pos_iff.1 (by rw [h3]; positivity)
  refine le_of_eq_of_le ?_ (sparse_bound P b lam u r h1 h2 h3 h4 h5 h6 advice)
  rw [Pr_eq_sum, card_emb, ← sum_boole, ← sum_emb]
  congr 1
  exact sum_congr rfl fun _ _ => by congr

theorem horizon_holds : ClaimHorizon := by
  intro K Pb Rho Ct Sk Pub Rel Seed Msg Rw Wr _ _ _ _ _ _ _ _ _ Z b lam kap len u k R qs qA Td ε η γ adv h hγ _ hres
  obtain ⟨s1, s2, s3, s0, s4, s5, s6, sk, s7, s8, s9⟩ := h.sizes
  obtain ⟨n1, n2, n3, n4⟩ := h.nonempty
  have : Nonempty Pb := Fintype.card_pos_iff.1 (lt_of_lt_of_le (by positivity) s3)
  have key := Kem.horizon_weights Z (Kem.unifW Seed) (fun _ => by unfold Kem.unifW; positivity) (Kem.unifW_sum _)
    (Kem.unifW (Msg × Rw)) (fun _ => by unfold Kem.unifW; positivity) (Kem.unifW_sum _) b lam u k R qs qA Td
    s1 s2 s3 s0 s4 s5 s6 sk s7 h.all_keys (fun v p out => (h.lists v p out).1) s8 (fun v p out => (h.lists v p out).2)
    h.monotone h.unwraps h.calls.1 h.calls.2.1 h.calls.2.2 s9 γ hγ ε η adv
    (fun v hv => by rw [← Kem.chance_eq]; exact h.correct v hv)
    (fun v hv => by rw [← Kem.chance_eq]; exact (hres v hv).1)
    (fun v hv => by
      simp only [← Kem.chance_eq, Kem.tests_weight, ← mul_sum]
      rw [← div_eq_inv_mul]; exact (hres v hv).2)
  have hl : (3 : ℝ) ≤ lam := by exact_mod_cast s6
  have hl' : (2 : ℝ) * kap + 1 ≤ len := by exact_mod_cast s0
  have hk : (lam : ℝ) ≤ kap := by exact_mod_cast sk
  have hc := Nat.ceil_lt_add_one (a := ((b : ℝ) + lam) / (len - kap - lam / 2 - 1))
    (div_nonneg (by positivity) (by linarith))
  refine le_trans (le_of_eq (sum_congr rfl fun v _ => by rw [Kem.slack]; ring)) (key.trans ?_)
  rw [div_eq_mul_inv (u : ℝ)]
  linarith

theorem calls_holds : ClaimCalls := by
  intro K Pb Rho Ct Sk Pub Rel Seed Msg Rw Wr _ _ _ _ _ _ _ _ _ Z b lam kap len u k R qs qA Td ε η γ adv h hγ hγk hw hs v hv
  obtain ⟨-, -, -, -, s4, -, s6, -, -, s8, -⟩ := h.sizes
  obtain ⟨-, -, n3, n4⟩ := h.nonempty
  have : Nonempty Rho := Fintype.card_pos_iff.1 (by rw [s4]; positivity)
  have hm : 1 ≤ ⌊(lam : ℝ) * k / γ⌋₊ := by
    refine Nat.le_floor ?_
    have : (3 : ℝ) ≤ lam := by exact_mod_cast s6
    have : (0 : ℝ) < k := by exact_mod_cast s8
    rw [le_div_iff₀ hγ]; push_cast; nlinarith
  have hv' := mem_Icc.1 hv
  exact ⟨hw v hv _ fun p rs l ct => Kem.sim_atMost _ _ _ (h.calls.2.2 _ _ _ _ _), Kem.mean_le fun cs => hs v hv _ fun p rs ct =>
    Z.observer_dep k Td qA R _ v (fun v p out => (h.lists v p out).2) h.calls.2.2 h.calls.2.1 hv'.2 (by omega) hm cs p rs ct⟩

theorem bits_holds : ClaimBits := by
  intro K Pb Rho Ct Sk Pub Rel Seed Msg Rw Wr _ _ _ _ _ _ _ _ _ Z b kap u k R qs qA Td ε η γ adv hZ h0 h1 hres hl
  have h := horizon_holds K Pb Rho Ct Sk Pub Rel Seed Msg Rw Wr Z b 256 kap 9242 u k R qs qA Td ε η γ adv hZ h0 h1 hres
  have hu : u ^ 2 ≤ 2 ^ 256 := hZ.sizes.2.2.2.2.2.2.2.2.1
  have h1 : (0.99 : ℝ) * R ≤ ∑ v ∈ Icc 1 R, (1 - adv v - Kem.slack 256 k qs Td ε η γ) := by
    have := card_nsmul_le_sum (Icc 1 R) (fun v => 1 - adv v - Kem.slack 256 k qs Td ε η γ) 0.99
      fun v hv => by linarith [hl v hv]
    simpa [mul_comm] using this
  have h2 : u ≤ 2 ^ 128 := by
    by_contra hc
    have := Nat.pow_lt_pow_left (not_le.1 hc) (n := 2) (by norm_num)
    rw [← pow_mul] at this
    omega
  have h3 : (u : ℝ) / 2 ^ 256 ≤ 1 / 1000 := by
    have : (u : ℝ) ≤ 2 ^ 128 := by exact_mod_cast h2
    rw [div_le_iff₀ (by positivity)]
    refine this.trans (by norm_num)
  have hR : (0 : ℝ) ≤ R := by positivity
  constructor <;> rintro rfl
  · have : (((9242 : ℕ) : ℝ) - (256 : ℕ) - (256 : ℕ) / 2 - 1) = 8857 := by norm_num
    rw [this] at h
    have h4 : (8768 : ℝ) * R ≤ b + 266 := by push_cast at h; linarith
    exact_mod_cast h4
  · have : (((9242 : ℕ) : ℝ) - (3823 : ℕ) - (256 : ℕ) / 2 - 1) = 5290 := by norm_num
    rw [this] at h
    have h4 : (5237 : ℝ) * R ≤ b + 262 := by push_cast at h; linarith
    exact_mod_cast h4

end LowerBounds.Timelock
