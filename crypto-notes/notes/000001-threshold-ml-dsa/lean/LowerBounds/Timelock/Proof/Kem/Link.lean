import LowerBounds.Timelock.Proof.Kem.Telescope
import LowerBounds.Timelock.Proof.Kem.Views2
/-! From trials to recorded keys. -/

namespace LowerBounds.Timelock.Count
open Finset LowerBounds.Timelock.Views
open scoped Classical

theorem marg {J D : Type*} [Fintype J] [DecidableEq J] [Fintype D] (W : D → ℝ) (hW : ∑ d, W d = 1) (j0 : J)
    (g : D → ℝ) : ∑ cs : J → D, (∏ j, W (cs j)) * g (cs j0) = ∑ d, W d * g d := by
  have h := prod_univ_sum (fun _ : J => (univ : Finset D)) (fun j d => W d * (if j = j0 then g d else 1))
  rw [Fintype.piFinset_univ] at h
  have hl : ∏ j : J, ∑ d, W d * (if j = j0 then g d else 1) = ∑ d, W d * g d := by
    rw [← Finset.mul_prod_erase univ _ (mem_univ j0), prod_eq_one, mul_one]
    · simp
    · intro j hj
      have : j ≠ j0 := (mem_erase.1 hj).1
      simp [this, hW]
  rw [← hl, h]
  refine sum_congr rfl fun cs _ => ?_
  rw [prod_mul_distrib]; simp

variable {K Pb Θ C Adv : Type*} [Fintype K] [DecidableEq K] [Fintype Pb] [DecidableEq Pb] [Nonempty Pb]
  [Fintype Θ] [Fintype C] [Fintype Adv]

noncomputable def AvgI (wθ : Θ → ℝ) (f : (K → Pb) → Θ → ℝ) : ℝ :=
  (∑ θ, wθ θ * ∑ Γ ∈ Inj K Pb, f Γ θ) / (Inj K Pb).card

noncomputable def RecT (A : Θ → Adv → Tree K Pb (List Pb)) (P : Θ → (K → Pb) → Adv)
    (Touch : ℕ → (K → Pb) → Θ → C → Finset K) (R m v : ℕ) (Γ : K → Pb)
    (ω : Θ × (Fin (R + 1) → Fin m → C)) : Finset K :=
  (Tree.calls Γ (A ω.1 (P ω.1 Γ))).toFinset ∪
    (univ.filter fun j : Fin (R + 1) => 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ v).biUnion fun j =>
      univ.biUnion fun i => Touch j Γ ω.1 (ω.2 j i)

noncomputable def Wall (wθ : Θ → ℝ) (wc : C → ℝ) (R m : ℕ) (ω : Θ × (Fin (R + 1) → Fin m → C)) : ℝ :=
  wθ ω.1 * ∏ j, Wm wc m (ω.2 j)

theorem count_trials (A : Θ → Adv → Tree K Pb (List Pb)) (P : Θ → (K → Pb) → Adv)
    (wθ : Θ → ℝ) (hθ0 : ∀ θ, 0 ≤ wθ θ) (hθ1 : ∑ θ, wθ θ = 1) (wc : C → ℝ) (hc0 : ∀ c, 0 ≤ wc c) (hc1 : ∑ c, wc c = 1)
    (b lam u r : ℕ) {kap : ℕ} (hAdv : Fintype.card Adv ≤ 2 ^ b) (hK : Fintype.card K ≤ 2 ^ kap)
    {len : ℕ} (hPb : 2 ^ len ≤ Fintype.card Pb) (hlen : 2 * kap + 1 ≤ len) (hu2 : u ^ 2 ≤ 2 ^ lam) (hr0 : 1 ≤ r)
    (hr : 2 * (b + lam) + 2 * r + 2 * (kap * r) + lam * r ≤ 2 * (len * r)) (hu : ∀ θ p Γ, (Tree.run Γ (A θ p)).length ≤ u)
    (auth : ℕ → (K → Pb) → Θ → Finset Pb → Prop) (hmono : ∀ v Γ θ s t, s ⊆ t → auth v Γ θ s → auth v Γ θ t)
    (L : ℕ → (K → Pb) → Θ → Finset Pb) (hL : ∀ v Γ θ, L v Γ θ ⊆ (Tree.run Γ (A θ (P θ Γ))).toFinset)
    (k : ℕ) (hk : 0 < k) (hLk : ∀ v Γ θ, (L v Γ θ).card ≤ k)
    (Touch : ℕ → (K → Pb) → Θ → C → Finset K) (succ : ℕ → (K → Pb) → Θ → C → Prop)
    (R m : ℕ) (γ : ℝ) (hγ : 0 < γ) (hγk : γ ≤ k) (hexp : (k : ℝ) * (1 - γ / k) ^ m ≤ k * Real.exp (-(lam : ℝ)))
    (ε η : ℝ) (adv : ℕ → ℝ)
    (hε : ∀ v ∈ Finset.Icc 1 R, AvgI wθ (fun Γ θ => Pw wc (fun c => ¬ succ v Γ θ c)) ≤ ε)
    (hη : ∀ v ∈ Finset.Icc 1 R, AvgI wθ (fun Γ θ => Pw wc (fun c => succ v Γ θ c ∧
      ¬ auth v Γ θ ((Touch v Γ θ c).image Γ ∩ L v Γ θ))) ≤ η)
    (hB : ∀ v ∈ Finset.Icc 1 R, PrI (Wall wθ wc R m)
      (fun Γ ω => auth v Γ ω.1 ((RecT A P Touch R m (v - 1) Γ ω).image Γ ∩ L v Γ ω.1)) ≤ adv v) :
    ∑ v ∈ Finset.Icc 1 R, (1 - adv v - ε - η - γ - k * Real.exp (-(lam : ℝ))) ≤ (r - 1) + u * ((2 : ℝ) ^ lam)⁻¹ := by
  have hKN : 2 * Fintype.card K ^ 2 ≤ Fintype.card Pb := room hK hPb hlen
  have hIpos : 0 < (Inj K Pb).card := by
    have h2 := half (Fintype.card Pb) (Fintype.card K) Fintype.card_pos hKN
    rw [← card_Inj] at h2
    have : 0 < Fintype.card Pb ^ Fintype.card K := pow_pos Fintype.card_pos _
    omega
  have hI : (0 : ℝ) < (Inj K Pb).card := by exact_mod_cast hIpos
  have hW0 := Wm_nonneg wc hc0 m
  have hW1 := Wm_sum wc hc1 m
  have hprod1 : ∑ cs : Fin (R + 1) → Fin m → C, ∏ j, Wm wc m (cs j) = 1 := by
    have := marg (J := Fin (R + 1)) (Wm wc m) hW1 0 (fun _ => 1)
    simpa [hW1] using this
  have hw0 : ∀ ω, 0 ≤ Wall wθ wc R m ω := fun ω => mul_nonneg (hθ0 _) (prod_nonneg fun j _ => hW0 _)
  have hw1 : ∑ ω, Wall wθ wc R m ω = 1 := by
    rw [Fintype.sum_prod_type]; simp only [Wall, ← mul_sum, hprod1, mul_one, hθ1]
  have key := count_records (Ω := Θ × (Fin (R + 1) → Fin m → C)) (fun ω => A ω.1) (fun ω => P ω.1) (Wall wθ wc R m) hw0 hw1
    b lam u r hAdv hK hPb hlen hu2 hr0 hr (fun ω => hu ω.1) (fun v Γ ω => auth v Γ ω.1) (fun v Γ ω => hmono v Γ ω.1)
    (RecT A P Touch R m) ?_ ?_ (fun v Γ ω => L v Γ ω.1) (fun v Γ ω => hL v Γ ω.1) R
    (fun _ => 1 - ε - η - γ - k * Real.exp (-(lam : ℝ))) adv ?_ hB
  · refine le_of_eq_of_le (sum_congr rfl fun v _ => by ring) key
  · intro Γ ω v v' h
    refine union_subset_union_right (biUnion_subset_biUnion_of_subset_left _ fun j hj => ?_)
    simp only [mem_filter, mem_univ, true_and] at hj ⊢; omega
  · intro Γ ω
    have : (univ.filter fun j : Fin (R + 1) => 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ 0) = ∅ := by
      ext j; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]; omega
    simp only [RecT, this, biUnion_empty, union_empty]
  · intro v hv
    have hv' := mem_Icc.1 hv
    set j0 : Fin (R + 1) := ⟨v, by omega⟩ with hj0
    set Sg : (K → Pb) → Θ → C → Finset Pb := fun Γ θ c => (Touch v Γ θ c).image Γ ∩ L v Γ θ with hSg
    set g : (K → Pb) → Θ → (Fin m → C) → ℝ := fun Γ θ d =>
      if auth v Γ θ ((univ : Finset (Fin m)).biUnion fun i => Sg Γ θ (d i)) then 1 else 0 with hg
    have hstate : ∀ Γ θ, 1 - Pw wc (fun c => ¬ succ v Γ θ c) -
        Pw wc (fun c => succ v Γ θ c ∧ ¬ auth v Γ θ (Sg Γ θ c)) - γ - k * Real.exp (-(lam : ℝ)) ≤
        ∑ d, Wm wc m d * g Γ θ d := by
      intro Γ θ
      have := round_bound wc hc0 hc1 (Sg Γ θ) (L v Γ θ) (fun c => inter_subset_right) γ hγ.le k hk hγk (hLk v Γ θ)
        (auth v Γ θ) (hmono v Γ θ) (succ v Γ θ) _ _ le_rfl le_rfl m
      have e : Pw (Wm wc m) (fun ωs => auth v Γ θ ((univ : Finset (Fin m)).biUnion fun i => Sg Γ θ (ωs i))) =
          ∑ d, Wm wc m d * g Γ θ d := by unfold Pw; simp only [hg]
      linarith
    have hpt : ∀ Γ θ (cs : Fin (R + 1) → Fin m → C), g Γ θ (cs j0) ≤
        (if auth v Γ θ ((RecT A P Touch R m v Γ (θ, cs)).image Γ ∩ L v Γ θ) then (1 : ℝ) else 0) := by
      intro Γ θ cs
      simp only [hg]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2; refine hmono v Γ θ _ _ (fun y hy => ?_) h1
        obtain ⟨i, -, hi⟩ := mem_biUnion.1 hy
        obtain ⟨hi1, hi2⟩ := mem_inter.1 hi
        obtain ⟨x, hx, hxe⟩ := mem_image.1 hi1
        refine mem_inter.2 ⟨mem_image.2 ⟨x, mem_union_right _ (mem_biUnion.2 ⟨j0, ?_, mem_biUnion.2 ⟨i, mem_univ _, hx⟩⟩), hxe⟩, hi2⟩
        simp only [mem_filter, mem_univ, true_and, hj0]; omega
      · norm_num
      · exact le_rfl
    have hε' := hε v hv
    have hη' := hη v hv
    unfold AvgI at hε' hη'
    rw [div_le_iff₀ hI] at hε' hη'
    unfold PrI
    rw [le_div_iff₀ hI, Fintype.sum_prod_type]
    have hθ : ∀ θ, wθ θ * ∑ Γ ∈ Inj K Pb, (1 - Pw wc (fun c => ¬ succ v Γ θ c) -
        Pw wc (fun c => succ v Γ θ c ∧ ¬ auth v Γ θ (Sg Γ θ c)) - γ - k * Real.exp (-(lam : ℝ))) ≤
        ∑ cs : Fin (R + 1) → Fin m → C, Wall wθ wc R m (θ, cs) * ∑ Γ ∈ Inj K Pb,
          (if auth v Γ θ ((RecT A P Touch R m v Γ (θ, cs)).image Γ ∩ L v Γ θ) then (1 : ℝ) else 0) := by
      intro θ
      simp only [Wall, mul_assoc]
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (hθ0 θ)
      calc _ ≤ ∑ Γ ∈ Inj K Pb, ∑ d, Wm wc m d * g Γ θ d := sum_le_sum fun Γ _ => hstate Γ θ
        _ = ∑ d, Wm wc m d * ∑ Γ ∈ Inj K Pb, g Γ θ d := by rw [sum_comm]; simp only [mul_sum]
        _ = ∑ cs : Fin (R + 1) → Fin m → C, (∏ j, Wm wc m (cs j)) * ∑ Γ ∈ Inj K Pb, g Γ θ (cs j0) :=
            (marg (Wm wc m) hW1 j0 (fun d => ∑ Γ ∈ Inj K Pb, g Γ θ d)).symm
        _ ≤ _ := sum_le_sum fun cs _ => mul_le_mul_of_nonneg_left (sum_le_sum fun Γ _ => hpt Γ θ cs)
            (prod_nonneg fun j _ => hW0 _)
    refine le_trans ?_ (sum_le_sum fun θ _ => hθ θ)
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_sub, mul_one]
    rw [← sum_mul, ← sum_mul, ← sum_mul, hθ1]
    nlinarith

end LowerBounds.Timelock.Count
