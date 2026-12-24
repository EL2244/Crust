import LowerBounds.Timelock.Proof.Kem.Link
import LowerBounds.Timelock.Proof.Kem.Numbers
import LowerBounds.Timelock.Statement.Observer
/-! The count, for programs that call key generation alone. -/

namespace LowerBounds.Timelock.Count

open Finset LowerBounds.Timelock.Views
open LowerBounds.Timelock.Kem (trunc)
open scoped Classical

variable {K Pb Θo Θs C Adv Rel : Type*} [Fintype K] [DecidableEq K] [Fintype Pb] [DecidableEq Pb] [Nonempty Pb]
  [Fintype Θo] [Fintype Θs] [Fintype C] [Fintype Adv]

def relUpTo (rel : ℕ → Θo × Θs → (K → Pb) → Rel) (v : ℕ) (θ : Θo × Θs) (Γ : K → Pb) : ℕ → Option Rel :=
  fun j => if j ≤ v then some (rel j θ Γ) else none


noncomputable def RecAdv (A : Θo → Adv → Tree K Pb (List Pb)) (Tr : ℕ → Θo → Adv → (ℕ → Option Rel) → C → Tree K Pb Bool)
    (R m v : ℕ) (θo : Θo) (p : Adv) (rs : ℕ → Option Rel) (cs : Fin (R + 1) → Fin m → C) (Γ : K → Pb) : Finset K :=
  (Tree.calls Γ (A θo p)).toFinset ∪
    (univ.filter fun j : Fin (R + 1) => 1 ≤ (j : ℕ) ∧ (j : ℕ) ≤ v - 1).biUnion fun j =>
      univ.biUnion fun i => (Tree.calls Γ (Tr j θo p (trunc j rs) (cs j i))).toFinset

theorem trunc_relUpTo (rel : ℕ → Θo × Θs → (K → Pb) → Rel) (j v : ℕ) (hj : j ≤ v) (θ : Θo × Θs) (Γ : K → Pb) :
    trunc j (relUpTo rel v θ Γ) = relUpTo rel j θ Γ := by
  funext i; unfold trunc relUpTo; split_ifs <;> first | rfl | omega

theorem count_views (A : Θo → Adv → Tree K Pb (List Pb)) (P : Θo × Θs → (K → Pb) → Adv)
    (rel : ℕ → Θo × Θs → (K → Pb) → Rel) (Tr : ℕ → Θo → Adv → (ℕ → Option Rel) → C → Tree K Pb Bool)
    (wθ : Θo × Θs → ℝ) (hθ0 : ∀ θ, 0 ≤ wθ θ) (hθ1 : ∑ θ, wθ θ = 1)
    (wc : C → ℝ) (hc0 : ∀ c, 0 ≤ wc c) (hc1 : ∑ c, wc c = 1)
    (b lam u : ℕ) {kap : ℕ} (hAdv : Fintype.card Adv ≤ 2 ^ b) (hK : Fintype.card K ≤ 2 ^ kap)
    {len : ℕ} (hPb : 2 ^ len ≤ Fintype.card Pb) (hlen : 2 * kap + 1 ≤ len) (hlam : 3 ≤ lam) (hkap : lam ≤ kap) (hu2 : u ^ 2 ≤ 2 ^ lam)
    (hu : ∀ θo p Γ, (Tree.run Γ (A θo p)).length ≤ u)
    (auth : ℕ → Θo → Adv → List Pb → Finset Pb → Prop)
    (hmono : ∀ v θo p out s t, s ⊆ t → auth v θo p out s → auth v θo p out t)
    (Lf : ℕ → Θo → Adv → List Pb → Finset Pb) (hL : ∀ v θo p out, Lf v θo p out ⊆ out.toFinset)
    (k : ℕ) (hk : 0 < k) (hLk : ∀ v θo p out, (Lf v θo p out).card ≤ k) (R : ℕ) (γ : ℝ) (hγ : 0 < γ)
    (ε η' : ℝ) (adv : ℕ → ℝ)
    (hε : ∀ v ∈ Finset.Icc 1 R, AvgI wθ (fun Γ θ => Pw wc (fun c =>
      Tree.run Γ (Tr v θ.1 (P θ Γ) (relUpTo rel v θ Γ) c) = false)) ≤ ε)
    (hη : ∀ v ∈ Finset.Icc 1 R, AvgI wθ (fun Γ θ => Pw wc (fun c =>
      Tree.run Γ (Tr v θ.1 (P θ Γ) (relUpTo rel v θ Γ) c) = true ∧
      ¬ auth v θ.1 (P θ Γ) (Tree.run Γ (A θ.1 (P θ Γ))) ((Tree.calls Γ (Tr v θ.1 (P θ Γ) (relUpTo rel v θ Γ) c)).toFinset.image Γ ∩
        Lf v θ.1 (P θ Γ) (Tree.run Γ (A θ.1 (P θ Γ)))))) ≤ η')
    (hB : ∀ v ∈ Finset.Icc 1 R, PrI (Wall wθ wc R ⌊(lam : ℝ) * k / γ⌋₊)
      (fun Γ ω => auth v ω.1.1 (P ω.1 Γ) (Tree.run Γ (A ω.1.1 (P ω.1 Γ)))
        ((RecAdv A Tr R ⌊(lam : ℝ) * k / γ⌋₊ v ω.1.1 (P ω.1 Γ) (relUpTo rel (v - 1) ω.1 Γ) ω.2 Γ).image Γ ∩
          Lf v ω.1.1 (P ω.1 Γ) (Tree.run Γ (A ω.1.1 (P ω.1 Γ))))) ≤ adv v) :
    ∑ v ∈ Finset.Icc 1 R, (1 - adv v - ε - η' - γ - k * Real.exp (-(lam : ℝ))) ≤
      (⌈((b : ℝ) + lam) / (len - kap - lam / 2 - 1)⌉₊ - 1) + u * ((2 : ℝ) ^ lam)⁻¹ := by
  set m := ⌊(lam : ℝ) * k / γ⌋₊ with hmdef
  obtain ⟨hr0, hr⟩ := ceil_ok b lam kap len (by omega) hkap hlen
  set r := ⌈((b : ℝ) + lam) / (len - kap - lam / 2 - 1)⌉₊
  have hl3 : (3 : ℝ) ≤ lam := by exact_mod_cast hlam
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  by_cases hγk : γ ≤ k
  · have hexp : (k : ℝ) * (1 - γ / k) ^ m ≤ k * Real.exp (-(lam : ℝ)) := by
      apply mul_le_mul_of_nonneg_left _ hk'.le
      refine floor_ok (γ / k) lam m (by positivity) ((div_le_one hk').2 hγk) hl3 ?_
      have h1 := Nat.lt_floor_add_one ((lam : ℝ) * k / γ)
      have e : (lam : ℝ) / (γ / k) = lam * k / γ := by field_simp
      rw [e]; linarith
    have key := count_trials (Θ := Θo × Θs) (fun θ => A θ.1) P wθ hθ0 hθ1 wc hc0 hc1 b lam u r hAdv hK hPb hlen hu2
      hr0 hr (fun θ => hu θ.1) (fun v Γ θ => auth v θ.1 (P θ Γ) (Tree.run Γ (A θ.1 (P θ Γ))))
      (fun v Γ θ => hmono v θ.1 (P θ Γ) _)
      (fun v Γ θ => Lf v θ.1 (P θ Γ) (Tree.run Γ (A θ.1 (P θ Γ)))) (fun v Γ θ => hL _ _ _ _) k hk
      (fun v Γ θ => hLk _ _ _ _) (fun v Γ θ c => (Tree.calls Γ (Tr v θ.1 (P θ Γ) (relUpTo rel v θ Γ) c)).toFinset)
      (fun v Γ θ c => Tree.run Γ (Tr v θ.1 (P θ Γ) (relUpTo rel v θ Γ) c) = true) R m γ hγ hγk hexp ε η' adv
      (fun v hv => by simpa using hε v hv) hη ?_
    · exact key
    · intro v hv
      refine le_of_eq_of_le ?_ (hB v hv)
      unfold PrI
      congr 1
      refine sum_congr rfl fun ω _ => ?_
      congr 1
      refine sum_congr rfl fun Γ _ => ?_
      have : RecT (fun θ => A θ.1) P (fun v Γ θ c => (Tree.calls Γ (Tr v θ.1 (P θ Γ) (relUpTo rel v θ Γ) c)).toFinset)
          R m (v - 1) Γ ω = RecAdv A Tr R m v ω.1.1 (P ω.1 Γ) (relUpTo rel (v - 1) ω.1 Γ) ω.2 Γ := by
        unfold RecT RecAdv
        congr 1
        refine biUnion_congr rfl fun j hj => ?_
        simp only [mem_filter, mem_univ, true_and] at hj
        rw [trunc_relUpTo rel j (v - 1) hj.2]
      dsimp only
      simp only [this]
  ·
    push Not at hγk
    have hI := Inj_pos (K := K) (Pb := Pb) (room hK hPb hlen)
    have hPr0 : ∀ E : (K → Pb) → (Θo × Θs) × (Fin (R + 1) → Fin m → C) → Prop, 0 ≤ PrI (Wall wθ wc R m) E := by
      intro E; unfold PrI; refine div_nonneg (sum_nonneg fun ω _ => mul_nonneg ?_ (sum_nonneg fun Γ _ => by positivity)) (by positivity)
      exact mul_nonneg (hθ0 _) (prod_nonneg fun j _ => Wm_nonneg wc hc0 m _)
    have hAv0 : ∀ f : (K → Pb) → Θo × Θs → ℝ, (∀ Γ θ, 0 ≤ f Γ θ) → 0 ≤ AvgI wθ f := fun f hf => by
      unfold AvgI; exact div_nonneg (sum_nonneg fun θ _ => mul_nonneg (hθ0 θ) (sum_nonneg fun Γ _ => hf Γ θ)) (by positivity)
    have hPw0 : ∀ E : C → Prop, 0 ≤ Pw wc E := fun E => sum_nonneg fun c _ => mul_nonneg (hc0 c) (by positivity)
    have hterm : ∀ v ∈ Finset.Icc 1 R, 1 - adv v - ε - η' - γ - k * Real.exp (-(lam : ℝ)) ≤ 0 := by
      intro v hv
      have h1 := (hAv0 _ fun Γ θ => hPw0 _).trans (hε v hv)
      have h2 := (hAv0 _ fun Γ θ => hPw0 _).trans (hη v hv)
      have h3 := (hPr0 _).trans (hB v hv)
      have h4 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have h5 := Real.exp_pos (-(lam : ℝ))
      nlinarith
    refine (sum_nonpos hterm).trans ?_
    have : (1 : ℝ) ≤ r := by exact_mod_cast hr0
    have : (0 : ℝ) ≤ u * ((2 : ℝ) ^ lam)⁻¹ := by positivity
    linarith

end LowerBounds.Timelock.Count
