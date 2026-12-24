import Ml87.Glaze.Moulin.Proof.Engine.HintStep
-- A copy of `Moulin.Proof.Engine.HintTop`, cut to what is used here, with no constant changed.
open Common Common.Coin Common.Subgaussian Moulin.Base
noncomputable section
namespace Moulin.Engine.Hint
open Classical Finset
open scoped ENNReal
open _root_.Common (gauss)
variable {G : Setup} {α σ ι : Type} [Fintype ι] {d : ι → ℕ} (h : Network G σ) (g : α → σ → ℝ≥0∞) (s : σ)
  {a : ℕ} {μ : List ℝ} {m : ℕ} {p : (ι → O) → Coin.Prog (Asked G ι) Asked.Reply (Option α)}

def seen (a : ℕ) (μ : List ℝ) (p : (ι → O) → Coin.Prog (Asked G ι) Asked.Reply (Option α)) (z : Coord d → ℤ)
    (χ : Fin μ.length → Coord d → ℝ) : ℝ≥0∞ := paid h g (fun j => fromReal d a μ (nth χ j) j) (p (build z)) s
def blur (d : ι → ℕ) (a : ℕ) (μ : List ℝ) : PMF (Fin μ.length → Coord d → ℝ) :=
  Subgaussian.pi fun j => Subgaussian.pi fun _ => fine (a / √μ[j])
def hinted (a : ℕ) (μ : List ℝ) (x : Coord d → ℤ) : PMF (Fin μ.length → Coord d → ℝ) :=
  (blur d a μ).map fun y j k => y j k + x k

theorem seen_reals (hp : ∀ x, Proper d a μ (p x) [] m) (x z : Coord d → ℤ) (y : Fin μ.length → Coord d → ℝ) :
    paid h g (fun j => fromReal d a μ (reals x y j) j) (p (build z)) s = seen h g s a μ p z fun j k => y j k + x k := by
  refine paid_congr h g (hp _) (fun j hj _ => ?_) s
  congr 1
  funext k
  simp [reals, nth, hj, add_comm]
theorem paid_late_eq (hp : ∀ x, Proper d a μ (p x) [] m) (x : Coord d → ℤ) :
    paid h g (late a μ x) (p (build x)) s = mean (hinted a μ x) (seen h g s a μ p x) := by
  rw [paid_late h g (fun j : Fin μ.length => Subgaussian.pi fun _ : Coord d => fine (a / √μ[j]))
    (fun b => fromReal d a μ ((fun k => (x k : ℝ)) + b)) _ (fun j l m d' f => by simp [late]) (hp _), hinted, Base.mean_map]
  exact congrArg _ (funext fun y => seen_reals h g s hp x x y)
theorem posterior_list {l : ℝ} (hl : 0 < l) (ha : 0 < a) (hμ : ∀ x ∈ μ, 0 < x) (χ : Fin μ.length → Coord d → ℝ) :
    let v := ((a / l) ^ 2 + μ.sum)⁻¹
    ∃ K, ∀ x : Coord d → ℤ, Subgaussian.pi (fun _ => gauss l 0) x * hinted a μ x χ =
      K * Subgaussian.pi (fun k => gauss (a * √v) (v * ∑ j : Fin μ.length, μ[j] * χ j k)) x := by
  choose K hK using fun k => posterior hl (a := a) (by exact_mod_cast ha) (fun j : Fin μ.length => μ[j])
    (fun j => hμ _ (by simp)) fun j => χ j k
  refine ⟨∏ k, K k, fun x => ?_⟩
  have h1 : hinted a μ x χ = blur d a μ fun j k => χ j k - x k :=
    map_equiv_apply _ (Equiv.addRight fun _ k => (x k : ℝ)) χ
  simp only [h1, blur, pi_apply]
  rw [prod_comm, ← prod_mul_distrib, ← prod_mul_distrib]
  simp only [Fin.getElem_fin, Fin.sum_univ_getElem] at hK ⊢
  exact prod_congr rfl fun k _ => hK k (x k)

theorem hints : Hints := by
  intro G ι α _ d a l μ m p _ ha hl0 hl hlen hμ v hv _ hp c one two
  have hμ' : ∀ x ∈ μ, 0 < x ∧ x ≤ 1 := fun x hx => ⟨lt_of_lt_of_le (by positivity) (hμ x hx).1, (hμ x hx).2⟩
  set n := Fintype.card (Coord d)
  have h8 : 1 ≤ spreadOf 8 := one_le_spreadOf (by norm_num)
  have h2 : 1 ≤ spreadOf 2.5 * spreadOf 8 := one_le_mul_of_one_le_of_one_le (one_le_spreadOf (by norm_num)) h8
  have h3 := one_le_perCoefficient hv
  let c1 := ENNReal.ofReal (spreadOf 2.5 * spreadOf 8) ^ m * ENNReal.ofReal (spreadOf 8 ^ n) ^ μ.length
  let c2 := ENNReal.ofReal (perCoefficient v) ^ n
  have hc : c1 * c2 ≤ c := by
    refine le_of_eq_of_le ?_ (ENNReal.ofReal_le_ofReal (loss_le n m hlen hv))
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity : 0 ≤ perCoefficient v)]
  have main (σ : Type) (h : Network G σ) (s : σ) (g : α → σ → ℝ≥0∞) :
      worth true h one s g ≤ c1 * c2 * worth true h two s g ∧ worth true h two s g ≤ c1 * c2 * worth true h one s g := by
    let P := Subgaussian.pi fun _ : Coord d => gauss l.aim.1 0
    let centre (χ : Fin μ.length → Coord d → ℝ) (k : Coord d) := v * ∑ j : Fin μ.length, μ[j] * χ j k
    have e1 : worth true h one s g = mean P fun x => paid h g (masked (build x)) (p (build x)) s := by
      refine (worth_lift (gives_list d l) _ h s g).trans ?_
      rw [Base.mean_map, hl0]
      simp only [worth_on]
      rfl
    have e2 : worth true h two s g = mean P fun x => mean (hinted a μ x) fun χ =>
        mean (Subgaussian.pi fun k => split a v (centre χ k)) fun z => seen h g s a μ p z χ := by
      rw [worth_hidden a l μ (fun H x => hintsFrom H (p x)) (fun _ _ => rfl), hl0]
      simp only [worth_from, hinted, Base.mean_map, seen_reals h g s hp]
      congr 1
      funext x
      congr 1
      funext y
      congr 2
      funext k
      simp [centre, reals, nth, add_comm, v]
    have e3 : (mean P fun x => paid h g (late a μ x) (p (build x)) s) = mean P fun x => mean (hinted a μ x) fun χ =>
        mean (Subgaussian.pi fun k => gauss (a * √v) (centre χ k)) fun z => seen h g s a μ p z χ := by
      simp only [paid_late_eq h g s hp]
      exact mean_again _ _ _ (posterior_list hl ha fun x hx => (hμ' x hx).1) _
    have o1 : 1 ≤ ENNReal.ofReal (spreadOf 2.5 * spreadOf 8) := ENNReal.one_le_ofReal.2 h2
    have o2 : 1 ≤ ENNReal.ofReal (spreadOf 8 ^ n) := ENNReal.one_le_ofReal.2 (one_le_pow₀ h8)
    have s1 (x : Coord d → ℤ) := paid_le h g o1 o2 (fun j l m d' f hf => (late_close ha hμ' x j l m d' f hf).1)
      (hp (build x)) s
    have s2 (x : Coord d → ℤ) := paid_le h g o1 o2 (fun j l m d' f hf => (late_close ha hμ' x j l m d' f hf).2)
      (hp (build x)) s
    simp only [List.toFinset_nil, sdiff_empty, card_range] at s1 s2
    have s3 (χ : Fin μ.length → Coord d → ℝ) := Close.pi fun k => split_close ha hv (centre χ k)
    rw [e1, e2]
    constructor
    · refine (Base.mean_mono _ fun x _ => s2 x).trans ?_
      rw [Base.mean_mul, e3, mul_assoc c1, ← Base.mean_mul _ c2]
      refine mul_le_mul_right (Base.mean_mono _ fun x _ => ?_) _
      rw [← Base.mean_mul]
      exact Base.mean_mono _ fun χ _ => (s3 χ).2.mean _
    · calc _ ≤ c2 * mean P fun x => paid h g (late a μ x) (p (build x)) s := by
            rw [e3, ← Base.mean_mul]
            refine Base.mean_mono _ fun x _ => ?_
            rw [← Base.mean_mul]
            exact Base.mean_mono _ fun χ _ => (s3 χ).1.mean _
        _ ≤ _ := by
            rw [mul_comm c1, mul_assoc, ← Base.mean_mul _ c1]
            exact mul_le_mul_right (Base.mean_mono _ fun x _ => s1 x) _
  exact ⟨fun σ h s g _ => ((main σ h s g).1.trans (mul_le_mul_left hc _)).trans_eq (add_zero _).symm,
    fun σ h s g _ => ((main σ h s g).2.trans (mul_le_mul_left hc _)).trans_eq (add_zero _).symm⟩
end Moulin.Engine.Hint
