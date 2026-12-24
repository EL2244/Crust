import RobustTools.Statement.Keys
import SeedEngine.Proof.PadsTable
import Common.Tools.Given
/-! Fixed answers from a hidden table against a host that draws its answers and marks fouls, and uniform images of additive maps. -/
noncomputable section
namespace RobustTools.Proof.Table
open Common Function Classical
open SeedEngine.Proof.Hidden
open scoped ENNReal
variable {Q α W L D Y : Type} {R : Q → Type}

/-- Translations of the table keep the test and move the value freely, as far as the map `ρ` reads it. -/
theorem shows_read [Fintype W] [AddGroup W] [Fintype D] [AddGroup D] {K : W → Prop} {φ : W → D} (ρ : D → Y)
    (h : ∀ δ, ∃ e, (∀ w, K (w + e) ↔ K w) ∧ ∀ w, ρ (φ (w + e)) = ρ (φ w + δ)) :
    Shows (unif W) K (fun w => ρ (φ w)) ((unif D).map ρ) := fun g => by
  choose d keeps moves using h
  have one (δ : D) : mean (unif W) (fun w => ind (K w) * g (ρ (φ w))) = mean (unif W) fun w => ind (K w) * g (ρ (φ w + δ)) := by
    rw [← mean_unif_equiv (Equiv.addRight (d δ))]
    simp only [Equiv.coe_addRight, keeps, moves]
  rw [← mean_const (unif D) (mean (unif W) fun w => ind (K w) * g (ρ (φ w))), mean_congr (unif D) fun δ _ => one δ, mean_comm,
    ← mean_mul_const, mean_map]
  refine mean_congr _ fun w _ => ?_
  rw [mean_mul]
  exact congrArg _ (mean_unif_equiv (Equiv.addLeft (φ w)) fun δ => g (ρ δ))

theorem shows_congr {μ : PMF W} {K : W → Prop} {φ φ' : W → Y} {ν : PMF Y} (h : Shows μ K φ ν) (e : ∀ w, K w → φ' w = φ w) :
    Shows μ K φ' ν := fun g => by
  rw [← h g]
  refine mean_congr _ fun w _ => ?_
  by_cases k : K w
  · rw [e w k]
  · simp [ind_neg k]

variable (μ : PMF W) (ans : W → (x : Q) → R x) (sim : (x : Q) → L → PMF (R x × L)) (K : L → W → Prop) (bad Good : L → Prop)
/-- What a call does on a good log: it fouls, or it shows a value with the simulated distribution, which the next log then holds. -/
def Step (x : Q) (s : L) : Prop := (∀ r ∈ (sim x s).support, bad r.2) ∨
  ∃ note : R x → L, Shows μ (K s) (fun w => (ans w x, note (ans w x))) (sim x s) ∧
    ∀ w, K s w → Good (note (ans w x)) ∧ ∀ w', K (note (ans w x)) w' ↔ K s w' ∧ ans w' x = ans w x

variable {μ ans sim K bad Good}
theorem run (stay : ∀ x s, bad s → ∀ r ∈ (sim x s).support, bad r.2) (step : ∀ x s, Good s → Step μ ans sim K bad Good x s)
    {F : α → ℝ≥0∞} (hF : ∀ a, F a ≤ 1) (p : Prog Q R α) {s : L} (hs : Good s) :
    mean μ (fun w => ind (K s w) * mean (fixed (ans w) p) F) ≤
      mean μ (fun w => ind (K s w)) * mean (lawWith sim p s) fun r => if bad r.2 then 1 else F r.1 := by
  induction p generalizing s with
  | ret a =>
    simp only [fixed, lawWith, mean_pure, mean_mul_const]
    gcongr
    split_ifs
    exacts [hF a, le_rfl]
  | draw p k ih =>
    simp only [fixed, lawWith, mean_bind]
    rw [← mean_mul p]
    refine le_trans (le_of_eq ?_) (mean_mono p fun b _ => ih b hs)
    rw [mean_comm]
    simp only [mean_mul]
  | ask x k ih =>
    simp only [fixed, lawWith, mean_bind]
    rcases step x s hs with h | ⟨note, h, next⟩
    · rw [← mean_mul_const]
      refine mean_mono _ fun w _ => ?_
      gcongr
      refine (mean_le_one _ hF).trans (le_mean _ fun r hr => le_mean _ fun y hy => ?_)
      rw [if_pos (lawWith_inv stay _ (h r hr) y hy)]
    · rw [← h, mean_fibres μ (ans · x) fun y w => ind (K s w) * mean (fixed (ans w) (k y)) F,
        mean_fibres μ (ans · x) fun y w => ind (K s w) * mean (lawWith sim (k y) (note y)) fun r => if bad r.2 then 1 else F r.1]
      refine ENNReal.tsum_le_tsum fun y => ?_
      simp only [← mul_assoc, ← ind_and, and_comm (b := K s _)]
      by_cases e : ∃ w, K s w ∧ ans w x = y
      · obtain ⟨w, kw, rfl⟩ := e
        simp only [← (next w kw).2, mean_mul_const]
        exact ih _ (next w kw).1
      · have z (w : W) : ind (K s w ∧ ans w x = y) = 0 := ind_neg fun c => e ⟨w, c⟩
        simp only [z, zero_mul, le_rfl]

/-- **A hidden table against a drawing host,** from a good first log that all tables pass. -/
theorem within (stay : ∀ x s, bad s → ∀ r ∈ (sim x s).support, bad r.2) (step : ∀ x s, Good s → Step μ ans sim K bad Good x s)
    {s₀ : L} (good : Good s₀) (first : ∀ w, K s₀ w) (p : Prog Q R α) :
    Within (μ.bind fun w => fixed (ans w) p) (lawWith sim p s₀) bad 0 := fun F hF => by
  simpa only [first, ind_true, one_mul, mean_const, mean_bind, add_zero] using run stay step hF p good

/-- With no error and no foul, the two results have one distribution. -/
theorem eq_of_fair {σ : Type} {p : PMF α} {q : PMF (α × σ)} {foul : σ → Prop} (h : Within p q foul 0) (fair : ∀ r ∈ q.support, ¬ foul r.2) :
    p = q.map Prod.fst := by
  have le (a : α) : p a ≤ q.map Prod.fst a := by
    rw [← mean_ind_eq, ← mean_ind_eq, mean_map]
    exact (h _ fun _ => ind_le_one _).trans (by rw [add_zero]; exact mean_mono _ fun r hr => (if_neg (fair r hr)).le)
  refine PMF.ext fun a => (le a).antisymm (not_lt.1 fun lt => ?_)
  have := ENNReal.tsum_lt_tsum (by rw [p.tsum_coe]; exact ENNReal.one_ne_top) le lt
  rw [p.tsum_coe, PMF.tsum_coe] at this
  exact lt_irrefl _ this

/-- An additive map sends the uniform distribution to the uniform one on its image. -/
theorem unif_map_hom [Fintype W] [AddGroup W] [Fintype D] [AddGroup D] (φ : W →+ D) {test : D → Prop}
    (h : ∀ d, test d ↔ ∃ w, φ w = d) : (unif W).map φ = given (unif D) test := by
  have pos : (unif D).toOuterMeasure {d | test d} ≠ 0 := event_ne_zero_iff.2 ⟨0, (h 0).2 ⟨0, map_zero φ⟩, by simp⟩
  have same (d : D) (hd : test d) : (unif W).map φ d = (unif W).map φ 0 := by
    obtain ⟨w, rfl⟩ := (h d).1 hd
    rw [← mean_ind_eq, ← mean_ind_eq, mean_map, mean_map, ← mean_unif_equiv (Equiv.addRight w)]
    simp
  have off (d : D) (hd : ¬ test d) : (unif W).map φ d = 0 := by
    rw [← mean_ind_eq, mean_map]
    exact nonpos_iff_eq_zero.1 (mean_le _ fun w _ => (ind_neg fun e => hd ((h d).2 ⟨w, e⟩)).le)
  have form (d : D) : (unif W).map φ d = ((unif W).map φ 0 * Fintype.card D) * if test d then unif D d else 0 := by
    split_ifs with c
    · rw [same d c, unif_apply, mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp), mul_one]
    · rw [off d c, mul_zero]
  have total : ((unif W).map φ 0 * Fintype.card D) * (unif D).toOuterMeasure {d | test d} = 1 := by
    rw [← ((unif W).map φ).tsum_coe, tsum_congr form, ENNReal.tsum_mul_left, PMF.toOuterMeasure_apply]
    simp [Set.indicator_apply]
  refine PMF.ext fun d => ?_
  rw [given_apply pos, form, mul_comm, ← ENNReal.eq_inv_of_mul_eq_one_left total]

end RobustTools.Proof.Table
