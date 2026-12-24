import Common.OracleGames.Proof.Law
/-! # Two lemmas on oracles that are drawn as they are asked

Running a program first leaves the law of a second that ignores its result. Each outcome of a program on a table drawn
as asked is an outcome on some full table that agrees with the drawn answers. -/
noncomputable section
namespace Common
open Classical Function
open scoped ENNReal
variable {Z Q α σ : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))

theorem tsum_lazyT_lazy {β : Type} (p : Prog Z V α) (q : Prog Z V β) (b : β) :
    ∀ T, ∑' r, lazyT ν p T r * lazy ν q r.2 b = lazy ν q T b := by
  induction p with
  | ret a =>
    intro T; rw [lazyT_ret]
    rw [tsum_eq_single (a, T) fun r hr => by simp [PMF.pure_apply, hr]]
    simp
  | draw s k ih =>
    intro T
    rw [lazyT_draw]
    simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, mul_assoc]
    rw [ENNReal.tsum_comm]
    simp only [ENNReal.tsum_mul_left, ih, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  | ask z k ih =>
    intro T
    cases e : T z with
    | some v => rw [lazyT_ask_some k e]; exact ih v T
    | none =>
      rw [lazyT_ask_none k e]
      simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, mul_assoc]
      rw [ENNReal.tsum_comm]
      simp only [ENNReal.tsum_mul_left, ih]
      rw [← PMF.bind_apply]
      exact congrArg (· b) (fill q e)

theorem lazyT_support (p : Prog Z V α) : ∀ T, ∀ r ∈ (lazyT ν p T).support, ∃ g : (z : Z) → V z, Agrees r.2 g ∧ r.1 ∈ (fixed g p).support := by
  induction p with
  | ret a =>
    intro T r hr
    rw [lazyT_ret, PMF.mem_support_pure_iff] at hr
    subst hr
    obtain ⟨g, hg⟩ := exists_agrees ν T
    exact ⟨g, hg, by simp [fixed]⟩
  | draw q k ih =>
    intro T r hr
    rw [lazyT_draw, PMF.mem_support_bind_iff] at hr
    obtain ⟨b, hb, hr⟩ := hr
    obtain ⟨g, hg, hm⟩ := ih b T r hr
    exact ⟨g, hg, by simp only [fixed, PMF.mem_support_bind_iff]; exact ⟨b, hb, hm⟩⟩
  | ask z k ih =>
    intro T r hr
    cases e : T z with
    | some v =>
      rw [lazyT_ask_some k e] at hr
      obtain ⟨g, hg, hm⟩ := ih v T r hr
      have : g z = v := by
        have ext := (grows (k v) T r hr)
        exact hg z v (ext z v e)
      exact ⟨g, hg, by simp only [fixed, this]; exact hm⟩
    | none =>
      rw [lazyT_ask_none k e, PMF.mem_support_bind_iff] at hr
      obtain ⟨v, -, hr⟩ := hr
      obtain ⟨g, hg, hm⟩ := ih v _ r hr
      have : g z = v := by
        have ext := grows (k v) _ r hr
        exact hg z v (ext z v (by simp))
      exact ⟨g, hg, by simp only [fixed, this]; exact hm⟩
end Common
