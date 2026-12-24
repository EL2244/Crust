import Mathlib
/-! Counting steps of Theorem 9: weak points in a forest, and the arithmetic of sampling. -/
set_option linter.deprecated false
open Finset
namespace ForkForestCounting
open Classical

section forest
variable {V : Type*} (A : Finset V) (par : V → Option V) (weak : V → Prop)

/-- v is strictly below u along designated parents -/
def Below (v u : V) : Prop := Relation.TransGen (fun a b => par a = some b) v u
/-- wanted weak nodes whose parent is strong, or that are a top -/
noncomputable def top : Finset V := A.filter fun v => weak v ∧ ∀ p, par v = some p → ¬ weak p
/-- wanted weak nodes with a weak parent -/
noncomputable def low : Finset V := A.filter fun v => weak v ∧ ∃ p, par v = some p ∧ weak p

variable {A par weak}

theorem walk_up (lvl : V → ℕ) (hcl : ∀ v ∈ A, ∀ p, par v = some p → p ∈ A)
    (hl : ∀ v ∈ A, ∀ p, par v = some p → lvl v < lvl p) (v : V) (hv : v ∈ A) (hw : weak v) :
    ∃ u ∈ top A par weak, v = u ∨ Below par v u := by
  obtain ⟨u, hu, hmax⟩ := exists_max_image
    (A.filter fun u => weak u ∧ (v = u ∨ Below par v u)) lvl ⟨v, by simp [hv, hw]⟩
  obtain ⟨huA, huw, hvu⟩ := mem_filter.1 hu
  refine ⟨u, mem_filter.2 ⟨huA, huw, fun p hp hpw => ?_⟩, hvu⟩
  have : Below par v p := by
    rcases hvu with rfl | h
    · exact .single hp
    · exact .tail h hp
  have := hmax p (mem_filter.2 ⟨hcl u huA p hp, hpw, Or.inr this⟩)
  have := hl u huA p hp
  omega

/-- Per run: weak nodes with weak parent <= N * (weak nodes with strong parent or top). -/
theorem low_le (lvl : V → ℕ) (hcl : ∀ v ∈ A, ∀ p, par v = some p → p ∈ A)
    (hl : ∀ v ∈ A, ∀ p, par v = some p → lvl v < lvl p) (N : ℕ)
    (hN : ∀ u ∈ A, (A.filter fun v => Below par v u).card ≤ N) :
    (low A par weak).card ≤ N * (top A par weak).card := by
  have : low A par weak ⊆ (top A par weak).biUnion fun u => A.filter fun v => Below par v u := by
    intro v hv
    obtain ⟨hA, hw, p, hp, hpw⟩ := mem_filter.1 hv
    obtain ⟨u, hu, h⟩ := walk_up lvl hcl hl v hA hw
    rcases h with rfl | h
    · exact absurd hpw ((mem_filter.1 hu).2.2 p hp)
    · exact mem_biUnion.2 ⟨u, hu, mem_filter.2 ⟨hA, h⟩⟩
  rw [mul_comm]
  exact (card_le_card this).trans
    (card_biUnion_le_card_mul _ _ _ fun u hu => hN u (mem_filter.1 hu).1)

theorem top_pos (lvl : V → ℕ) (hcl : ∀ v ∈ A, ∀ p, par v = some p → p ∈ A)
    (hl : ∀ v ∈ A, ∀ p, par v = some p → lvl v < lvl p) (h : ∃ v ∈ A, weak v) :
    1 ≤ (top A par weak).card := by
  obtain ⟨v, hv, hw⟩ := h
  obtain ⟨u, hu, -⟩ := walk_up lvl hcl hl v hv hw
  exact card_pos.2 ⟨u, hu⟩

theorem below_mem (hcl : ∀ v ∈ A, ∀ p, par v = some p → p ∈ A) {v u : V} (hv : v ∈ A)
    (h : Below par v u) : u ∈ A := by
  induction h with
  | single h => exact hcl _ hv _ h
  | tail _ h ih => exact hcl _ ih _ h

/-- Size rule: a checked size field >= 1 + sum over (designated) children bounds descendants. -/
theorem size_rule (lvl : V → ℕ) (hcl : ∀ v ∈ A, ∀ p, par v = some p → p ∈ A)
    (hl : ∀ v ∈ A, ∀ p, par v = some p → lvl v < lvl p) (size : V → ℕ)
    (hs : ∀ u ∈ A, 1 + ∑ c ∈ A.filter (fun c => par c = some u), size c ≤ size u) :
    ∀ u ∈ A, (A.filter fun v => Below par v u).card + 1 ≤ size u := by
  intro u
  induction h : lvl u using Nat.strong_induction_on generalizing u with
  | _ n ih =>
    intro hu
    have sub : (A.filter fun v => Below par v u) ⊆ (A.filter (fun c => par c = some u)).biUnion
        fun c => insert c (A.filter fun v => Below par v c) := by
      intro v hv
      obtain ⟨hA, hb⟩ := mem_filter.1 hv
      cases hb with
      | single h1 => exact mem_biUnion.2 ⟨v, mem_filter.2 ⟨hA, h1⟩, mem_insert_self _ _⟩
      | tail h1 h2 =>
        exact mem_biUnion.2 ⟨_, mem_filter.2 ⟨below_mem hcl hA h1, h2⟩,
          mem_insert_of_mem (mem_filter.2 ⟨hA, h1⟩)⟩
    have h1 := (card_le_card sub).trans card_biUnion_le
    have h2 : ∑ c ∈ A.filter (fun c => par c = some u),
        (insert c (A.filter fun v => Below par v c)).card
        ≤ ∑ c ∈ A.filter (fun c => par c = some u), size c := by
      refine sum_le_sum fun c hc => (card_insert_le _ _).trans ?_
      obtain ⟨hcA, hcp⟩ := mem_filter.1 hc
      exact ih _ (h ▸ hl c hcA u hcp) c rfl hcA
    have := hs u hu
    omega
end forest

/-- Weak point: each listed word agrees at conditional rate ≤ al/L0 and the list has ≤ L0 words,
so agreement with some listed word has mass ≤ al times the live mass. (pr = mass of continuations, S = live ones.) -/
theorem weak_true {Ω W : Type*} (S : Finset Ω) (pr : Ω → ℝ) (hpr : ∀ ω, 0 ≤ pr ω)
    (agree : W → Ω → Prop) (Lam : Finset W) (L0 al : ℝ) (hL0 : 0 < L0) (hal : 0 ≤ al)
    (hc : (Lam.card : ℝ) ≤ L0)
    (hw : ∀ w ∈ Lam, ∑ ω ∈ S.filter (agree w), pr ω ≤ al / L0 * ∑ ω ∈ S, pr ω) :
    ∑ ω ∈ S.filter (fun ω => ∃ w ∈ Lam, agree w ω), pr ω ≤ al * ∑ ω ∈ S, pr ω := by
  have hP : 0 ≤ ∑ ω ∈ S, pr ω := sum_nonneg fun ω _ => hpr ω
  calc _ ≤ ∑ w ∈ Lam, ∑ ω ∈ S.filter (agree w), pr ω := by
        simp only [sum_filter]
        rw [sum_comm]
        refine sum_le_sum fun ω _ => ?_
        have nn : ∀ w ∈ Lam, 0 ≤ if agree w ω then pr ω else 0 := fun w _ => by
          split_ifs <;> simp [hpr]
        split_ifs with h
        · obtain ⟨w, hw, ha⟩ := h
          simpa [ha] using single_le_sum nn hw
        · exact sum_nonneg nn
    _ ≤ ∑ _w ∈ Lam, al / L0 * ∑ ω ∈ S, pr ω := sum_le_sum hw
    _ = Lam.card * (al / L0 * ∑ ω ∈ S, pr ω) := by simp
    _ ≤ L0 * (al / L0 * ∑ ω ∈ S, pr ω) := by gcongr
    _ = _ := by field_simp

/-- One weak fork point. -/
theorem stepFork (mu eta al p0 P Pp Pm tr gam bet : ℝ) (hmu0 : 0 ≤ mu) (hmu : mu ≤ 1)
    (he0 : 0 ≤ eta) (he : eta ≤ 1)
    (hal : 0 ≤ al) (hp0 : 0 ≤ p0) (hPp : 0 ≤ Pp) (hPm : 0 ≤ Pm) (hg : 0 ≤ gam) (hb : 0 ≤ bet)
    (h2 : (1 - mu) * P - gam - bet ≤ tr) (hP : (1 - eta) * Pp ≤ P)
    (hweak : Pp + Pm < p0 ∨ tr ≤ al * (Pp + Pm)) :
    (1 - mu) * (1 - eta) * Pp ≤ al * (Pp + Pm) + gam + bet + p0 := by
  rcases hweak with h | h
  · have h1 : (1 - mu) * (1 - eta) ≤ 1 := by nlinarith [mul_nonneg hmu0 (sub_nonneg.2 he)]
    have := mul_le_mul_of_nonneg_right h1 hPp
    have := mul_nonneg hal (add_nonneg hPp hPm)
    linarith
  · have := mul_le_mul_of_nonneg_left hP (sub_nonneg.2 hmu)
    nlinarith

/-- The two counting steps together. Runs ω have mass pr, a wanted forest (A ω, par ω) of inner first fork
points; weak is a fixed predicate. S = weak fork points, reach s = probability that s is reached,
Pp, Pm the conditional masses; hp, hm are the linearity-of-expectation identities. -/
theorem stepCount {Ω V : Type*} [Fintype Ω] (pr : Ω → ℝ) (hpr : ∀ ω, 0 ≤ pr ω)
    (A : Ω → Finset V) (par : Ω → V → Option V) (weak : V → Prop) (lvl : V → ℕ) (N : ℕ)
    (hcl : ∀ ω, ∀ v ∈ A ω, ∀ p, par ω v = some p → p ∈ A ω)
    (hl : ∀ ω, ∀ v ∈ A ω, ∀ p, par ω v = some p → lvl v < lvl p)
    (hN : ∀ ω, ∀ u ∈ A ω, ((A ω).filter fun v => Below (par ω) v u).card ≤ N)
    (S : Finset V) (hS : ∀ ω, ∀ v ∈ A ω, weak v → v ∈ S)
    (reach Pp Pm err : V → ℝ) (hr : ∀ s, 0 ≤ reach s) (th al : ℝ) (hal : 0 ≤ al)
    (hp : ∀ s ∈ S, reach s * Pp s = ∑ ω with s ∈ top (A ω) (par ω) weak, pr ω)
    (hm : ∀ s ∈ S, reach s * Pm s = ∑ ω with s ∈ low (A ω) (par ω) weak, pr ω)
    (h3 : ∀ s ∈ S, th * Pp s ≤ al * (Pp s + Pm s) + err s)
    (hc : 0 < th - al * (N + 1)) :
    ∑ ω with (∃ v ∈ A ω, weak v), pr ω ≤ (∑ s ∈ S, reach s * err s) / (th - al * (N + 1)) := by
  have swap : ∀ B : Ω → Finset V, (∀ ω, B ω ⊆ S) →
      ∑ s ∈ S, ∑ ω with s ∈ B ω, pr ω = ∑ ω, pr ω * (B ω).card := by
    intro B hB
    simp only [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.2 (hB ω)]
    simp [mul_comm]
  set Om := ∑ ω, pr ω * ((top (A ω) (par ω) weak).card : ℝ) with hOm
  have e1 : ∑ s ∈ S, reach s * Pp s = Om := by
    rw [sum_congr rfl hp]
    exact swap _ fun ω v hv => hS ω v (mem_filter.1 hv).1 (mem_filter.1 hv).2.1
  have e2 : ∑ s ∈ S, reach s * Pm s ≤ N * Om := by
    rw [sum_congr rfl hm,
      swap (fun ω => low (A ω) (par ω) weak)
        fun ω v hv => hS ω v (mem_filter.1 hv).1 (mem_filter.1 hv).2.1, hOm, mul_sum]
    refine sum_le_sum fun ω _ => ?_
    have : ((low (A ω) (par ω) weak).card : ℝ) ≤ N * (top (A ω) (par ω) weak).card := by
      exact_mod_cast low_le lvl (hcl ω) (hl ω) N (hN ω)
    nlinarith [hpr ω]
  have e3 : th * ∑ s ∈ S, reach s * Pp s ≤
      al * (∑ s ∈ S, reach s * Pp s + ∑ s ∈ S, reach s * Pm s) + ∑ s ∈ S, reach s * err s := by
    rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun s hs => ?_
    nlinarith [mul_le_mul_of_nonneg_left (h3 s hs) (hr s)]
  have e4 : ∑ ω with (∃ v ∈ A ω, weak v), pr ω ≤ Om := by
    rw [sum_filter]
    refine sum_le_sum fun ω _ => ?_
    split_ifs with h
    · have : (1 : ℝ) ≤ (top (A ω) (par ω) weak).card := by
        exact_mod_cast top_pos lvl (hcl ω) (hl ω) h
      nlinarith [hpr ω]
    · exact mul_nonneg (hpr ω) (by positivity)
  refine e4.trans ?_
  rw [le_div_iff₀ hc]
  rw [e1] at e3
  nlinarith [mul_le_mul_of_nonneg_left e2 hal]

/-- Arithmetic of the sampling step with al' = al/L0, n = 8k(L0/al)^2, p0 = 4 n L0/(al |F|). -/
theorem stepSample (k al L0 Fc P n : ℝ) (hk : 0 < k) (hal : 0 < al) (hL : 0 < L0) (hF : 0 < Fc)
    (hn : n = 8 * k * (L0 / al) ^ 2) (hP : 4 * n * L0 / (al * Fc) ≤ P) :
    Real.sqrt (2 * k * n) = al / L0 * n / 2 ∧
    3 * (al / L0) / 4 ≤ al / L0 - n / (Fc * P) ∧
    (1 / 3) ^ 2 * (3 * (al / L0) / 4 * n) / 2 = k * L0 / (3 * al) ∧
    (1 - 1 / 3) * (3 * (al / L0) / 4 * n) = al / L0 * n / 2 := by
  have hn0 : 0 < n := by rw [hn]; positivity
  have hP0 : 0 < P := lt_of_lt_of_le (by positivity) hP
  refine ⟨?_, ?_, ?_, by ring⟩
  · rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), hn]; field_simp; ring
  · have : n / (Fc * P) ≤ al / L0 / 4 := by
      rw [div_le_iff₀ (by positivity)] at hP
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  · rw [hn]; field_simp; ring
end ForkForestCounting
#print axioms ForkForestCounting.size_rule
#print axioms ForkForestCounting.weak_true
#print axioms ForkForestCounting.stepFork
#print axioms ForkForestCounting.stepCount
#print axioms ForkForestCounting.stepSample
