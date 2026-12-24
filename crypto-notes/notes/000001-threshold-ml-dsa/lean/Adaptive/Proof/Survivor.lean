import Adaptive.Statement.Survivor

namespace Adaptive.Survivor

open Finset

variable {Ω Sess Run : Type} (G : Game Ω Sess Run)

theorem agree (V : Trace Sess → Prop) (ρ ρ' : Rule Sess)
    (hV : ∀ tr e, V (tr ++ [e]) → V tr)
    (hρ : ∀ tr s x, V (tr ++ [(s, x)]) → ρ tr s = ρ' tr s) (ω : Ω) (k : ℕ)
    (h : V (G.trace ρ ω k)) : G.trace ρ' ω k = G.trace ρ ω k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Game.trace] at h ⊢
    cases hn : G.next ω (G.trace ρ ω k) with
    | none =>
      rw [hn] at h
      rw [ih h, hn]
    | some s =>
      rw [hn] at h
      rw [ih (hV _ _ h), hn]
      simp only [hρ _ _ _ h]

theorem event_iff (V : Trace Sess → Prop) (ρ ρ' : Rule Sess)
    (hV : ∀ tr e, V (tr ++ [e]) → V tr)
    (hρ : ∀ tr s x, V (tr ++ [(s, x)]) → ρ tr s = ρ' tr s) (E : Trace Sess → Prop)
    (hE : ∀ tr, E tr → V tr) (ω : Ω) (k : ℕ) :
    E (G.trace ρ ω k) ↔ E (G.trace ρ' ω k) := by
  constructor
  · intro h; rw [agree G V ρ ρ' hV hρ ω k (hE _ h)]; exact h
  · intro h
    rw [agree G V ρ' ρ hV (fun tr s x v => (hρ tr s x v).symm) ω k (hE _ h)]; exact h

theorem at_prefix (i : ℕ) (r : Run) (tr : Trace Sess) (e : Sess × Bool)
    (h : G.At i r (tr ++ [e])) : G.At i r tr := by
  constructor
  · intro j hj hji
    have := h.1 j (by simp; omega) hji
    rwa [List.getElem_append_left hj] at this
  · intro hi
    have := h.2 (by simp; omega)
    rwa [List.getElem_append_left hi] at this

theorem any_eq (i : ℕ) (r : Run) (tr : Trace Sess) (h : G.At i r tr) :
    (tr.any fun e => G.part r e.1) = decide (i < tr.length) := by
  by_cases hi : i < tr.length
  · simp only [hi, decide_true, List.any_eq_true]
    exact ⟨tr[i], List.getElem_mem hi, h.2 hi⟩
  · simp only [hi, decide_false, List.any_eq_false]
    intro e he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem he
    simp [h.1 j hj (by omega)]

theorem first_upTo (i : ℕ) (r : Run) (tr : Trace Sess) (s : Sess) (x : Bool)
    (h : G.At i r (tr ++ [(s, x)])) : first (i + 1) tr s = G.upTo r tr s := by
  simp only [first, Game.upTo, any_eq G i r tr (at_prefix G i r tr _ h)]
  by_cases hi : i < tr.length <;> (simp [hi]; try omega)

theorem first_before (i : ℕ) (r : Run) (tr : Trace Sess) (s : Sess) (x : Bool)
    (h : G.At i r (tr ++ [(s, x)])) : first i tr s = G.before r tr s := by
  simp only [first, Game.before, any_eq G i r tr (at_prefix G i r tr _ h)]
  rcases lt_trichotomy tr.length i with hi | hi | hi
  · have := h.1 tr.length (by simp) hi
    simp only [List.getElem_concat_length] at this
    simp [hi, this, not_lt_of_gt hi]
  · have := h.2 (by simp; omega)
    subst hi
    simp only [List.getElem_concat_length] at this
    simp [this]
  · simp [hi, not_lt_of_gt hi]

theorem split [Fintype Ω] [Fintype Run] (B i : ℕ) (ρ : Rule Sess)
    (hs : ∀ ω, i < (G.trace ρ ω B).length →
      G.At i (G.survivor ω (G.trace ρ ω B) i) (G.trace ρ ω B)) :
    G.chance B ρ (fun ω tr => G.win ω tr = true) =
      ∑ r, G.chance B ρ (G.Cell i r) +
        G.chance B ρ (fun ω tr => G.win ω tr = true ∧ tr.length ≤ i) := by
  classical
  simp only [Game.chance]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun ω _ => ?_
  by_cases hw : G.win ω (G.trace ρ ω B) = true
  · by_cases hi : i < (G.trace ρ ω B).length
    · rw [sum_eq_single (G.survivor ω (G.trace ρ ω B) i)]
      · rw [if_pos hw, if_pos ⟨hw, hi, hs ω hi, rfl⟩, if_neg (by omega), add_zero]
      · intro r _ hr; rw [if_neg]; exact fun c => hr c.2.2.2.symm
      · simp
    · rw [if_pos hw, if_pos ⟨hw, by omega⟩, sum_eq_zero, zero_add]
      intro r _; rw [if_neg]; exact fun c => hi c.2.1
  · rw [if_neg hw, if_neg (fun c => hw c.1), sum_eq_zero, add_zero]
    intro r _; rw [if_neg]; exact fun c => hw c.1

theorem chance_congr [Fintype Ω] (B : ℕ) (ρ ρ' : Rule Sess) (E : Ω → Trace Sess → Prop)
    (h : ∀ ω, E ω (G.trace ρ ω B) ↔ E ω (G.trace ρ' ω B)) :
    G.chance B ρ E = G.chance B ρ' E := by
  simp only [Game.chance]
  exact sum_congr rfl fun ω _ => by rw [propext (h ω)]

theorem claim : Claim := by
  intro Ω Sess Run _ _ G B F ε hF hw hs hRD
  set P : ℕ → ℝ := fun b => G.chance B (first b) (fun ω tr => G.win ω tr = true) with hP
  set pm : ℕ → Run → ℝ := fun i r => G.chance B (G.before r) (G.Cell i r)
  set pp : ℕ → Run → ℝ := fun i r => G.chance B (G.upTo r) (G.Cell i r)
  have hF0 : 0 < F := by linarith
  have step : ∀ i, P i - F * P (i + 1) ≤ ∑ r, (pm i r - F * pp i r) := by
    intro i
    have e1 := split G B i (first i) (fun ω => hs _ ω i)
    have e2 := split G B i (first (i + 1)) (fun ω => hs _ ω i)
    have c1 : ∀ r, G.chance B (first i) (G.Cell i r) = pm i r := fun r =>
      chance_congr G B _ _ _ fun ω => event_iff G (G.At i r) _ _ (at_prefix G i r)
        (first_before G i r) (G.Cell i r ω) (fun _ c => c.2.2.1) ω B
    have c2 : ∀ r, G.chance B (first (i + 1)) (G.Cell i r) = pp i r := fun r =>
      chance_congr G B _ _ _ fun ω => event_iff G (G.At i r) _ _ (at_prefix G i r)
        (first_upTo G i r) (G.Cell i r ω) (fun _ c => c.2.2.1) ω B
    have c3 : G.chance B (first (i + 1)) (fun ω tr => G.win ω tr = true ∧ tr.length ≤ i) =
        G.chance B (first i) (fun ω tr => G.win ω tr = true ∧ tr.length ≤ i) :=
      chance_congr G B _ _ _ fun ω => event_iff G (fun tr => tr.length ≤ i) _ _
        (fun tr e h => by simp at h; omega)
        (fun tr s x h => by simp at h; simp only [first]; congr 1; apply propext; omega)
        (fun tr => G.win ω tr = true ∧ tr.length ≤ i) (fun _ c => c.2) ω B
    have h0 : 0 ≤ G.chance B (first i) (fun ω tr => G.win ω tr = true ∧ tr.length ≤ i) :=
      sum_nonneg fun ω _ => by split; exacts [hw ω, le_rfl]
    simp only [c1, c2, c3] at e1 e2
    simp only [hP, e1, e2, sum_sub_distrib, ← mul_sum]
    nlinarith
  have tele : ∀ n, P 0 - F ^ n * P n = ∑ i ∈ range n, F ^ i * (P i - F * P (i + 1)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ← ih]; ring
  have hB : 0 < F ^ B := pow_pos hF0 B
  have run : ∀ r, ∑ i ∈ range B, F ^ i * (pm i r - F * pp i r) ≤ F ^ B * ε := by
    intro r
    have := hRD r (fun i => F ^ (min i B) / F ^ B) fun i =>
      ⟨by positivity, (div_le_one hB).mpr (pow_le_pow_right₀ hF (min_le_right _ _))⟩
    have e : ∑ i ∈ range B, F ^ i * (pm i r - F * pp i r) =
        F ^ B * (∑ i ∈ range B, F ^ (min i B) / F ^ B * pm i r -
          F * ∑ i ∈ range B, F ^ (min i B) / F ^ B * pp i r) := by
      rw [mul_sum, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [min_eq_left (mem_range.mp hi).le]
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hB.le
  have total : P 0 - F ^ B * P B ≤ Fintype.card Run * (F ^ B * ε) := by
    rw [tele]
    calc _ ≤ ∑ i ∈ range B, F ^ i * ∑ r, (pm i r - F * pp i r) :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (step i) (pow_pos hF0 i).le
      _ = ∑ r, ∑ i ∈ range B, F ^ i * (pm i r - F * pp i r) := by
          simp only [mul_sum]; exact sum_comm
      _ ≤ ∑ _r : Run, F ^ B * ε := sum_le_sum fun r _ => run r
      _ = _ := by simp
  show P 0 ≤ F ^ B * (P B + _)
  linarith

end Adaptive.Survivor
