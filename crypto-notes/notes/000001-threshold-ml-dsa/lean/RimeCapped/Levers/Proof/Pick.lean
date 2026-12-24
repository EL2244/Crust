import RimeCapped.Levers.Statement.Row
import RimeCapped.Proof.Top.Table
import Common.Tools.Given
/-! # The first fit candidates, their numbers and ranks, and a fresh fit value in place of a fit value -/
noncomputable section
namespace RimeCapped.Levers.Row
open Classical Finset Function Common
open scoped ENNReal
variable {ρ : Row} {cs : Fin ρ.G → Challenge} {f s : Fin ρ.G → ℕ} {u : ℕ} {n : Fin ρ.G} {c : Challenge}

theorem among_some (h : among cs f u = some n) : #(firsts cs) = ρ.g ∧ n ∈ firsts cs ∧ f n = u := by
  unfold among at h
  split_ifs at h with e
  exact ⟨e, by simpa using List.find?_some h⟩
theorem among_none (h : #(firsts cs) ≠ ρ.g) : among cs f u = none := if_neg h
theorem fits_of_mem (h : n ∈ firsts cs) : ρ.Fits (cs n) := (mem_filter.1 h).2.1
/-- f numbers the first fit candidates from 0. -/
def Numbers (cs : Fin ρ.G → Challenge) (f : Fin ρ.G → ℕ) : Prop := Set.InjOn f (firsts cs) ∧ ∀ n ∈ firsts cs, f n < #(firsts cs)
/-- The rank of a candidate under the scores s. -/
def rankOf (cs : Fin ρ.G → Challenge) (s : Fin ρ.G → ℕ) (n : Fin ρ.G) : ℕ := #{n' ∈ firsts cs | toLex (s n', n') < toLex (s n, n)}
theorem pick_eq (u : Fin ρ.k) : pick cs s u = among cs (rankOf cs s) u := rfl
/-- The count of members that come before, in any linear order, numbers a set. -/
theorem numbers_of {β : Type} [LinearOrder β] {key : Fin ρ.G → β} (hk : Injective key) :
    Numbers cs fun n => #{n' ∈ firsts cs | key n' < key n} := by
  have lt {a b} (ha : a ∈ firsts cs) (h : key a < key b) : #{n' ∈ firsts cs | key n' < key a} < #{n' ∈ firsts cs | key n' < key b} :=
    card_lt_card ⟨fun x hx => by simp only [mem_filter] at hx ⊢; exact ⟨hx.1, hx.2.trans h⟩, fun c => by simpa using c (mem_filter.2 ⟨ha, h⟩)⟩
  refine ⟨fun a ha b hb e => ?_, fun a ha => card_lt_card (filter_ssubset.2 ⟨a, ha, lt_irrefl _⟩)⟩
  rcases lt_trichotomy (key a) (key b) with c | c | c
  exacts [absurd e (lt ha c).ne, hk c, absurd e (lt hb c).ne']
theorem numbers_rank : Numbers cs (rankOf cs s) := numbers_of (key := fun n => toLex (s n, n)) fun _ _ e => congrArg (fun x => (ofLex x).2) e
theorem earlier_mono {a b : Fin ρ.G} (h : a ≤ b) : earlier cs a ≤ earlier cs b :=
  card_le_card fun x hx => by simp only [mem_filter, mem_univ, true_and] at hx ⊢; exact ⟨hx.1.trans_le h, hx.2⟩
theorem earlier_eq (h : n ∈ firsts cs) : earlier cs n = #{n' ∈ firsts cs | n' < n} := congrArg card (Finset.ext fun x => by
  simp only [firsts, mem_filter, mem_univ, true_and] at h ⊢
  exact ⟨fun e => ⟨⟨e.2, (earlier_mono e.1.le).trans_lt h.2⟩, e.1⟩, fun e => ⟨e.2, e.1.1⟩⟩)
theorem numbers_earlier : Numbers cs (earlier cs) := by
  have := numbers_of (cs := cs) (key := id) injective_id
  exact ⟨fun a ha b hb e => this.1 ha hb ((earlier_eq ha).symm.trans (e.trans (earlier_eq hb))), fun a ha => earlier_eq ha ▸ this.2 a ha⟩
theorem Numbers.among_iff (h : Numbers cs f) (hg : #(firsts cs) = ρ.g) : among cs f u = some n ↔ n ∈ firsts cs ∧ f n = u := by
  refine ⟨fun e => (among_some e).2, fun e => ?_⟩
  rcases e' : among cs f u with _ | n'
  · rw [among, if_pos hg, List.find?_eq_none] at e'
    exact absurd (by simpa using e) (e' n (List.mem_finRange n))
  · exact congrArg some (h.1 (among_some e').2.1 e.1 ((among_some e').2.2.trans e.2.symm))
theorem Numbers.surj (h : Numbers cs f) (hu : u < #(firsts cs)) : ∃ n ∈ firsts cs, f n = u := by
  obtain ⟨n, hn, e⟩ := surj_on_of_inj_on_of_card_le (s := firsts cs) (t := range #(firsts cs)) (fun n _ => f n) (fun n hn => mem_range.2 (h.2 n hn))
    (fun a b ha hb => h.1 ha hb) (by simp) u (mem_range.2 hu)
  exact ⟨n, hn, e.symm⟩
theorem Numbers.exists_among (h : Numbers cs f) (hg : #(firsts cs) = ρ.g) (hu : u < ρ.g) : ∃ n, among cs f u = some n :=
  let ⟨n, hn⟩ := h.surj (hg ▸ hu); ⟨n, (h.among_iff hg).2 hn⟩
/-- A sum over the numbers below K is a sum over the candidates whose number lies below K. -/
theorem Numbers.sum_among (h : Numbers cs f) (hg : #(firsts cs) = ρ.g) (K : ℕ) (φ : Fin ρ.G → ℝ≥0∞) :
    ∑ u : Fin K, (among cs f u).elim 0 φ = ∑ n ∈ firsts cs with f n < K, φ n := by
  have e (u : Fin K) : (among cs f u).elim 0 φ = ∑ n ∈ firsts cs with f n < K, if f n = u then φ n else 0 := by
    rcases e : among cs f u with _ | n
    · exact (sum_eq_zero fun n hn => if_neg fun c => nomatch e.symm.trans ((h.among_iff hg).2 ⟨(mem_filter.1 hn).1, c⟩)).symm
    · obtain ⟨-, h1, h2⟩ := among_some e
      rw [sum_eq_single_of_mem n (mem_filter.2 ⟨h1, h2 ▸ u.2⟩) fun b hb ne => if_neg fun c => ne (h.1 (mem_filter.1 hb).1 h1 (c.trans h2.symm)),
        if_pos h2, Option.elim_some]
  rw [sum_congr rfl fun u _ => e u, sum_comm]
  refine sum_congr rfl fun n hn => ?_
  rw [sum_eq_single (⟨f n, (mem_filter.1 hn).2⟩ : Fin K) (fun b _ ne => if_neg fun c => ne (Fin.ext c.symm)) (fun c => absurd (mem_univ _) c), if_pos rfl]
theorem earlier_update (hn : ρ.Fits (cs n)) (hc : ρ.Fits c) : earlier (update cs n c) = earlier cs := funext fun m =>
  congrArg card (filter_congr fun x _ => and_congr_right fun _ => by
    by_cases e : x = n
    · subst e; simp [hn, hc]
    · rw [update_of_ne e])
theorem firsts_update (hn : ρ.Fits (cs n)) (hc : ρ.Fits c) : firsts (update cs n c) = firsts cs := filter_congr fun x _ => by
  rw [earlier_update hn hc]
  by_cases e : x = n
  · subst e; simp [hn, hc]
  · rw [update_of_ne e]
theorem among_update (hn : ρ.Fits (cs n)) (hc : ρ.Fits c) : among (update cs n c) (earlier (update cs n c)) u = among cs (earlier cs) u := by
  simp only [among, firsts_update hn hc, earlier_update hn hc]

/-! ## A fresh fit value -/
variable (ch : Out → Challenge)
/-- A uniform value of H, given that its challenge is fit. -/
def fitLaw (ρ : Row) (ch : Out → Challenge) : PMF Out := given (unif Out) fun o => ρ.Fits (ch o)
/-- The fit candidate with the number i, for the values os. -/
def nth (os : Fin ρ.G → Out) (i : ℕ) : Option (Fin ρ.G) := among (ch ∘ os) (earlier (ch ∘ os)) i
/-- **A fresh fit value in place of the fit value with the number i keeps the law of the list.** -/
theorem redraw (h : ∃ o, ρ.Fits (ch o)) (i : ℕ) (Φ : (Fin ρ.G → Out) → Fin ρ.G → ℝ≥0∞) :
    mean (unif (Fin ρ.G → Out)) (fun os => (nth ch os i).elim 0 fun n => mean (fitLaw ρ ch) fun o => Φ (update os n o) n) =
      mean (unif (Fin ρ.G → Out)) fun os => (nth ch os i).elim 0 (Φ os) := by
  have split (os : Fin ρ.G → Out) (F : Fin ρ.G → ℝ≥0∞) : (nth ch os i).elim 0 F = ∑ n, ind (nth ch os i = some n) * F n := by
    rcases nth ch os i with _ | m
    · simp [ind]
    · rw [sum_eq_single m (fun b _ ne => by rw [ind_neg fun c => ne (Option.some.inj c).symm, zero_mul]) fun c => absurd (mem_univ _) c,
        ind_pos rfl, one_mul, Option.elim_some]
  simp only [split, mean_sum]
  refine sum_congr rfl fun n _ => ?_
  obtain ⟨o₀, h₀⟩ := h
  have same (os : Fin ρ.G → Out) (o : Out) : ind (nth ch (update os n o) i = some n) = ind (ρ.Fits (ch o)) * ind (nth ch (update os n o₀) i = some n) := by
    by_cases c : ρ.Fits (ch o)
    · have := among_update (cs := update (ch ∘ os) n (ch o₀)) (n := n) (u := i) (by simpa using h₀) c
      rw [update_idem] at this
      rw [ind_pos c, one_mul, nth, nth, comp_update, comp_update, this]
    · rw [ind_neg c, zero_mul, ind_neg fun e => c (by simpa using fits_of_mem (among_some e).2.1)]
  let E (os : Fin ρ.G → Out) := ind (nth ch (update os n o₀) i = some n)
  have pass (F : Out → ℝ≥0∞) : (mean (unif Out) fun o => ind (ρ.Fits (ch o)) * F o) =
      (unif Out).toOuterMeasure {o | ρ.Fits (ch o)} * mean (fitLaw ρ ch) F :=
    (congrArg _ (funext fun o => by split_ifs with c <;> simp [ind, c])).trans (mul_mean_given (unif Out) (fun o => ρ.Fits (ch o)) F).symm
  calc _ = mean (unif Out) fun o' => ind (ρ.Fits (ch o')) * mean (unif (Fin ρ.G → Out)) fun os => E os * mean (fitLaw ρ ch) fun o => Φ (update os n o) n := by
        rw [Outer.mean_redraw n]
        exact congrArg _ (funext fun o' => by rw [← mean_mul]; exact congrArg _ (funext fun os => by rw [same, mul_assoc]; simp only [update_idem]; rfl))
    _ = mean (unif Out) fun o => ind (ρ.Fits (ch o)) * mean (unif (Fin ρ.G → Out)) fun os => E os * Φ (update os n o) n := by
        rw [pass, pass, mean_const, mean_comm (fitLaw ρ ch)]
        exact congrArg _ (congrArg _ (funext fun os => (mean_mul ..).symm))
    _ = _ := by
        rw [Outer.mean_redraw n fun os => ind (nth ch os i = some n) * Φ os n]
        exact congrArg _ (funext fun o => by rw [← mean_mul]; exact congrArg _ (funext fun os => by rw [same, mul_assoc]))
/-- Each of the first g fit values has at most the law of a fit value. -/
theorem mean_firsts (h : ∃ o, ρ.Fits (ch o)) (ψ : Out → ℝ≥0∞) :
    mean (unif (Fin ρ.G → Out)) (fun os => if #(firsts (ch ∘ os)) = ρ.g then ∑ n ∈ firsts (ch ∘ os), ψ (os n) else 0) ≤ ρ.g * mean (fitLaw ρ ch) ψ := by
  have e (os : Fin ρ.G → Out) : (if #(firsts (ch ∘ os)) = ρ.g then ∑ n ∈ firsts (ch ∘ os), ψ (os n) else 0) =
      ∑ i : Fin ρ.g, (nth ch os i).elim 0 fun n => ψ (os n) := by
    split_ifs with c
    · exact ((numbers_earlier.sum_among c ρ.g _).trans (by rw [filter_true_of_mem fun n hn => c ▸ numbers_earlier.2 n hn])).symm
    · simp only [nth, among_none c, Option.elim_none, sum_const_zero]
  simp only [e, mean_sum]
  refine (sum_le_card_nsmul _ _ (mean (fitLaw ρ ch) ψ) fun i _ => ?_).trans (by simp)
  rw [← redraw ch h i fun os n => ψ (os n)]
  refine mean_le _ fun os _ => ?_
  rcases nth ch os i with _ | n
  exacts [zero_le, by simp]
end RimeCapped.Levers.Row
