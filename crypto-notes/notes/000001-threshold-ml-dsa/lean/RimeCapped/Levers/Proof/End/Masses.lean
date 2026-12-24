import RimeCapped.Levers.Proof.Pick
import RimeCapped.Levers.Statement.Simulator
/-! # The masses of the ways to one view -/
noncomputable section
namespace RimeCapped.Levers.End
open Classical Finset Function Common Levers.Row
open scoped ENNReal

/-- F holds the fit candidates, rk gives the rank of the best, and b u is the candidate of rank u. A planted value has the mass α and no plant the mass β. -/
theorem masses {ι κ : Type} [Fintype κ] (F : Finset ι) (rk : ι → Option κ) (b : κ → ι) (hb : ∀ u, b u ∈ F ∧ rk (b u) = some u)
    (hr : ∀ n ∈ F, ∀ u, rk n = some u → n = b u) (V : κ → ι → ℝ≥0∞) {α β l : ℝ≥0∞} {N : ℕ} (hN : #{n ∈ F | rk n = none} = N)
    (h1 : α * Fintype.card κ ≤ l * (β + α * N)) (h2 : ∀ N', N = N' + 1 → α ≤ l * (β + α * N')) :
    α * ∑ u, ∑ n ∈ F, V ((rk n).getD u) n ≤ l * ∑ u, (β * ∑ n ∈ F, V u n + α * ∑ m ∈ F with rk m = none, ∑ n ∈ F.erase m, V u n) := by
  set R := {n ∈ F | rk n = none} with hR
  have best (u : κ) : ∑ n ∈ F, V ((rk n).getD u) n = ∑ u', V u' (b u') + ∑ n ∈ R, V u n := by
    rw [← sum_filter_add_sum_filter_not F (rk · = none), add_comm]
    congr 1
    · refine (sum_bij (fun u' _ => b u') (fun u' _ => mem_filter.2 ⟨(hb u').1, by simp [(hb u').2]⟩)
        (fun a _ c _ e => Option.some.inj ((hb a).2.symm.trans (e ▸ (hb c).2))) (fun n hn => ?_) fun u' _ => by rw [(hb u').2]; rfl).symm
      obtain ⟨u', e⟩ := Option.ne_none_iff_exists'.1 (mem_filter.1 hn).2
      exact ⟨u', mem_univ _, (hr n (mem_filter.1 hn).1 u' e).symm⟩
    · exact sum_congr rfl fun n hn => by rw [(mem_filter.1 hn).2]; rfl
  simp only [best, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_add, ← mul_assoc, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun u _ => ?_
  have out : b u ∉ R := fun c => nomatch (hb u).2.symm.trans (mem_filter.1 c).2
  have all : V u (b u) + ∑ n ∈ R, V u n ≤ ∑ n ∈ F, V u n := by
    rw [← sum_insert out]; exact sum_le_sum_of_subset (insert_subset (hb u).1 (filter_subset ..))
  have rest (m) (hm : m ∈ R) : V u (b u) + ∑ n ∈ R.erase m, V u n ≤ ∑ n ∈ F.erase m, V u n := by
    rw [← sum_insert fun c => out (mem_of_mem_erase c)]
    exact sum_le_sum_of_subset (insert_subset (mem_erase.2 ⟨fun e => out (e ▸ hm), (hb u).1⟩) (erase_subset_erase _ (filter_subset ..)))
  refine le_trans ?_ (mul_le_mul_right (add_le_add (mul_le_mul_right all β) (mul_le_mul_right (sum_le_sum rest) α)) l)
  rw [sum_add_distrib, sum_const, hN, nsmul_eq_mul]
  rcases N with _ | N'
  · rw [card_eq_zero.1 hN]
    simp only [sum_empty, mul_zero, add_zero, Nat.cast_zero, zero_mul] at h1 ⊢
    rw [← mul_assoc]; exact mul_le_mul_left h1 _
  · have e : ∑ m ∈ R, ∑ n ∈ R.erase m, V u n = N' * ∑ n ∈ R, V u n := by
      rw [sum_comm' (t' := R) (s' := fun n => R.erase n) fun m n => by simp only [mem_erase]; tauto, mul_sum]
      exact sum_congr rfl fun n hn => by rw [sum_const, card_erase_of_mem hn, hN, nsmul_eq_mul]; rfl
    rw [e]
    refine (add_le_add (mul_le_mul_left h1 _) (mul_le_mul_left (h2 N' rfl) _)).trans (le_of_eq ?_)
    ring

variable {ρ : Row} {cs : Fin ρ.G → Challenge} {s : Fin ρ.G → ℕ} {n : Fin ρ.G} {u : Fin ρ.k}
theorem ranked_some (h : Sim.ranked cs s n = some u) : pick cs s u = some n := by simpa using List.find?_some h
theorem ranked_iff (hg : #(firsts cs) = ρ.g) : Sim.ranked cs s n = some u ↔ n ∈ firsts cs ∧ rankOf cs s n = u := by
  refine ⟨fun h => (among_some (ranked_some h)).2, fun h => ?_⟩
  rcases e : Sim.ranked cs s n with _ | u'
  · exact absurd (@decide_eq_true _ (_) ((numbers_rank.among_iff hg).2 h)) (List.find?_eq_none.1 e u (List.mem_finRange u))
  · exact congrArg some (Fin.ext ((among_some (ranked_some e)).2.2.symm.trans h.2))
/-- g - k of the first g fit candidates are not among the best k. -/
theorem card_unranked (hg : #(firsts cs) = ρ.g) (hk : ρ.k ≤ ρ.g) : #{n ∈ firsts cs | Sim.ranked cs s n = none} + ρ.k = ρ.g := by
  have one := (numbers_rank (s := s)).sum_among hg ρ.k fun _ => 1
  have e (u : Fin ρ.k) : (among cs (rankOf cs s) u).elim (0 : ℝ≥0∞) (fun _ => 1) = 1 := by
    obtain ⟨n, h⟩ := (numbers_rank (s := s)).exists_among hg (u.2.trans_le hk); rw [h]; rfl
  simp only [e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_inj] at one
  refine Eq.trans ?_ ((add_comm ..).trans ((card_filter_add_card_filter_not (s := firsts cs) (rankOf cs s · < ρ.k)).trans hg))
  refine congrArg₂ (· + ·) (congrArg card (filter_congr fun n hn => ⟨fun h c => ?_, fun h => Option.eq_none_iff_forall_ne_some.2 fun u c => h ?_⟩)) one
  · cases h.symm.trans ((ranked_iff (u := ⟨_, c⟩) hg).2 ⟨hn, rfl⟩)
  · exact ((ranked_iff hg).1 c).2 ▸ u.2
/-- The comparison of masses for one list of values. -/
theorem masses_pick (hg : #(firsts cs) = ρ.g) (hk : ρ.k ≤ ρ.g) (V : Fin ρ.k → Fin ρ.G → ℝ≥0∞) {α β l : ℝ≥0∞}
    (h1 : ∀ N : ℕ, N + ρ.k = ρ.g → α * (ρ.k : ℕ) ≤ l * (β + α * N)) (h2 : ∀ N : ℕ, N + 1 + ρ.k = ρ.g → α ≤ l * (β + α * N)) :
    α * ∑ u, ∑ n ∈ firsts cs, V ((Sim.ranked cs s n).getD u) n ≤
      l * ∑ u, (β * ∑ n ∈ firsts cs, V u n + α * ∑ m ∈ firsts cs with Sim.ranked cs s m = none, ∑ n ∈ (firsts cs).erase m, V u n) := by
  choose b hb using fun u : Fin ρ.k => (numbers_rank (s := s)).exists_among hg (u.2.trans_le hk)
  have c := card_unranked (s := s) hg hk
  have := masses (firsts cs) (Sim.ranked cs s) b (fun u => ⟨(among_some (hb u)).2.1, (ranked_iff hg).2 (among_some (hb u)).2⟩)
    (fun n _ u e => Option.some.inj ((ranked_some e).symm.trans (hb u))) V (α := α) (β := β) (l := l) (N := ρ.g - ρ.k)
    (by convert Nat.eq_sub_of_add_eq c) (by rw [Fintype.card_fin]; exact h1 _ (Nat.sub_add_cancel hk)) fun N' e => h2 N' (e ▸ Nat.sub_add_cancel hk)
  convert this
end RimeCapped.Levers.End
