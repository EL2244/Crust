import RimeCapped.Levers.Proof.End.Mix
import RimeCapped.Levers.Statement.Any.Simulator
import RimeCapped.Proof.Any.End.Undrawn
/-! # Any T of N: the masses of the ways to one view, with a weight on the best candidates -/
noncomputable section
namespace RimeCapped.Levers.Any.End
open Classical Finset Function Common Levers.Row
open Levers.End (avg avg_plant tails ranked_iff ranked_some card_unranked)
open RimeCapped.Any.End (flip_coin)
open scoped ENNReal

/-- F holds the fit candidates, rk gives the rank of the best, and b u is the candidate of rank u. A win at a best candidate counts w times. -/
theorem masses {ι κ : Type} [Fintype κ] (F : Finset ι) (rk : ι → Option κ) (b : κ → ι) (hb : ∀ u, b u ∈ F ∧ rk (b u) = some u)
    (hr : ∀ n ∈ F, ∀ u, rk n = some u → n = b u) (V : κ → ι → ℝ≥0∞) {α β l w : ℝ≥0∞} {N : ℕ} (hN : #{n ∈ F | rk n = none} = N)
    (h1 : α * w * Fintype.card κ ≤ l * (β + α * N)) (h2 : ∀ N', N = N' + 1 → α ≤ l * (β + α * N')) :
    α * ∑ u, ∑ n ∈ F, (if (rk n).isSome then w else 1) * V ((rk n).getD u) n ≤
      l * ∑ u, (β * ∑ n ∈ F, V u n + α * ∑ m ∈ F with rk m = none, ∑ n ∈ F.erase m, V u n) := by
  set R := {n ∈ F | rk n = none} with hR
  have best (u : κ) : ∑ n ∈ F, (if (rk n).isSome then w else 1) * V ((rk n).getD u) n = w * ∑ u', V u' (b u') + ∑ n ∈ R, V u n := by
    rw [← sum_filter_add_sum_filter_not F (rk · = none), add_comm, mul_sum]
    congr 1
    · refine (sum_bij (fun u' _ => b u') (fun u' _ => mem_filter.2 ⟨(hb u').1, by simp [(hb u').2]⟩)
        (fun a _ c _ e => Option.some.inj ((hb a).2.symm.trans (e ▸ (hb c).2))) (fun n hn => ?_) fun u' _ => by rw [(hb u').2]; rfl).symm
      obtain ⟨u', e⟩ := Option.ne_none_iff_exists'.1 (mem_filter.1 hn).2
      exact ⟨u', mem_univ _, (hr n (mem_filter.1 hn).1 u' e).symm⟩
    · exact sum_congr rfl fun n hn => by rw [(mem_filter.1 hn).2]; exact one_mul _
  simp only [best, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  rw [mul_add, ← mul_assoc, ← mul_assoc, mul_right_comm α, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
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

theorem masses_pick {ρ : Row} {cs : Fin ρ.G → Challenge} {s : Fin ρ.G → ℕ} (hg : #(firsts cs) = ρ.g) (hk : ρ.k ≤ ρ.g) (V : Fin ρ.k → Fin ρ.G → ℝ≥0∞)
    {α β l w : ℝ≥0∞} (h1 : ∀ N : ℕ, N + ρ.k = ρ.g → α * w * (ρ.k : ℕ) ≤ l * (β + α * N)) (h2 : ∀ N : ℕ, N + 1 + ρ.k = ρ.g → α ≤ l * (β + α * N)) :
    α * ∑ u, ∑ n ∈ firsts cs, (if (Sim.ranked cs s n).isSome then w else 1) * V ((Sim.ranked cs s n).getD u) n ≤
      l * ∑ u, (β * ∑ n ∈ firsts cs, V u n + α * ∑ m ∈ firsts cs with Sim.ranked cs s m = none, ∑ n ∈ (firsts cs).erase m, V u n) := by
  choose b hb using fun u : Fin ρ.k => (numbers_rank (s := s)).exists_among hg (u.2.trans_le hk)
  have := masses (firsts cs) (Sim.ranked cs s) b (fun u => ⟨(among_some (hb u)).2.1, (ranked_iff hg).2 (among_some (hb u)).2⟩)
    (fun n _ u e => Option.some.inj ((ranked_some e).symm.trans (hb u))) V (α := α) (β := β) (l := l) (w := w) (N := ρ.g - ρ.k)
    (by convert Nat.eq_sub_of_add_eq (card_unranked (s := s) hg hk)) (by rw [Fintype.card_fin]; exact h1 _ (Nat.sub_add_cancel hk))
    fun N' e => h2 N' (e ▸ Nat.sub_add_cancel hk)
  convert this
section
variable {ρ : Row} (ch : Out → Challenge) (s : (Fin ρ.G → Challenge) → Fin ρ.G → ℕ) (V : (Fin ρ.G → Out) → Fin ρ.k → Fin ρ.G → ℝ≥0∞)
/-- The win at the planted input m. -/
def heads (w : ℝ≥0∞) (n : Fin ρ.k) (os : Fin ρ.G → Out) (m : Fin ρ.G) : ℝ≥0∞ :=
  (if (Sim.ranked (ch ∘ os) (s (ch ∘ os)) m).isSome then w else 1) * V os ((Sim.ranked (ch ∘ os) (s (ch ∘ os)) m).getD n) m
theorem mix (hk : ρ.k ≤ ρ.g) {π π' l w : ℝ≥0∞} (hf : π ≠ 0 → ∃ o, ρ.Fits (ch o))
    (h1 : ∀ N : ℕ, N + ρ.k = ρ.g → π / (ρ.g : ℕ) * w * (ρ.k : ℕ) ≤ l * (π' + π / (ρ.g : ℕ) * N))
    (h2 : ∀ N : ℕ, N + 1 + ρ.k = ρ.g → π / (ρ.g : ℕ) ≤ l * (π' + π / (ρ.g : ℕ) * N)) :
    π * mean (fitLaw ρ ch) (fun o => avg fun n os i => (nth ch os i).elim 0 fun m => heads ch s V w n (update os m o) m) ≤
      l * (π * mean (fitLaw ρ ch) (fun o => avg fun n os i => (nth ch os i).elim 0 fun m => tails ch s V n (update os m o) m) +
        π' * avg fun n os _ => ∑ m ∈ firsts (ch ∘ os), V os n m) := by
  by_cases z : π = 0
  · rw [z, zero_mul]; exact zero_le
  rw [avg_plant ch (hf z), avg_plant ch (hf z), Levers.End.avg, mean_comm (unif (Fin ρ.k)), ← mean_mul, ← mean_mul, ← mean_mul, ← mean_add, ← mean_mul]
  refine mean_mono _ fun os _ => ?_
  split_ifs with c
  swap; · rw [mul_zero]; exact zero_le
  have := mul_le_mul_left (masses_pick (s := s (ch ∘ os)) c hk (V os) h1 h2) ((ρ.k : ℕ) : ℝ≥0∞)⁻¹
  simp only [mean_const, mean_unif, Fintype.card_fin, heads, tails, ← sum_filter, sum_add_distrib, ← mul_sum, div_eq_mul_inv] at this ⊢
  refine (le_of_eq ?_).trans (this.trans_eq ?_) <;> ring
end

variable {G : Sharing} (hM : 1 < G.ρ.M) (S : Signers G)
include hM
/-- All coins of the honest signers are 1 with chance M^-h. -/
theorem all_set : mean (each _ fun _ : Party G => coin (1 / G.ρ.M)) (fun b => ind (∀ l ∈ S.honest, b l)) = .ofReal (1 / G.ρ.M ^ #S.honest) := by
  have r0 : 0 ≤ 1 / G.ρ.M := by positivity
  have r1 : 1 / G.ρ.M ≤ 1 := by rw [div_le_one (by linarith)]; exact hM.le
  have e (b : Party G → Bool) : ind (∀ l ∈ S.honest, b l) = ∏ l, if l ∈ S.honest then ind (b l) else 1 := by
    rw [prod_ite_mem, univ_inter]
    by_cases c : ∀ l ∈ S.honest, b l
    · rw [ind_pos c, prod_eq_one fun l hl => ind_pos (c l hl)]
    · obtain ⟨l, hl⟩ := not_forall.1 c
      rw [ind_neg c, prod_eq_zero (Classical.not_imp.1 hl).1 (ind_neg (Classical.not_imp.1 hl).2)]
  simp only [e]
  rw [Gauss.mean_each_prod _ fun l β => if l ∈ S.honest then ind (β = true) else 1, prod_congr rfl (g := fun l => if l ∈ S.honest then .ofReal (1 / G.ρ.M) else 1) fun l _ => by
    split_ifs; exacts [by rw [mean_coin r0 r1]; simp [ind], mean_const ..], prod_ite_mem, univ_inter, prod_const, ← ENNReal.ofReal_pow r0, one_div_pow]
/-- A drawn list of coins has some honest signer at 0. -/
theorem short_some (h : S.honest.Nonempty) {b} (hb : b ∈ (Sim.short S).support) : ∃ i ∈ S.honest, b i = false := by
  have z : (each _ fun _ : Party G => coin (1 / G.ρ.M)).toOuterMeasure {b | ¬ ∀ l ∈ S.honest, b l} ≠ 0 := fun z => by
    have e := event_compl (each _ fun _ : Party G => coin (1 / G.ρ.M)) {b | ∀ l ∈ S.honest, b l}
    rw [show {b : Party G → Bool | ∀ l ∈ S.honest, b l}ᶜ = {b | ¬ ∀ l ∈ S.honest, b l} from rfl, z, add_zero, ← mean_ind, all_set hM,
      ENNReal.ofReal_eq_one, div_eq_one_iff_eq (by positivity)] at e
    exact (one_lt_pow₀ hM h.card_pos.ne').ne e
  simpa using given_passes z hb
/-- The lists with just one honest signer at 0 have the mass (M - 1)/(M^h - 1) each. -/
theorem short_le {φ : Party G → ℝ≥0∞} {V : (Party G → Bool) → ℝ≥0∞}
    (h : ∀ i ∈ S.honest, ∀ b : Party G → Bool, b i = false → (∀ l ∈ S.honest, l ≠ i → b l = true) → φ i ≤ V b) :
    ∑ i ∈ S.honest, φ i ≤ .ofReal ((G.ρ.M ^ #S.honest - 1) / (G.ρ.M - 1)) * mean (Sim.short S) V := by
  set P := each _ fun _ : Party G => coin (1 / G.ρ.M) with hP
  have m := sub_pos.2 hM
  have p : 1 ≤ G.ρ.M ^ #S.honest := one_le_pow₀ hM.le
  have one (i) (hi : i ∈ S.honest) : .ofReal (1 / G.ρ.M ^ #S.honest) * φ i ≤
      .ofReal (1 / (G.ρ.M - 1)) * mean P fun b => ind (b i = false ∧ ∀ l ∈ S.honest, l ≠ i → b l = true) * V b := by
    rw [← all_set hM S, ← mean_mul_const]
    refine flip_coin hM i (fun c e => by rw [ind_neg fun a => by simpa [e] using a i hi, zero_mul]) fun c => ?_
    by_cases a : ∀ l ∈ S.honest, c l
    · have a' : update c i false i = false ∧ ∀ l ∈ S.honest, l ≠ i → update c i false l = true :=
        ⟨update_self .., fun l hl ne => (update_of_ne ne ..).trans (a l hl)⟩
      rw [ind_pos a, ind_pos a']; exact mul_le_mul_right (h i hi _ a'.1 a'.2) _
    · rw [ind_neg a, zero_mul]; exact zero_le
  have rest : P.toOuterMeasure {b | ¬ ∀ l ∈ S.honest, b l} ≤ .ofReal (1 - 1 / G.ρ.M ^ #S.honest) := by
    have e := event_compl P {b | ∀ l ∈ S.honest, b l}
    rw [← mean_ind, all_set hM] at e
    rw [ENNReal.ofReal_sub _ (by positivity), ENNReal.ofReal_one, ← e, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]; rfl
  have sum : ∑ i ∈ S.honest, (mean P fun b => ind (b i = false ∧ ∀ l ∈ S.honest, l ≠ i → b l = true) * V b) ≤
      .ofReal (1 - 1 / G.ρ.M ^ #S.honest) * mean (Sim.short S) V := by
    refine le_trans ?_ (mul_le_mul_left rest _)
    rw [Sim.short, mul_mean_given, ← mean_sum]
    refine mean_mono _ fun b _ => ?_
    by_cases c : ∃ i ∈ S.honest, b i = false ∧ ∀ l ∈ S.honest, l ≠ i → b l = true
    · obtain ⟨i, hi, c⟩ := c
      rw [sum_eq_single_of_mem i hi fun j hj ne => by rw [ind_neg fun d => by simpa [d.1] using c.2 j hj ne, zero_mul], ind_pos c, one_mul,
        if_pos fun a => by simpa [c.1] using a i hi]
    · exact (sum_eq_zero fun i hi => by rw [ind_neg fun d => c ⟨i, hi, d⟩, zero_mul]).le.trans zero_le
  have := (sum_le_sum one).trans_eq (mul_sum ..).symm
  rw [← mul_sum] at this
  calc _ = .ofReal (G.ρ.M ^ #S.honest) * (.ofReal (1 / G.ρ.M ^ #S.honest) * ∑ i ∈ S.honest, φ i) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_one_div_cancel (by positivity), ENNReal.ofReal_one, one_mul]
    _ ≤ _ := (mul_le_mul_right (this.trans (mul_le_mul_right sum _)) _).trans_eq (by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 2; field_simp)
end RimeCapped.Levers.Any.End
