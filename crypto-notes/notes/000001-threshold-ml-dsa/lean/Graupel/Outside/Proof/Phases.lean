import Graupel.Outside.Proof.PhasesRuns
/-! # The three claims on tests on phases -/
noncomputable section
namespace Graupel.Outside.Phases
open Classical Finset Function Common
open scoped ENNReal
variable {n m : ℕ} {Φ : Form n m} (S : Signers Φ) {α : Type} {β p ε : ℝ}

/-- The host that answers an attack and counts its runs. -/
def host (x : Fin n × Fin m) (s : S.World × ℕ) : PMF (Bool × S.World × ℕ) :=
  (S.run (fun u R => Φ.truth u + Φ.shift u R x.1 x.2) s.1).map fun r => (r.1, r.2, s.2 + 1)
theorem host_step (x s) : ∀ r ∈ (host S x s).support, r.2.2 = s.2 + 1 := fun r hr => by
  obtain ⟨y, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  rfl
theorem host_hit (x s) : hit (host S) x s = S.chance (fun u R => Φ.truth u + Φ.shift u R x.1 x.2) s.1 := by
  rw [hit, host, PMF.map_comp]; rfl
theorem near (hL : S.Linear β) (j a) :
    S.Near β (Φ.candidate j (S.secret j) - Φ.candidate j a) fun u R => Φ.truth u + Φ.shift u R j a := fun u R o => by
  rw [map_add, add_sub_add_left_eq_sub]; exact hL j a u R o
theorem hit_true (hL : S.Linear β) (hF : S.Forgiving β p) (j s) : p ≤ hit (host S) (j, S.secret j) s := by
  rw [host_hit]; exact hF _ _ (by simpa using near S hL j (S.secret j))
theorem hit_false (hL : S.Linear β) (hS : S.Sensitive β ε) (j a s) (e : a ≠ S.secret j) : hit (host S) (j, a) s ≤ ε := by
  rw [host_hit]; exact hS j _ _ _ _ e.symm (near S hL j a)
theorem runs_eq (X : Attack n m α) (w) : runs (S.outcome X w) = mean (lawWith (host S) X (w, 0)) fun r => r.2.2 :=
  mean_map _ _ _
theorem chance_eq (X : Attack n m α) (w) (P : α → Prop) :
    chance (S.outcome X w) P = mean (lawWith (host S) X (w, 0)) fun r => ind (P r.1) := by
  rw [chance, ← mean_ind]; exact mean_map _ _ _
theorem runs_le {X : Attack n m α} {φ c} (k : Costs (host S) Prod.snd 1 X φ c) (w) : runs (S.outcome X w) ≤ c := by
  rw [runs_eq]
  refine le_trans (mean_mono _ fun r _ => ?_) ((k (w, 0)).trans (by simp))
  simp
theorem chance_le {X : Attack n m α} {φ c} (k : Costs (host S) Prod.snd 0 X φ c) {P : α → Prop} (e : ∀ a, ind (P a) ≤ φ a)
    (w) : chance (S.outcome X w) P ≤ c := by
  rw [chance_eq]
  refine le_trans (mean_mono _ fun r _ => ?_) ((k (w, 0)).trans (by simp))
  simpa using e r.1
/-- The mean number of runs, by the places of the secrets. -/
theorem runs_places (hp : 0 < p) (hL : S.Linear β) (hF : S.Forgiving β p) (K w) :
    runs (S.outcome (cycling K) w) ≤ ∑ j, .ofReal (m / p - (m - 1 - (S.secret j).val : ℕ)) :=
  runs_le S (Costs.each_sum fun j => seek_runs (host_step S) hp ((hit_true S hL hF j (w, 0)).trans (hit_le_one _ _)) j _
    (hit_true S hL hF j) K) w

theorem cycles : Cycles := fun n m Φ S β p ε K w hp hL hF hS => by
  have first : runs (S.outcome (cycling K) w) ≤ .ofReal (n * m / p) := by
    refine (runs_places S hp hL hF K w).trans ((sum_le_sum (g := fun _ => ENNReal.ofReal (m / p)) fun j _ =>
      ENNReal.ofReal_le_ofReal (sub_le_self _ (Nat.cast_nonneg _))).trans (le_of_eq ?_))
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_div_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_natCast]
  refine ⟨first, ?_, ?_⟩
  · have k := Wald.each (fun j => wald_seek (host_step S) j (S.secret j) (fun a s => hit_false S hL hS j a s) K) (w, 0)
    rw [mean_mul, Nat.cast_zero, mul_zero, add_zero] at k
    rw [chance_eq, mul_assoc, mul_div_assoc, ENNReal.ofReal_mul' (by positivity)]
    refine k.trans ?_
    gcongr
    exact (runs_eq S _ w).symm.trans_le first
  · refine (chance_le S (Costs.each_sum fun j => seek_open (host_step S) j _ (hit_true S hL hF j) K)
      (fun v => (ind_mono (by simp)).trans (ind_exists_mem_le univ fun j => v j = none)) w).trans ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have p1 : 0 ≤ 1 - p := sub_nonneg.2 ((hit_true S hL hF ⟨0, hn⟩ (w, 0)).trans (hit_le_one _ _))
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow p1]

theorem mean_place {A : Type} [Fintype A] [Nonempty A] (j : Fin n) (g : A → ℝ≥0∞) :
    mean (unif (Fin n → A)) (fun x => g (x j)) = mean (unif A) g := by
  refine (mean_unif_congr (Equiv.funSplitAt j A) fun y => g y.1).trans ?_
  rw [mean_unif_prod]; simp
theorem uniform : Uniform := fun n m Φ S β p K w hp hS => by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine mean_le _ fun x _ => (runs_places (S x) hp (hS x).2.1 (hS x).2.2 K (w x)).trans (by simp)
  have p1 : p ≤ 1 := (hit_true (S 0) (hS 0).2.1 (hS 0).2.2 ⟨0, hn⟩ (w 0, 0)).trans (hit_le_one _ _)
  let g (a : Fin (m + 1)) : ℝ := (m + 1 : ℕ) / p - (m + 1 - 1 - a.val : ℕ)
  have mp : ((m + 1 : ℕ) : ℝ) ≤ (m + 1 : ℕ) / p := by rw [le_div_iff₀ hp]; nlinarith [Nat.cast_nonneg (α := ℝ) (m + 1)]
  have g0 (a : Fin (m + 1)) : 0 ≤ g a := sub_nonneg.2 (le_trans (Nat.cast_le.2 (by omega)) mp)
  have total : ∑ a, g a = (m + 1) * ((m + 1) / p - m / 2) := by
    have e : ∑ a : Fin (m + 1), ((m + 1 - 1 - a.val : ℕ) : ℝ) = (m + 1) * m / 2 := by
      rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun a => m + 1 - 1 - a), sum_range_reflect (fun a => a),
        eq_div_iff two_ne_zero]
      exact_mod_cast sum_range_id_mul_two (m + 1)
    simp only [g, sum_sub_distrib, e, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; ring
  calc mean (unif _) (fun x => runs ((S x).outcome (cycling K) (w x)))
      ≤ mean (unif (Fin n → Fin (m + 1))) fun x => ∑ j, .ofReal (g (x j)) := mean_mono _ fun x _ => by
        have := runs_places (S x) hp (hS x).2.1 (hS x).2.2 K (w x)
        rwa [(hS x).1] at this
    _ = ∑ _j : Fin n, mean (unif (Fin (m + 1))) fun a => .ofReal (g a) := by
        rw [mean_sum]; exact sum_congr rfl fun j _ => mean_place j fun a => .ofReal (g a)
    _ = .ofReal (n * ((m + 1) / p - m / 2)) := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast, mean_unif, ← ENNReal.ofReal_sum_of_nonneg fun a _ => g0 a, total, Fintype.card_fin,
          ENNReal.ofReal_mul (by positivity), ← Nat.cast_add_one, ENNReal.ofReal_natCast, mul_comm ((m + 1 : ℕ) : ℝ≥0∞),
          ENNReal.mul_div_cancel_right (by simp) (by simp)]

theorem votes : Votes := fun n m Φ S β p ε r w gap hL hF hS => by
  refine ⟨fun y hy => ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    have k : Exact (host S) Prod.snd (voting (n := n) (m := m) r (r * (p + ε) / 2)) (n * (m * (r * 1))) :=
      .each fun j => .map (.each fun a => .each fun _ => exact_call (host_step S) _)
    simpa [mul_assoc] using k (w, 0) z hz
  · refine (chance_le S (Costs.each_sum fun j => vote (host_step S) gap j _ (hit_true S hL hF j)
      (fun a s => hit_false S hL hS j a s) r)
      (fun v => (ind_mono (by simp)).trans (ind_exists_mem_le univ fun j => v j ≠ some (S.secret j))) w).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
end Graupel.Outside.Phases
