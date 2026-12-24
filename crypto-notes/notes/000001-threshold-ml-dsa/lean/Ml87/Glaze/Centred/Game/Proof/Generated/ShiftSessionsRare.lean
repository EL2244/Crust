import Ml87.Glaze.Centred.Game.Proof.Generated.ShiftSessionsLeft
-- A copy of `Glaze.Centred.Game.Proof.Generated.ShiftSessionsRare` at the constants of ML-DSA-87.
/-! # Sessions under a shifted key: collisions and long entries are rare -/
noncomputable section
namespace Glaze.Game.Generated.Waiting
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Sess
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (U : PieceSet Γ.ρ) (n : Numbers) (pass : Deal Γ.ρ → Prop) (A : Shifter (scheme Γ) (Forgery (types Γ)))

theorem tidy_blank {C m : ℕ} {K : PairKeys Γ.ρ} {u : Watch Γ × Tab (Hashes Γ)} (h : Sess.Tidy U C m ((blank K, u.1), u.2)) (k d) :
    Sess.Tidy U C m ((real₀ k d K, u.1), u.2) := ⟨h.size, fun z hz e => by rw [secret_blank]; exact h.fresh z hz e⟩
theorem collides_late (row : Γ.ρ ∈ rows) (hρ : Γ.Δ.OnRows) (cheap : ∀ e, Costs (lateWeight (2 ^ 16)) (A e) n.calls) :
    stoppedLate U n pass A .coll ≤ 3 * n.calls ^ 2 / 2 ^ 513 := by
  have small : Γ.ρ.N ≤ 25 := (row_sizes row).2
  have big : 2 * Γ.ρ.N ≤ n.calls := by unfold Numbers.calls; omega
  refine stopped_rare U n pass A (by positivity) _ fun x => ?_
  refine (prize_bound (Ψ := fun u : Watch Γ × Tab (Hashes Γ) => ind (u.1.stop = some .coll)) (δ := (n.calls + Γ.ρ.N : ℕ) / 2 ^ 512)
    (Inv := fun m u => Idle u.1 ∧ Sess.Tidy U n.calls m ((blank x.2.2, u.1), u.2)) (fun z u m hm h r hr => ⟨idle_under U _ _ z u h.1 r hr, ?_⟩)
    (fun z u m h => ?_) (fun w B u m hB h => ?_) (cheap _) ⟨idle_start U _, by simp [values, watch₀], fun z _ e => (e rfl).elim⟩).trans ?_
  · rcases z with z | z
    · rw [under_inl] at hr
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      refine ⟨h.2.size, fun z hz e => h.2.fresh z hz fun e' => e ?_⟩
      rw [(mem_ro _ hy).1]; exact (update_off Sum.inr_ne_inl).trans e'
    · rw [under_inr] at hr
      obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact tidy_ora U h.2 hm z y hy
  · rcases z with z | z
    · rw [under_inl, mean_map]; exact mean_le _ fun _ _ => le_self_add
    · rw [under_inr, mean_map, moveWeight, Nat.cast_one, one_mul]; exact coll_ora U h.2 z
  · refine (mean_mono _ fun r _ => ind_mono And.left).trans ?_
    exact Obeys.potential (Ψ := fun s : Sess.Seen Γ => ind (s.1.2.stop = some .coll)) (Inv := Sess.Tidy U n.calls)
      (fun y s m hm ok h => tidy_step U _ y hm ok h) (fun y s m _ ok h => coll_step U _ y ok h)
      (Obeys.serve (I := fun t s => ∀ i, Staged i (t.2 i) s.1.2.cm s.1.2.view) (ruling_orderly U n.Qa n.Qs _) _
        fun i id b => ⟨fun _ => ⟨congrFun h.1.1 _, congrFun h.1.2.1 _⟩, fun _ e => by cases e⟩) (costs_outer row hρ hB ..) (tidy_blank U h.2 ..)
  rw [ind_neg (by simp only [watch₀]; split_ifs <;> simp), zero_add]
  refine (ENNReal.le_ofReal_iff_toReal_le (by finiteness) (by positivity)).2 ?_
  have : (2 * Γ.ρ.N : ℝ) ≤ n.calls := by exact_mod_cast big
  simp only [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  rw [Nat.cast_add, pow_succ (2 : ℝ) 512, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have p : (0 : ℝ) < 2 ^ 512 := by positivity
  generalize (2 : ℝ) ^ 512 = q at *
  nlinarith [mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ n.calls * q)]

theorem long_from (fit : Fitting Γ n) (k d K B) {u : Watch Γ × Tab (Hashes Γ)} (h : Idle u.1) :
    mean (lawWith (watchHost U k) (Sess.outer (α := Forgery (types Γ)) U n.Qa n.Qs k B d K) ((real₀ k d K, u.1), u.2))
      (fun r => ind (r.2.1.2.stop = some .long)) ≤ .ofReal (n.Qa * (Γ.ρ.m * n.long)) := by
  obtain ⟨h0, h1, -⟩ := rows_sizes _ fit.row
  have pos := (fit.chances 0).ranges.2.2.2
  have hl (κ) : mean (listed κ) (fun p => ind ¬ p.1.Fits) ≤ .ofReal n.long := by
    rw [← mean_map _ _ ind, mean_ind_true]; exact (fit.chances 0).long κ
  rw [Sess.outer, mean_lawWith_serve]
  refine le_trans (mean_mono _ fun r _ => le_self_add) ((mean_lawWith_le_potential (Ψ := fun u : Sess.Top Γ × Sess.Seen Γ =>
    ind (u.2.1.2.stop = some .long) + credit U n.Qa (joins u.1.1) u.2.1.1.pools * .ofReal n.long)
    (move_long U n.Qa n.Qs k hl ENNReal.ofReal_ne_top) _ _).trans (le_of_eq ?_))
  rw [(joins_start U k _).1, ind_neg fun e : u.1.stop = some .long => (h.2.2 _ e).elim nofun nofun, credit, card_compl_set U h0 h1]
  simp only [sum_empty, Nat.sub_zero, add_zero, zero_add]
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  push_cast; ring
theorem long_late (fit : Fitting Γ n) (cheap : ∀ e, Costs (lateWeight (2 ^ 16)) (A e) n.calls) :
    stoppedLate U n pass A .long ≤ n.Qa * (Γ.ρ.m * n.long) := by
  have pos := (fit.chances 0).ranges.2.2.2
  refine stopped_rare U n pass A (by positivity) _ fun x => ?_
  exact (prize_bound (Ψ := fun _ => .ofReal (n.Qa * (Γ.ρ.m * n.long))) (δ := 0) (Inv := fun _ u => Idle u.1)
    (fun z u m _ h => idle_under U _ _ z u h) (fun z u m h => mean_le _ fun _ _ => le_self_add)
    (fun w B u m _ h => (mean_mono _ fun r _ => ind_mono And.left).trans ((long_from U n fit _ _ _ B h).trans le_self_add)) (cheap _)
    (idle_start U _)).trans (by rw [mul_zero, add_zero])

end Glaze.Game.Generated.Waiting
