import OracleKit.Compressed
/-! Separate budgets for the attacker and the challenger (S4), and the mean over the private oracle. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit
variable {X Y M C : Type} {n T : ℕ} [Fintype X] [Fintype Y] [Fintype M] [AddCommGroup Y]
variable [Inhabited M] [Inhabited C] (P : Prog X Y M C n T) (H' : X → Y) (Bad : C → DB X Y → Prop)


theorem party_le {s : ℝ} (s0 : 0 ≤ s)
    (blk : ∀ l A χ, Lk (Bad l) (block A χ) (fun Γ => ¬ Bad l Γ ∧ Room T A Γ) √(#A * s))
    (who : Cfg X Y M C n T → Prop) (r : Cfg X Y M C n T → ℕ) (D : ℕ) {t : ℝ} (le : P.inputs H' who ≤ t) :
    ∑ k ∈ range D, √(P.nodes fun c o => if (o.IsRound ∧ who c) ∧ r c = k then c.leak H' Bad o else 0) ≤ √(D * t * s) := by
  have := Prog.sum_le (q := fun _ _ => True) (g := fun _ => ∑ k ∈ range D, 0) (g' := fun _ => s * 𝔼 _ : X → Y, 0)
    (f := fun c o => ∑ k ∈ range D, if (o.IsRound ∧ who c) ∧ r c = k then c.leak H' Bad o else 0)
    (f' := fun (c : Cfg X Y M C n T) (o : Op X Y M C n T) => s * 𝔼 H : X → Y, match o with
      | .round inp => if who c then
          ∑ w : St Y M n T, if Fits inp w then (wid (inp w.2.1) : ℝ) * ‖c.ψ H H' w‖ ^ 2 else 0 else 0
      | _ => 0) Cfg.Small (fun _ => 0) (fun c o e _ h => h.next o e) (fun _ _ => by simp) (fun c o _ h => by
        simp only [sum_const_zero, add_zero]
        cases o
        case round inp =>
          by_cases m : who c
          swap
          · simp [m]
          simp only [Op.IsRound, m, true_and, sum_ite_eq, if_true]
          refine le_trans ?_ (leak_le H' Bad h s0 inp (blk _))
          split_ifs
          exacts [le_rfl, leak_nonneg ..]
        all_goals simp [Op.IsRound]) P _ (P.all_true _) small_start
  rw [Prog.sum_sum, Prog.sum_mul, Prog.sum_expect, add_zero, mul_comm] at this
  refine Real.le_sqrt_of_sq_le (sq_sum_le_card_mul_sum_sq.trans ?_)
  unfold Prog.nodes
  rw [card_range, mul_assoc, sum_congr rfl fun r _ => Real.sq_sqrt
    (Prog.sum_nonneg (fun c o => ite_nonneg (leak_nonneg ..) le_rfl) (fun _ => le_rfl) _ _)]
  exact mul_le_mul_of_nonneg_left (this.trans (mul_le_mul_of_nonneg_right le s0)) (Nat.cast_nonneg _)

/-- S4 for K4d. -/
theorem k4d_budgets (mine : Cfg X Y M C n T → Prop) {rA rC : Cfg X Y M C n T → ℕ} {DA DC : ℕ} {TA l s : ℝ}
    (numA : P.Numbers mine rA DA) (numC : P.Numbers (¬ mine ·) rC DC)
    (inA : P.inputs H' mine ≤ TA) (inC : P.inputs H' (¬ mine ·) ≤ l) (s0 : 0 ≤ s)
    (blk : ∀ a A χ, Lk (Bad a) (block A χ) (fun Γ => ¬ Bad a Γ ∧ Room T A Γ) √(#A * s))
    (start : ¬ Bad default fun _ => none) :
    √(P.cpr H' fun a _ Γ => Bad a Γ) ≤ √(DA * TA * s) + √(DC * l * s) + √(P.eta H' Bad) := by
  have := parts H' Bad (grp (DA + DC)) (Lies Bad fun c k _ => if k < DA then k < rA c else k < DA + rC c) (lowPot H' 0)
    (fun γ c => by cases γ <;> simp [lowPot])
    (fun γ c o => γ.elim (gain H' Bad c o) fun k =>
      if o.IsRound ∧ (if mine c then rA c + (if rA c < DA then 0 else DA + DC) else DA + rC c) = k
      then c.leak H' Bad o else 0)
    (fun γ c o => by cases γ; exacts [gain_nonneg .., ite_nonneg (leak_nonneg ..) le_rfl])
    (fun c o q _ => by
      have t := stays_node H' c o (dn := fun c k => if k < DA then k < rA c else k < DA + rC c) fun k e h => by
        have := q.1.1 e; have := q.2.1 e
        split_ifs at h ⊢ <;> omega
      by_cases r : o.IsRound
      swap
      · exact keeps_other H' Bad c o r t _ (fun _ => le_rfl) fun _ => ite_nonneg (leak_nonneg ..) le_rfl
      by_cases m : mine c
      · have a := q.1.2 r m
        refine keeps_round H' Bad c o r t ?_ (fun _ => ?_) fun e _ => ?_
        all_goals simp only [m, a.1, if_true, add_zero]
        exacts [by omega, lt_irrefl _, a.2 e]
      · have a := q.2.2 r m
        refine keeps_round H' Bad c o r t ?_ (fun _ => ?_) fun e _ => ?_
        all_goals simp only [m, if_false, Nat.not_lt.2 (Nat.le_add_right DA _)]
        exacts [by omega, lt_irrefl _, Nat.add_lt_add_left (a.2 e) _]) start P (Prog.All.and numA numC)
  rw [grp, sum_insertNone, add_comm, sum_range_add] at this
  simp only [lowPot, Option.elim, Pi.zero_apply, zero_mul, zero_add] at this
  refine this.trans (add_le_add (add_le_add (le_trans (sum_le_sum fun k hk => le_of_eq ?_) (party_le P H' Bad s0 blk mine rA DA inA))
    (le_trans (sum_le_sum fun k hk => le_of_eq ?_) (party_le P H' Bad s0 blk (¬ mine ·) rC DC inC))) le_rfl)
  all_goals
    have := mem_range.1 hk
    congr 2
    funext c o
    refine @if_congr _ _ _ (_) (_) _ _ _ _ ?_ rfl rfl
    by_cases m : mine c <;> simp only [m, if_true, if_false, and_true, not_true, and_false, false_and, not_false_iff, iff_false, not_and]
  · exact and_congr_right fun _ => by split_ifs <;> omega
  · intro _; omega
  · intro _; split_ifs <;> omega
  · exact and_congr_right fun _ => by omega

/-- A bound for each table H' gives the bound in world R, where H' is uniform. -/
theorem mean_bad {a : ℝ} (a0 : 0 ≤ a) (E : C → St Y M n T → DB X Y → Prop) (h : ∀ H', √(P.cpr H' E) ≤ a + √(P.eta H' Bad)) :
    √(𝔼 H', P.cpr H' E) ≤ a + √(𝔼 H', P.eta H' Bad) := by
  have e0 : ∀ H', 0 ≤ P.eta H' Bad := fun H' => Prog.sum_nonneg (fun c o => gain_nonneg H' Bad c o) (fun _ => le_rfl) _ _
  have := sqrt_le_add (a := 𝔼 H', P.cpr H' E) (sq_nonneg a) (expect_nonneg fun H' _ => e0 H') fun t t0 => by
    rw [mul_expect, ← expect_const (s := univ (α := X → Y)) univ_nonempty ((1 + t) * a ^ 2), ← expect_add_distrib]
    refine expect_le_expect fun H' _ => (Real.sqrt_le_left (by positivity)).1 (h H') |>.trans ?_
    have := Real.sq_sqrt (e0 H')
    generalize √(P.eta H' Bad) = x at *
    rw [← this]
    have : 0 ≤ (t * a - x) ^ 2 / t := by positivity
    have e : (1 + t) * a ^ 2 + (1 + 1 / t) * x ^ 2 - (a + x) ^ 2 = (t * a - x) ^ 2 / t := by field_simp; ring
    linarith
  rwa [Real.sqrt_sq a0] at this

end OracleKit
