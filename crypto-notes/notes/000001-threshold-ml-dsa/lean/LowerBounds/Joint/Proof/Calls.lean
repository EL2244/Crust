import LowerBounds.Joint.Proof.Plain
import LowerBounds.Joint.Proof.Entropy

/-! # The price in calls

All parties but `h` guess the side of `h` in each call charged to it. With the right guess they know the cell, on which
the nonce is a sum of independent pieces, and they predict it up to the piece of `h`. -/

open Finset Function

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint

open Var
open Real (logb log exp log_pos logb_pow logb_prod logb_mul logb_inv exp_pos pi_pos log_le_sub_one_of_pos log_div
  log_two_lt_d9)
variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)] {K : Type} [Fintype K]
  {M A B : Type} [Fintype A] [Fintype B] [DecidableEq M] {π : Protocol ι X K M A B} {U : Finset ι}
  {χ : K → ℕ → ι → ι → Bool}

namespace Protocol

/-- The net entropy of `h` is at most the cost of a guess that reads the key, the tag and the coins of the others. -/
theorem net_le {LA LB n : ℕ} (hL : Hides π.f LA LB) {h : ι} (hh : h ∈ U) (Y : (K × ∀ i, X i) → Fin n → ℤ)
    (Q : K → _ → (∀ i, X i) → (Fin n → ℤ) → ℝ) (Qh : ∀ κ t ω x, Q κ t (update ω h x) = Q κ t ω)
    (Q0 : ∀ κ t ω v, 0 ≤ Q κ t ω v) (Q1 : ∀ κ t ω (S : Finset _), ∑ v ∈ S, Q κ t ω v ≤ 1)
    (Qp : ∀ z, 0 < Q z.1 (π.tag U χ z) z.2 (Y z)) :
    π.net LA LB U χ Y h ≤ ∑ z, π.wt z * -logb 2 (Q z.1 (π.tag U χ z) z.2 (Y z)) := by
  classical
  obtain ⟨b⟩ : Nonempty (∀ i, X i) := ⟨fun i => (dist_nonempty π.coins.sum_one i).some⟩
  let fill : (K × ∀ i : {i // i ≠ h}, K × X i × List M) → ∀ i, X i := fun t i =>
    if c : i = h then b i else (t.2 ⟨i, c⟩).2.1
  have hf : ∀ z, fill (π.others h z) = update z.2 h (b h) := fun z => funext fun i => by
    by_cases c : i = h
    · subst c; simp [fill]
    · simp [fill, c, others, see]
  have LA0 : (0 : ℝ) < LA := by exact_mod_cast hL.1
  have LB0 : (0 : ℝ) < LB := by exact_mod_cast hL.2.1
  have := condEnt_le_advice (wt_nonneg (π := π)) (π.others h) Y (π.tag U χ)
    (fun t => (LA : ℝ) ^ (charged U (χ t.1) h (π.steps t.1)).1 * (LB : ℝ) ^ (charged U (χ t.1) h (π.steps t.1)).2)
    (fun t => by positivity) (fun t => ?_)
    (fun t x v => Q t.1 x (fill t) v) (fun t x v => Q0 _ _ _ _) (fun t x S => Q1 _ _ _ S)
    (fun z => by simp only [hf, Qh]; exact Qp z)
  · simp only [hf, Qh, mul_sub, sum_sub_distrib, logb_mul (pow_pos LA0 _).ne' (pow_pos LB0 _).ne', logb_pow] at this
    have e : ∀ g : K → ℝ, ∑ z, π.wt z * g (π.others h z).1 = ∑ κ, π.key κ * g κ := fun g => by
      simp only [others, wt, Fintype.sum_prod_type]
      refine sum_congr rfl fun κ _ => ?_
      rw [← sum_mul, ← mul_sum, π.coins.wt_sum, mul_one]
    rw [e fun κ => (charged U (χ κ) h (π.steps κ)).1 * logb 2 LA + (charged U (χ κ) h (π.steps κ)).2 * logb 2 LB]
      at this
    simp only [mul_neg, sum_neg_distrib]
    exact sub_le_iff_le_add'.2 this
  · by_cases e : ∃ z₀, π.others h z₀ = t
    swap
    · exact ⟨∅, fun z hz => absurd ⟨z, hz⟩ e, by simp only [card_empty, Nat.cast_zero]; positivity⟩
    obtain ⟨z₀, rfl⟩ := e
    obtain ⟨S, h1, h2⟩ := exists_trans (U := U) (χ := χ z₀.1) hL hh (π.steps z₀.1) z₀.2
    refine ⟨S.image fun τ => ((π.tag U χ z₀).1, τ), fun z hz => ?_, by exact_mod_cast card_image_le.trans h2⟩
    obtain ⟨e1, e2⟩ := others_eq hz
    refine mem_image.2 ⟨_, h1 _ e2, Prod.ext (funext fun i => ?_) ?_⟩
    · exact (e2 i fun c => i.2 (c ▸ hh)).1.symm
    · simp only [tag, e1]

theorem ShortSum.width_nonneg {n : ℕ} {q W : ℤ} {Y : (K × ∀ i, X i) → Fin n → ℤ} (hY : π.ShortSum q W Y)
    (z : K × ∀ i, X i) (k : Fin n) : 0 ≤ W := by
  obtain ⟨a, ha⟩ := hY.2 k
  have : (0 : ℝ) ≤ W := by linarith [(ha z).1, (ha z).2]
  exact_mod_cast this

end Protocol

theorem two_rpow_le {x y : ℝ} (hy : 0 < y) (h : x ≤ logb 2 y) : (2 : ℝ) ^ x ≤ y :=
  (Real.le_logb_iff_rpow_le one_lt_two hy).1 h

/-- Predictors with small errors bound the entropy powers. -/
theorem powers_le {LA LB n : ℕ} (hn : 0 < n) (hL : Hides π.f LA LB) (Y : (K × ∀ i, X i) → Fin n → ℤ) (C : Fin n → ℝ)
    (hG : ∀ k, ∃ G : K → _ → ι → (∀ i, X i) → ℝ, (∀ κ t h ω x, G κ t h (update ω h x) = G κ t h ω) ∧
      ∑ h ∈ U, ∑ z, π.wt z * (Y z k - G z.1 (π.tag U χ z) h z.2) ^ 2 ≤ C k) :
    ∑ h ∈ U, (2 : ℝ) ^ (2 * π.net LA LB U χ Y h / n) / (2 * Real.pi * exp 1) ≤ (∑ k, C k) / n + U.card / 12 := by
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have l2 : 0 < log 2 := log_pos one_lt_two
  choose G g1 g2 using hG
  obtain ⟨E, hE⟩ : ∃ E : ι → ℝ, ∀ h, E h = ∑ k, ∑ z, π.wt z * (Y z k - G k z.1 (π.tag U χ z) h z.2) ^ 2 :=
    ⟨_, fun _ => rfl⟩
  have E0 : ∀ h, 0 ≤ E h := fun h => hE h ▸ sum_nonneg fun k _ => sum_nonneg fun z _ =>
    mul_nonneg (Protocol.wt_nonneg z) (sq_nonneg _)
  have one : ∀ h ∈ U, (2 : ℝ) ^ (2 * π.net LA LB U χ Y h / n) / (2 * Real.pi * exp 1) ≤ E h / n + 1 / 12 := fun h hh => by
    obtain ⟨v, hv⟩ : ∃ v, v = E h / n + 1 / 12 := ⟨_, rfl⟩
    have v0 : 0 < v := by have := E0 h; rw [hv]; positivity
    have p := pi_pos
    have b := Protocol.net_le (χ := χ) hL hh Y (fun κ t ω y => ∏ k, gaussGuess v (G k κ t h ω) (y k))
      (fun κ t ω x => by simp only [g1]) (fun κ t ω y => prod_nonneg fun k _ => (gaussGuess_pos v0 _ _).le)
      (fun κ t ω => prod_guess _ (fun k x => (gaussGuess_pos v0 _ _).le) fun k => gaussGuess_sum v0 _)
      fun z => prod_pos fun k _ => gaussGuess_pos v0 _ _
    have e : ∀ z, π.wt z * -logb 2 (∏ k, gaussGuess v (G k z.1 (π.tag U χ z) h z.2) (Y z k)) =
        π.wt z * (n * (logb 2 (2 * Real.pi * v) / 2) + n / 12 / (2 * v * log 2)) +
        (∑ k, π.wt z * (Y z k - G k z.1 (π.tag U χ z) h z.2) ^ 2) / (2 * v * log 2) := fun z => by
      rw [logb_prod _ _ fun k _ => (gaussGuess_pos v0 _ _).ne', ← sum_neg_distrib,
        sum_congr rfl fun k _ => neg_logb_gaussGuess v0 _ _, sum_add_distrib, ← sum_div, ← sum_div, sum_add_distrib,
        ← mul_sum]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [sum_congr rfl fun z _ => e z, sum_add_distrib, ← sum_mul, Protocol.wt_sum, ← sum_div, sum_comm, ← hE,
      show E h = n * (v - 1 / 12) by rw [hv]; field_simp; ring] at b
    rw [← hv, div_le_iff₀ (by positivity)]
    refine two_rpow_le (by positivity) ?_
    rw [show v * (2 * Real.pi * exp 1) = 2 * Real.pi * v * exp 1 by ring, logb_mul (by positivity) (exp_pos 1).ne',
      show logb 2 (exp 1) = 1 / log 2 by simp [logb], div_le_iff₀ n0]
    have : n / 12 / (2 * v * log 2) + n * (v - 1 / 12) / (2 * v * log 2) = n / 2 * (1 / log 2) := by field_simp; ring
    linarith
  refine (sum_le_sum one).trans ?_
  rw [sum_add_distrib, ← sum_div, sum_const, nsmul_eq_mul, mul_one_div]
  refine add_le_add (div_le_div_of_nonneg_right ?_ n0.le) le_rfl
  simp only [hE]
  rw [sum_comm]; exact sum_le_sum fun k _ => g2 k

theorem claimCalls : ClaimCalls := by
  intro ι _ _ X _ K _ M A B _ _ _ π LA LB n q W Y U χ hn hL ⟨⟨y, hy⟩, hW⟩ hq
  exact powers_le hn hL Y _ fun k => Protocol.assemble (π := π) (U := U) (χ := χ) (fun z => Y z k)
    (fun z => (Y z k - π.mean fun z => Y z k) ^ 2) fun κ t w' r hw hr => by
      obtain ⟨a, ha⟩ := hW k
      have o := order_bound_avg hw 1 (fun ω => (Y (κ, fun i => r i (ω i)) k : ℝ))
        (no_wrap hw 1 q a W _ (fun ω => ha _) (fun i : ι => {i}) (by simp)
          (fun i ω => y i (π.see (κ, fun j => r j (ω j)) i) k) (fun i j hj ω x => by
            rw [Protocol.see_cell (hr (update ω j x)) (hr ω)
              (by rw [update_of_ne (fun c => hj (by simp [c]))])])
          (fun ω => (Y (κ, fun i => r i (ω i)) k - ∑ i, y i (π.see (κ, fun j => r j (ω j)) i) k) / q) (fun ω => by
            have := Int.mul_ediv_cancel' (hy (κ, fun i => r i (ω i)) k).symm.dvd
            have := congrArg (Int.cast : ℤ → ℝ) this
            push_cast at this; linarith)
          (by have : ((2 * W : ℤ) : ℝ) < q := by exact_mod_cast hq
              push_cast at this; simpa using this)) (π.mean fun z => Y z k)
      rw [Nat.cast_one, one_mul] at o
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ U) fun h _ _ =>
        sum_nonneg fun ω _ => mul_nonneg (pw_nonneg hw ω) (sq_nonneg _)).trans o

theorem claimCallsBox : ClaimCallsBox := by
  intro ι _ _ X _ K _ M A B _ _ _ π LA LB n q W Y U χ hn hL hY hq
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have l2 : 0 < log 2 := log_pos one_lt_two
  obtain ⟨⟨y, hy⟩, hW⟩ := id hY
  choose a ha using hW
  obtain ⟨b⟩ : Nonempty (∀ i, X i) := ⟨fun i => (dist_nonempty π.coins.sum_one i).some⟩
  have hR := fun k κ t => ranges (Protocol.rect_cell (π := π) (U := U) (χ := χ) κ t) (a := ⌈a k⌉)
    (hY.width_nonneg (κ, b) k) hq
    (fun i ω => y i (π.see (κ, ω) i) k) (fun i ω h ω' h' e => by rw [Protocol.see_cell h h' e])
    (fun ω => Y (κ, ω) k) (fun ω _ => hy _ k) fun ω _ => ⟨Int.ceil_le.2 (ha k _).1, by
      have := (ha k (κ, ω)).2; have := Int.le_ceil (a k)
      have : (Y (κ, ω) k : ℝ) ≤ (⌈a k⌉ + W : ℤ) := by push_cast; linarith
      exact_mod_cast this⟩
  choose lo r g1 g2 g3 g4 using hR
  have in1 : ∀ z k h, boxGuess (lo k z.1 (π.tag U χ z) h z.2) (r k z.1 (π.tag U χ z) h) (Y z k) =
      1 / (r k z.1 (π.tag U χ z) h + 1) := fun z k h => if_pos (g4 k z.1 _ h z.2 (Protocol.mem_cell.2 rfl))
  have rp : ∀ k κ t h, (1 : ℝ) ≤ r k κ t h + 1 := fun k κ t h => by
    have : (0 : ℝ) ≤ r k κ t h := by exact_mod_cast g2 k κ t h
    linarith
  have cst : ∀ c : ℝ, ∑ z, π.wt z * ∑ _k : Fin n, c = n * c := fun c => by
    rw [← sum_mul, Protocol.wt_sum]; simp
  obtain ⟨E, hE⟩ : ∃ E : ι → ℝ, ∀ h, E h = ∑ z, π.wt z * ∑ k, ((r k z.1 (π.tag U χ z) h : ℝ) + 1) := ⟨_, fun _ => rfl⟩
  have one : ∀ h ∈ U, (2 : ℝ) ^ (π.net LA LB U χ Y h / n) ≤ E h / n := fun h hh => by
    have E1 : n * 1 ≤ E h := by
      rw [hE, ← cst]
      exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => rp ..) (Protocol.wt_nonneg z)
    have c0 : 0 < E h / n := div_pos (by linarith) n0
    refine two_rpow_le c0 ((div_le_iff₀ n0).2 ?_)
    refine (Protocol.net_le (χ := χ) hL hh Y (fun κ t ω y => ∏ k, boxGuess (lo k κ t h ω) (r k κ t h) (y k))
      (fun κ t ω x => by simp only [g1]) (fun κ t ω y => prod_nonneg fun k _ => boxGuess_nonneg (g2 k κ t h) _ _)
      (fun κ t ω => prod_guess (fun k => boxGuess (lo k κ t h ω) (r k κ t h))
        (fun k x => boxGuess_nonneg (g2 k κ t h) _ _) fun k => boxGuess_sum (g2 k κ t h) _)
      fun z => prod_pos fun k _ => (in1 z k h).symm ▸ one_div_pos.2 (zero_lt_one.trans_le (rp k _ _ h))).trans ?_
    refine (sum_le_sum (g := fun z => π.wt z * ∑ _k : Fin n, (logb 2 (E h / n) - 1 / log 2) +
      π.wt z * (∑ k, ((r k z.1 (π.tag U χ z) h : ℝ) + 1)) / (E h / n * log 2)) fun z _ => ?_).trans (le_of_eq ?_)
    · rw [mul_div_assoc, ← mul_add, sum_div, ← sum_add_distrib, prod_congr rfl fun k _ => in1 z k h,
        logb_prod _ _ fun k _ => (one_div_pos.2 (zero_lt_one.trans_le (rp k _ _ h))).ne', ← sum_neg_distrib]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (Protocol.wt_nonneg z)
      have x0 := zero_lt_one.trans_le (rp k z.1 (π.tag U χ z) h)
      have := log_le_sub_one_of_pos (div_pos x0 c0)
      rw [log_div x0.ne' c0.ne'] at this
      rw [one_div, logb_inv, neg_neg, logb, logb, ← div_div, ← sub_div, ← add_div]
      exact div_le_div_of_nonneg_right (by linarith) l2.le
    · rw [sum_add_distrib, cst, ← sum_div, ← hE]
      have : E h ≠ 0 := by linarith
      field_simp; ring
  refine (sum_le_sum one).trans ?_
  rw [← sum_div, div_le_iff₀ n0, mul_comm, ← cst]
  simp only [hE]
  rw [sum_comm]
  refine sum_le_sum fun z _ => ?_
  rw [← mul_sum, sum_comm]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun k _ => ?_) (Protocol.wt_nonneg z)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
  have : ∑ h ∈ U, (r k z.1 (π.tag U χ z) h : ℝ) ≤ W := by
    exact_mod_cast (sum_le_sum_of_subset_of_nonneg (subset_univ U) fun h _ _ => g2 k _ _ h).trans (g3 k _ _)
  linarith

/-- Charge every call between `i` and `j` to `j`. -/
theorem charged_pair {i j : ι} (hij : i ≠ j) (P : List (Step ι X M A B)) :
    charged {i, j} (fun _ a _ => decide (a = j)) i P = 0 ∧
    (charged {i, j} (fun _ a _ => decide (a = j)) j P).1 + (charged {i, j} (fun _ a _ => decide (a = j)) j P).2 =
      callsWithin {i, j} i P := by
  induction P with
  | nil => exact ⟨rfl, rfl⟩
  | cons s P ih =>
    cases s with
    | send => simpa [charged, callsWithin] using ih
    | call a b =>
      obtain ⟨i1, i2⟩ := ih
      simp only [charged, callsWithin, i1, mem_insert, mem_singleton, add_zero, Prod.fst_add, Prod.snd_add]
      by_cases c : a ≠ b ∧ (a = i ∨ a = j) ∧ (b = i ∨ b = j)
      · obtain ⟨c, rfl | rfl, rfl | rfl⟩ := c
        · exact absurd rfl c
        · simp [c, c.symm]; omega
        · simp [c]; omega
        · exact absurd rfl c
      · have c' : ¬ (a ≠ b ∧ (a = i ∨ a = j) ∧ (b = i ∨ b = j) ∧ (a = i ∨ b = i)) := fun d => c ⟨d.1, d.2.1, d.2.2.1⟩
        simpa [if_neg c, if_neg c'] using i2

theorem claimStockCalls : ClaimStockCalls := by
  intro ι _ _ X _ K _ M A B _ _ _ π Y i j Λ hij hL hY hi hj
  have b := claimCallsBox π 2 2 1280 _ _ Y {i, j} (fun _ _ a _ => decide (a = j)) (by norm_num) hL hY (by norm_num)
  have l1 : logb 2 ((2 : ℕ) : ℝ) = 1 := by simp
  have ei : π.net 2 2 {i, j} (fun _ _ a _ => decide (a = j)) Y i = condEnt π.wt (π.others i) Y := by
    simp [Protocol.net, (charged_pair hij _).1]
  have ej : π.net 2 2 {i, j} (fun _ _ a _ => decide (a = j)) Y j = condEnt π.wt (π.others j) Y - π.calls {i, j} i := by
    simp only [Protocol.net, Protocol.calls, l1, mul_one, ← (charged_pair hij _).2, Nat.cast_add]
  rw [sum_pair hij, card_pair hij, ei, ej] at b
  have up : ∀ x y : ℝ, 20 + x ≤ y → 2 ^ 20 * (2 : ℝ) ^ x ≤ 2 ^ y := fun x y h => by
    rw [← Real.rpow_natCast, ← Real.rpow_add two_pos]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by simpa using h)
  have a1 := up (-Λ / 1280) (condEnt π.wt (π.others i) Y / (1280 : ℕ)) (by push_cast; linarith)
  have a2 := up (-(Λ + π.calls {i, j} i) / 1280) ((condEnt π.wt (π.others j) Y - π.calls {i, j} i) / (1280 : ℕ))
    (by push_cast; linarith)
  have main : (2 : ℝ) ^ (-Λ / 1280) + 2 ^ (-(Λ + π.calls {i, j} i) / 1280) ≤ 1 + 1 / 2 ^ 20 := by
    push_cast at b a1 a2; norm_num at b a1 a2 ⊢; linarith
  refine ⟨main, fun hΛ => ?_⟩
  by_contra c
  have s1 : 1 - 1 / 128 * 0.6931471808 ≤ (2 : ℝ) ^ (-Λ / 1280) := by
    rw [Real.rpow_def_of_pos two_pos]
    have := Real.add_one_le_exp (log 2 * (-Λ / 1280))
    have := log_two_lt_d9
    have := log_pos one_lt_two
    nlinarith
  have s2 : (2 : ℝ) ^ (-(15 : ℝ) / 2) ≤ 2 ^ (-(Λ + π.calls {i, j} i) / 1280) :=
    Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith [not_le.1 c])
  have s3 : (0.0055 : ℝ) ≤ 2 ^ (-(15 : ℝ) / 2) := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [← Real.rpow_natCast (2 ^ (-(15 : ℝ) / 2)), ← Real.rpow_mul two_pos.le]
    norm_num
  have := s3.trans s2
  linarith

end LowerBounds.Joint
