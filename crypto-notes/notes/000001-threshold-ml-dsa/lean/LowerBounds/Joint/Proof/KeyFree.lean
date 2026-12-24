import LowerBounds.Joint.Statement.KeyFree

/-! # Passes that are nearly invariant under shifts

Work with `ψ = √(pass a)`. Six simulation errors join `ψ` to its shift by the difference of two keys. Averaging over a key
is a normal operator, so the squared norms of its powers on `ψ` are convex and fall slowly; and a spread average of `ψ` is
small, since `ψ` lies under a product and over the box. -/

open Finset Function

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint

variable {G K R : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] [Fintype K] [Fintype R]

/-- Add `d` to the first piece and `e` to the second. -/
def mv (d e : G) : G × G × R ≃ G × G × R := (Equiv.addRight d).prodCongr ((Equiv.addRight e).prodCongr (Equiv.refl R))

theorem mv_apply (d e : G) (ω : G × G × R) : mv d e ω = (ω.1 + d, ω.2.1 + e, ω.2.2) := rfl

theorem mv_mv (d e d' e' : G) (ω : G × G × R) : mv d e (mv d' e' ω) = mv (d' + d) (e' + e) ω := by
  simp only [mv_apply, add_assoc]

/-- The average of `f` over moves of `d` from the first piece to the second, with weights `ν`. -/
def spread (ν : G → ℝ) (f : G × G × R → ℝ) (ω : G × G × R) : ℝ := ∑ d, ν d * f (mv (-d) d ω)

namespace LocalPair
variable (L : LocalPair G K R)

/-- The average over one key, with the shift taken with the sign `σ`. -/
def avgK (σ : G → G) (f : G × G × R → ℝ) (ω : G × G × R) : ℝ := ∑ a, L.key a * f (mv (-σ (L.shift a)) (σ (L.shift a)) ω)

theorem adj (f g : G × G × R → ℝ) : ∑ ω, L.avgK id f ω * g ω = ∑ ω, f ω * L.avgK Neg.neg g ω := by
  simp only [avgK, sum_mul, mul_sum]
  rw [sum_comm, sum_comm (s := univ (α := G × G × R))]
  refine sum_congr rfl fun a _ => ?_
  rw [← Equiv.sum_comp (mv (-L.shift a) (L.shift a)) fun ω => f ω * (L.key a * g (mv (- -L.shift a) (-L.shift a) ω))]
  exact sum_congr rfl fun ω _ => by simp [mv_apply]; ring

theorem comm (f : G × G × R → ℝ) : L.avgK id (L.avgK Neg.neg f) = L.avgK Neg.neg (L.avgK id f) := by
  funext ω
  simp only [avgK, mul_sum, mv_mv]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun a' _ => by rw [mul_left_comm, add_comm (-id _), add_comm (id _)]

theorem convex (f : G × G × R → ℝ) :
    2 * ∑ ω, L.avgK id f ω ^ 2 ≤ ∑ ω, f ω ^ 2 + ∑ ω, L.avgK id (L.avgK id f) ω ^ 2 := by
  have n : ∀ g, ∑ ω, L.avgK Neg.neg g ω ^ 2 = ∑ ω, L.avgK id g ω ^ 2 := fun g => by
    simp only [sq]
    rw [← L.adj, L.comm, L.adj]
    exact sum_congr rfl fun ω _ => mul_comm _ _
  rw [← n (L.avgK id f), ← sum_add_distrib]
  simp only [sq (L.avgK id f _)]
  rw [L.adj, mul_sum]
  exact sum_le_sum fun ω _ => by nlinarith [sq_nonneg (f ω - L.avgK Neg.neg (L.avgK id f) ω)]

theorem slow (f : G × G × R → ℝ) (m : ℕ) : ∑ ω, f ω ^ 2 - ∑ ω, (L.avgK id)^[m] f ω ^ 2 ≤
    m * (∑ ω, f ω ^ 2 - ∑ ω, L.avgK id f ω ^ 2) := by
  have step : ∀ k, ∑ ω, (L.avgK id)^[k] f ω ^ 2 - ∑ ω, (L.avgK id)^[k + 1] f ω ^ 2 ≤
      ∑ ω, f ω ^ 2 - ∑ ω, L.avgK id f ω ^ 2 := fun k => by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have := L.convex ((L.avgK id)^[k] f)
      simp only [iterate_succ_apply'] at ih ⊢; linarith
  induction m with
  | zero => simp
  | succ m ih => have := step m; push_cast; linarith

theorem iterate_eq (f : G × G × R → ℝ) : ∀ m, (L.avgK id)^[m] f = spread (L.walk m) f
  | 0 => funext fun ω => by simp [spread, walk, mv_apply]
  | m + 1 => funext fun ω => by
    rw [iterate_succ_apply', iterate_eq f m]
    simp only [avgK, spread, walk, sum_mul, mul_sum, mv_mv, id]
    rw [sum_comm (s := univ (α := G))]
    refine sum_congr rfl fun a _ => ?_
    rw [← Equiv.sum_comp (Equiv.addRight (L.shift a)) fun d => L.key a * L.walk m (d - L.shift a) * f (mv (-d) d ω)]
    exact sum_congr rfl fun d _ => by simp [mul_assoc, add_comm]

theorem one_step (f : G × G × R → ℝ) : 2 * (∑ ω, f ω ^ 2 - ∑ ω, L.avgK id f ω ^ 2) =
    ∑ a, ∑ a', L.key a * L.key a' * ∑ ω, (f ω - f (mv (L.shift a' - L.shift a) (L.shift a - L.shift a') ω)) ^ 2 := by
  have e : ∀ d e : G, ∑ ω, (f ω - f (mv d e ω)) ^ 2 = 2 * ∑ ω, f ω ^ 2 - 2 * ∑ ω, f ω * f (mv d e ω) := fun d e => by
    have := Equiv.sum_comp (mv (R := R) d e) fun ω => f ω ^ 2
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, this, mul_assoc, ← mul_sum]; ring
  have e2 : ∑ ω, L.avgK id f ω ^ 2 = ∑ a, ∑ a', L.key a * L.key a' *
      ∑ ω, f ω * f (mv (L.shift a' - L.shift a) (L.shift a - L.shift a') ω) := by
    simp only [sq]
    rw [L.adj, ← L.comm]
    simp only [avgK, mul_sum, mv_mv, id, neg_neg]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun a' _ => sum_congr rfl fun ω _ => by
      rw [neg_add_eq_sub, ← sub_eq_add_neg]; ring
  simp only [e, mul_sub, sum_sub_distrib, e2, ← sum_mul, ← mul_sum, L.key_prob.2, mul_one, one_mul]
  congr 1
  simp only [mul_sum]
  exact sum_congr rfl fun a _ => sum_congr rfl fun a' _ => sum_congr rfl fun ω _ => by ring

/-- A spread average of `√(pass a)` is small. -/
theorem spread_le (a : K) (ν : G → ℝ) :
    ∑ ω, spread ν (fun ω => √(L.pass a ω)) ω ^ 2 ≤ L.box.card * ∑ d, ν d ^ 2 := by
  obtain ⟨m, κ, α, hm, hκ, hp⟩ := L.indep a
  have N0 : 0 ≤ ∑ d, ν d ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  let e : G × G × R ≃ G × G × R := ⟨fun ω => (ω.2.1, ω.1 - ω.2.1, ω.2.2), fun ω => (ω.1 + ω.2.1, ω.1, ω.2.2),
    fun ω => by simp, fun ω => by simp⟩
  have line : ∀ (v : G) (r : R), ∑ x, spread ν (fun ω => √(L.pass a ω)) (x, v - x, r) ^ 2 ≤
      (if v + L.rest r + L.shift a ∈ L.box then m r else 0) * ∑ d, ν d ^ 2 := fun v r => by
    set f : G → ℝ := fun y => √(L.pass a (y, v - y, r)) with hf
    have f0 : ∀ y, 0 ≤ f y := fun y => Real.sqrt_nonneg _
    have c : ∀ x, spread ν (fun ω => √(L.pass a ω)) (x, v - x, r) = ∑ y, f y * ν (x - y) := fun x => by
      rw [← Equiv.sum_comp (Equiv.subLeft x) fun y => f y * ν (x - y)]
      refine sum_congr rfl fun d _ => ?_
      simp only [hf, mv_apply, Equiv.subLeft_apply, sub_sub_cancel, mul_comm, ← sub_eq_add_neg]
      rw [show v - x + d = v - (x - d) by abel]
    have young : ∑ x, (∑ y, f y * ν (x - y)) ^ 2 ≤ (∑ y, f y) ^ 2 * ∑ d, ν d ^ 2 := by
      rw [sum_congr rfl fun x _ => by rw [sq, sum_mul_sum], sq (∑ y, f y), sum_mul_sum, sum_mul, sum_comm]
      refine sum_le_sum fun y _ => ?_
      rw [sum_comm, sum_mul]
      refine sum_le_sum fun y' _ => ?_
      rw [sum_congr rfl fun x _ => mul_mul_mul_comm (f y) _ (f y') _, ← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (f0 y) (f0 y'))
      have s1 := Equiv.sum_comp (Equiv.subRight y) fun d => ν d ^ 2
      have s2 := Equiv.sum_comp (Equiv.subRight y') fun d => ν d ^ 2
      have := sum_le_sum (s := univ) fun x _ => two_mul_le_add_sq (ν (x - y)) (ν (x - y'))
      simp only [Equiv.subRight_apply, sum_add_distrib, mul_assoc, ← mul_sum] at s1 s2 this
      linarith
    simp only [c]
    refine young.trans (mul_le_mul_of_nonneg_right ?_ N0)
    split_ifs with hb
    · have := sum_le_sum (s := univ) (f := f) (g := fun y => √(m r) * ((κ r y + α r (v - y)) / 2)) fun y _ => by
        refine (Real.sqrt_le_sqrt (hp y (v - y) r)).trans ?_
        rw [Real.sqrt_mul (hm.1 r)]
        refine mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.2 ⟨?_, ?_⟩) (Real.sqrt_nonneg _)
        · linarith [(hκ r).1.1 y, (hκ r).2.1 (v - y)]
        · nlinarith [sq_nonneg (κ r y - α r (v - y))]
      rw [← mul_sum, ← sum_div, sum_add_distrib, (hκ r).1.2,
        (Equiv.sum_comp (Equiv.subLeft v) (α r)).trans (hκ r).2.2 |> (show ∑ y, α r (v - y) = 1 from ·)] at this
      calc _ ≤ (√(m r) * ((1 + 1) / 2)) ^ 2 := pow_le_pow_left₀ (sum_nonneg fun y _ => f0 y) this 2
        _ = m r := by norm_num [Real.sq_sqrt (hm.1 r)]
    · rw [sum_eq_zero fun y _ => show f y = 0 by
        by_contra c
        exact hb (by simpa using L.short a y (v - y) r fun z => c (by simp [hf, z]))]
      simp
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type_right, e, Equiv.coe_fn_mk]
  refine (sum_le_sum fun v _ => sum_le_sum fun r _ => line v r).trans ?_
  simp only [← sum_mul]
  refine mul_le_mul_of_nonneg_right (le_of_eq ?_) N0
  rw [sum_comm, ← mul_one (L.box.card : ℝ), ← hm.2, mul_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [← Equiv.sum_comp (Equiv.subRight (L.rest r + L.shift a))]
  simp [add_assoc]

/-- Six errors join `√(pass a)` to its shift by the difference of two keys. -/
theorem six (S₁ S₂ : G → R → G → ℝ) (a a₁ a₂ : K) :
    let e (see : G × G × R → G) (S : G → R → G → ℝ) (b : K) : ℝ :=
      ∑ ω, (√(L.pass b ω) - √(S (see ω) ω.2.2 (L.resp b ω))) ^ 2
    ∑ ω, (√(L.pass a ω) - √(L.pass a (mv (L.shift a₂ - L.shift a₁) (L.shift a₁ - L.shift a₂) ω))) ^ 2 ≤
      6 * (2 * e (·.1) S₁ a + e (·.1) S₁ a₂ + e (·.2.1) S₂ a₂ + e (·.2.1) S₂ a₁ + e (·.1) S₁ a₁) := by
  intro e
  have sh : ∀ see S b (d d' : G), e see S b = ∑ ω, (√(L.pass b (mv d d' ω)) -
      √(S (see (mv d d' ω)) ω.2.2 (L.resp b (mv d d' ω)))) ^ 2 := fun see S b d d' =>
    (Equiv.sum_comp (mv d d') fun ω => (√(L.pass b ω) - √(S (see ω) ω.2.2 (L.resp b ω))) ^ 2).symm
  rw [two_mul, sh _ S₁ a₂ 0 (L.shift a - L.shift a₂), sh _ S₂ a₂ 0 (L.shift a - L.shift a₂),
    sh _ S₂ a₁ (L.shift a₂ - L.shift a₁) (L.shift a - L.shift a₂),
    sh _ S₁ a₁ (L.shift a₂ - L.shift a₁) (L.shift a - L.shift a₂)]
  nth_rewrite 2 [sh _ S₁ a (L.shift a₂ - L.shift a₁) (L.shift a₁ - L.shift a₂)]
  simp only [e, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun ω _ => ?_
  have r1 : L.resp a₂ (mv 0 (L.shift a - L.shift a₂) ω) = L.resp a ω := by simp only [resp, mv_apply]; abel
  have r2 : L.resp a₁ (mv (L.shift a₂ - L.shift a₁) (L.shift a - L.shift a₂) ω) = L.resp a ω := by
    simp only [resp, mv_apply]; abel
  have r3 : L.resp a (mv (L.shift a₂ - L.shift a₁) (L.shift a₁ - L.shift a₂) ω) = L.resp a ω := by
    simp only [resp, mv_apply]; abel
  rw [r1, r2, r3]
  simp only [mv_apply, add_zero]
  have cs : ∀ t₁ t₂ t₃ t₄ t₅ t₆ : ℝ, (t₁ - t₂ + t₃ - t₄ + t₅ - t₆) ^ 2 ≤
      6 * (t₁ ^ 2 + t₆ ^ 2 + t₂ ^ 2 + t₃ ^ 2 + t₄ ^ 2 + t₅ ^ 2) := fun t₁ t₂ t₃ t₄ t₅ t₆ => by
    have := sq_sum_le_card_mul_sum_sq (s := univ) (f := ![t₁, -t₂, t₃, -t₄, t₅, -t₆])
    simp [Fin.sum_univ_succ] at this
    linarith
  exact le_trans (le_of_eq (by ring)) (cs _ _ _ _ _ _)

theorem rate_eq : L.rate = ∑ a, L.key a * ∑ ω, √(L.pass a ω) ^ 2 := by
  simp only [rate, Real.sq_sqrt (L.pass_nonneg _ _)]

end LocalPair

theorem claimNoKeyFree : ClaimNoKeyFree := by
  intro G K R _ _ _ _ _ L S₁ S₂ E m h₁ h₂
  have k0 := L.key_prob.1
  have k1 := L.key_prob.2
  obtain ⟨e₁, he₁⟩ : ∃ e : K → ℝ, ∀ b, e b = ∑ ω, (√(L.pass b ω) - √(S₁ ω.1 ω.2.2 (L.resp b ω))) ^ 2 := ⟨_, fun _ => rfl⟩
  obtain ⟨e₂, he₂⟩ : ∃ e : K → ℝ, ∀ b, e b = ∑ ω, (√(L.pass b ω) - √(S₂ ω.2.1 ω.2.2 (L.resp b ω))) ^ 2 :=
    ⟨_, fun _ => rfl⟩
  simp only [LocalPair.err, ← he₁, ← he₂] at h₁ h₂
  have one : ∀ a, ∑ ω, √(L.pass a ω) ^ 2 ≤ m * (6 * e₁ a + 12 * E) + L.box.card * ∑ d, L.walk m d ^ 2 := fun a => by
    have s := L.slow (fun ω => √(L.pass a ω)) m
    have o := L.one_step fun ω => √(L.pass a ω)
    have b := L.spread_le a (L.walk m)
    rw [L.iterate_eq] at s
    have t := sum_le_sum (s := univ) fun a₁ _ => sum_le_sum (s := univ) fun a₂ _ =>
      mul_le_mul_of_nonneg_left (L.six S₁ S₂ a a₁ a₂) (mul_nonneg (k0 a₁) (k0 a₂))
    simp only [← he₁, ← he₂] at t
    rw [← o] at t
    have u : ∑ a₁, ∑ a₂, L.key a₁ * L.key a₂ * (6 * (2 * e₁ a + e₁ a₂ + e₂ a₂ + e₂ a₁ + e₁ a₁)) =
        12 * e₁ a + 12 * ∑ b, L.key b * e₁ b + 12 * ∑ b, L.key b * e₂ b := by
      have : ∀ a₁ a₂, L.key a₁ * L.key a₂ * (6 * (2 * e₁ a + e₁ a₂ + e₂ a₂ + e₂ a₁ + e₁ a₁)) =
          L.key a₁ * (6 * (L.key a₂ * e₁ a₂) + 6 * (L.key a₂ * e₂ a₂)) +
            L.key a₂ * (L.key a₁ * (12 * e₁ a) + 6 * (L.key a₁ * e₁ a₁) + 6 * (L.key a₁ * e₂ a₁)) := fun _ _ => by ring
      simp only [this, sum_add_distrib, ← mul_sum, ← sum_mul, k1]; ring
    rw [u] at t
    have := mul_le_mul_of_nonneg_left (show ∑ ω, √(L.pass a ω) ^ 2 - ∑ ω, L.avgK id (fun ω => √(L.pass a ω)) ω ^ 2 ≤
      6 * e₁ a + 12 * E by linarith) (Nat.cast_nonneg (α := ℝ) m)
    linarith
  rw [L.rate_eq]
  refine (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (one a) (k0 a)).trans ?_
  have : ∀ a, L.key a * (m * (6 * e₁ a + 12 * E) + L.box.card * ∑ d, L.walk m d ^ 2) =
      6 * m * (L.key a * e₁ a) + L.key a * (12 * m * E + L.box.card * ∑ d, L.walk m d ^ 2) := fun a => by ring
  simp only [this, sum_add_distrib, ← mul_sum, ← sum_mul, k1]
  nlinarith [Nat.cast_nonneg (α := ℝ) m]

theorem claimNoKeyFreeExact : ClaimNoKeyFreeExact := by
  intro G K R _ _ _ _ _ L S₁ S₂ hk h₁ h₂
  classical
  set Γ := AddSubgroup.closure {d | ∃ a a', d = L.shift a - L.shift a'}
  have z : ∀ {see : G × G × R → G} {S}, L.err see S = 0 → ∀ b,
      ∑ ω, (√(L.pass b ω) - √(S (see ω) ω.2.2 (L.resp b ω))) ^ 2 = 0 := fun h b =>
    (mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun a _ => mul_nonneg (hk a).le
      (sum_nonneg fun _ _ => sq_nonneg _)).1 h b (mem_univ b))).resolve_left (hk b).ne'
  have inv : ∀ a, ∀ d ∈ Γ, ∀ ω, √(L.pass a (mv (-d) d ω)) = √(L.pass a ω) := fun a d hd => by
    induction hd using AddSubgroup.closure_induction with
    | mem d hd =>
      obtain ⟨a₁, a₂, rfl⟩ := hd
      intro ω
      have := L.six S₁ S₂ a a₁ a₂
      simp only [z h₁, z h₂, mul_zero, add_zero] at this
      have := (sum_eq_zero_iff_of_nonneg fun ω _ => sq_nonneg _).1
        (le_antisymm this (sum_nonneg fun _ _ => sq_nonneg _)) ω (mem_univ ω)
      rw [neg_sub]; exact (sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)).symm
    | zero => intro ω; simp [mv_apply]
    | add d e _ _ hd he => intro ω; rw [neg_add, ← mv_mv, he, hd]
    | neg d _ hd => intro ω; rw [← hd (mv (- -d) (-d) ω), mv_mv]; simp [mv_apply]
  have cnt : ∑ d, (if d ∈ Γ then (1 : ℝ) else 0) = Nat.card Γ := by
    rw [sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have c0 : (0 : ℝ) < Nat.card Γ := by exact_mod_cast Nat.card_pos
  rw [L.rate_eq, sum_mul, ← one_mul (L.box.card : ℝ), ← L.key_prob.2, sum_mul]
  refine sum_le_sum fun a _ => ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (le_of_mul_le_mul_right ?_ c0) (hk a).le
  have b := L.spread_le a fun d => if d ∈ Γ then 1 else 0
  have e : ∀ ω, spread (fun d => if d ∈ Γ then 1 else 0) (fun ω => √(L.pass a ω)) ω = Nat.card Γ * √(L.pass a ω) :=
    fun ω => by
      rw [← cnt, sum_mul]
      exact sum_congr rfl fun d _ => by
        beta_reduce; split_ifs with h; exacts [by rw [inv a d h], by simp]
  simp only [e, mul_pow, ← mul_sum, ite_pow, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, cnt] at b
  linarith

end LowerBounds.Joint
