import LookupBox.BuildRelation
import Mathlib.Analysis.InnerProductSpace.PiL2
/-! The norm bound beta of the build identity, over any finite family of complex embeddings. -/
open Finset Matrix
namespace LookupBox.BuildRelation
variable {A ρ ι κ Ω I : Type*} [CommRing A] [Fintype ρ] [Fintype ι] [Fintype κ] [Fintype Ω] [Fintype I] (φ : Ω → A →+* ℂ)

/-- n times the squared coefficient norm (Parseval). -/
noncomputable def nsq (z : A) : ℝ := ∑ ω, ‖φ ω z‖ ^ 2
theorem nsq_nonneg (z : A) : 0 ≤ nsq φ z := sum_nonneg fun _ _ => sq_nonneg _
theorem nn {J : Type*} (s : Finset J) (x : J → A) : 0 ≤ ∑ j ∈ s, nsq φ (x j) := sum_nonneg fun _ _ => nsq_nonneg φ _
theorem nsq_neg (z : A) : nsq φ (-z) = nsq φ z := by simp [nsq]

theorem nsq_ip {J : Type*} (s : Finset J) (d x : J → A) (a : ℝ) (h : ∀ ω, ∑ j ∈ s, ‖φ ω (d j)‖ ^ 2 ≤ a) :
    nsq φ (∑ j ∈ s, d j * x j) ≤ a * ∑ j ∈ s, nsq φ (x j) := by
  unfold nsq
  rw [sum_comm, mul_sum]
  refine sum_le_sum fun ω _ => ?_
  have h1 : ‖φ ω (∑ j ∈ s, d j * x j)‖ ≤ ∑ j ∈ s, ‖φ ω (d j)‖ * ‖φ ω (x j)‖ := by
    rw [map_sum]; exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => by rw [map_mul, norm_mul])
  exact ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (sum_mul_sq_le_sq_mul_sq ..)).trans
    (mul_le_mul_of_nonneg_right (h ω) (sum_nonneg fun _ _ => sq_nonneg _))

theorem join {f g : I → A} {a b x y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hf : ∑ i, nsq φ (f i) ≤ a * x) (hg : ∑ i, nsq φ (g i) ≤ b * y) : ∑ i, nsq φ (f i + g i) ≤ (a + b) * (x + y) := by
  let v (f : I → A) : EuclideanSpace ℂ (I × Ω) := WithLp.toLp 2 fun p => φ p.2 (f p.1)
  have e (f : I → A) : ∑ i, nsq φ (f i) = ‖v f‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]; rfl
  have s : v (fun i => f i + g i) = v f + v g := by ext p; simp [v]
  rw [e] at hf hg
  rw [e fun i => f i + g i, s]
  have F := norm_nonneg (v f); have G := norm_nonneg (v g)
  have : 2 * ‖v f‖ * ‖v g‖ ≤ a * y + b * x := by
    refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    nlinarith [mul_le_mul hf hg (sq_nonneg _) (mul_nonneg ha hx), sq_nonneg (a * y - b * x)]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (v f) (v g)) 2]

theorem tri {f g : I → A} {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x)
    (hf : ∑ i, nsq φ (f i) ≤ a ^ 2 * x) (hg : ∑ i, nsq φ (g i) ≤ b ^ 2 * x) : ∑ i, nsq φ (f i + g i) ≤ (a + b) ^ 2 * x := by
  have := join φ ha hb (mul_nonneg ha hx) (mul_nonneg hb hx) (hf.trans_eq (by ring)) (hg.trans_eq (by ring))
  exact this.trans_eq (by ring)

/-- l2 ranges of the chain words of a block. -/
structure RngC (b : Blk A ρ ι κ) (n1 nr : ℝ) : Prop where
  d1 : ∀ h l j, nsq φ (b.d1 h l j) ≤ n1
  r1 : ∀ h l, nsq φ (b.r1 h l) ≤ nr
/-- Bounds at every root on the ring words of a block. -/
structure RngR (b : Blk A ρ ι κ) (td t : ℝ) : Prop where
  dA : ∀ ω j, ‖φ ω (b.dA j)‖ ≤ td
  dB : ∀ ω j, ‖φ ω (b.dB j)‖ ≤ td
  dS : ∀ ω j, ‖φ ω (b.dS j)‖ ≤ td
  rA : ∀ ω, ‖φ ω b.rA‖ ≤ t
  rB : ∀ ω, ‖φ ω b.rB‖ ≤ t
  rS : ∀ ω, ‖φ ω b.rS‖ ≤ t

theorem sup_sum {J : Type*} (s : Finset J) (x : J → ℝ) {t : ℝ} (h0 : ∀ j, 0 ≤ x j) (h : ∀ j, x j ≤ t) : ∑ j ∈ s, x j ^ 2 ≤ #s * t ^ 2 := by
  rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun j _ => pow_le_pow_left₀ (h0 j) (h j) 2
theorem wt_le {f w : I → ℝ} {K c : ℝ} (hK : ∑ i, w i ≤ K) (hc : 0 ≤ c) (h : ∀ i, f i ≤ w i * c) : ∑ i, f i ≤ K * c :=
  (sum_le_sum fun i _ => h i).trans (by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hK hc)
theorem all_le {f : I → ℝ} {K c : ℝ} (hK : Fintype.card I ≤ K) (hc : 0 ≤ c) (h : ∀ i, f i ≤ c) : ∑ i, f i ≤ K * c :=
  wt_le (w := fun _ => 1) (by simpa using hK) hc (by simpa using h)
theorem nsq_mul {r z : A} {c : ℝ} (h : ∀ ω, ‖φ ω r‖ ^ 2 ≤ c) : nsq φ (r * z) ≤ c * nsq φ z := by
  simpa using nsq_ip φ {()} (fun _ => r) (fun _ => z) c (by simpa using h)

/-- The blocks read under one key set. Block b sits at place i b of its group B b, u b blocks follow it; tb, tI name views;
    wt b = (number of chains summed in b)^2; bD = 2^14 max(entries of a view). -/
structure Hyp {Θ : Type*} [DecidableEq Θ] (a : Aut A) (B : I → ℕ → Blk A ρ ι κ) (i : I → ℕ) (rM : I → A) (tb : ρ → Θ) (tI : I → Θ)
    (wt : I → ℝ) (K Kw n1 nr td t tM bD : ℝ) : Prop where
  hτ : ∀ z, nsq φ (a.τ z) = nsq φ z
  hat0 : ∀ ω z, ∑ p ∈ univ ×ˢ range a.T, ‖φ ω (a.at p.1 p.2 z)‖ ^ 2 ≤ nsq φ z
  hat1 : ∀ ω z, ∑ p ∈ univ ×ˢ range a.T, ‖φ ω (a.at p.1 (p.2 + 1) z)‖ ^ 2 ≤ nsq φ z
  pos : 0 ≤ Kw ∧ 0 ≤ n1 ∧ 0 ≤ nr ∧ 0 ≤ t ∧ 0 ≤ bD
  hK : Fintype.card I ≤ K
  hKw : ∑ b, wt b ≤ Kw
  C : ∀ b, RngC φ (B b (i b)) (wt b * n1) (wt b * nr)
  R : ∀ b j, RngR φ (B b j) td t
  hM : ∀ b ω, ‖φ ω (rM b)‖ ≤ tM
  hD : ∀ b j, tb j ≠ tI b → (B b (i b)).D j = 0
  hF : ∀ θ, ∑ b with tI b = θ, ∑ j with tb j = θ, nsq φ ((B b (i b)).D j) ≤ Fintype.card Ω * bD

section
variable {φ} {Θ : Type*} [Fintype Θ] [DecidableEq Θ] [Nonempty Ω] {a : Aut A} {B : I → ℕ → Blk A ρ ι κ} {i : I → ℕ} {rM : I → A}
  {tb : ρ → Θ} {tI : I → Θ} {wt : I → ℝ} {K Kw n1 nr td t tM bD : ℝ} (H : Hyp φ a B i rM tb tI wt K Kw n1 nr td t tM bD)
include H
set_option linter.unusedSectionVars false

theorem Hyp.K0 : 0 ≤ K := (Nat.cast_nonneg _).trans H.hK
theorem Hyp.rows (e : ρ → A) (he : ∀ j ω ω', ‖φ ω (e j)‖ = ‖φ ω' (e j)‖) : ∑ b, nsq φ ((B b (i b)).D ⬝ᵥ e) ≤ bD * ∑ j, nsq φ (e j) := by
  have n0 : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have c (j ω) : ‖φ ω (e j)‖ ^ 2 = nsq φ (e j) / Fintype.card Ω := by
    rw [eq_div_iff n0.ne', nsq, sum_congr rfl fun ω' _ => congrArg (· ^ 2) (he j ω' ω)]; simp [mul_comm]
  rw [← sum_fiberwise univ tI, ← sum_fiberwise univ tb, mul_sum]
  refine sum_le_sum fun θ _ => ?_
  have : ∀ b ∈ ({b | tI b = θ} : Finset I), nsq φ ((B b (i b)).D ⬝ᵥ e) ≤
      (∑ j with tb j = θ, nsq φ (e j)) / Fintype.card Ω * ∑ j with tb j = θ, nsq φ ((B b (i b)).D j) := fun b m => by
    have : (B b (i b)).D ⬝ᵥ e = ∑ j with tb j = θ, e j * (B b (i b)).D j := by
      rw [sum_filter, dotProduct]
      exact sum_congr rfl fun j _ => by
        split
        · exact mul_comm ..
        · next h => rw [H.hD b j ((mem_filter.1 m).2 ▸ h), zero_mul]
    rw [this]; exact nsq_ip φ _ _ _ _ fun ω => by simp only [c, sum_div, le_refl]
  refine (sum_le_sum this).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (H.hF θ) (div_nonneg (nn φ ..) n0.le)).trans_eq (by field_simp)

theorem Hyp.U (e : ι → A) : ∑ b, nsq φ (∑ p ∈ univ ×ˢ range a.T, (B b (i b)).d1 p.1 p.2 ⬝ᵥ fun j => a.at p.1 p.2 (e j)) ≤
    Kw * (Fintype.card ι * (2 * a.T) * n1) * ∑ j, nsq φ (e j) := by
  have := H.pos.2.1
  rw [mul_assoc]
  refine wt_le H.hKw (mul_nonneg (by positivity) (nn φ ..)) fun b => ?_
  have := nsq_ip φ ((univ ×ˢ range a.T) ×ˢ univ) (fun p : (Bool × ℕ) × ι => a.at p.1.1 p.1.2 (e p.2))
    (fun p => (B b (i b)).d1 p.1.1 p.1.2 p.2) (∑ j, nsq φ (e j)) fun ω => by
      rw [sum_product_right]; exact sum_le_sum fun j _ => H.hat0 ω (e j)
  rw [sum_product] at this
  simp only [dotProduct, mul_comm ((B b (i b)).d1 _ _ _)]
  refine this.trans ?_
  rw [mul_comm, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (nn φ ..)
  refine (sum_le_card_nsmul _ _ _ fun p _ => (H.C b).d1 ..).trans_eq ?_
  simp; ring

theorem Hyp.shift_sum_bound (s : A) : ∑ b, nsq φ (-∑ p ∈ univ ×ˢ range a.T, (B b (i b)).r1 p.1 p.2 * a.at p.1 (p.2+1) s) ≤
    (√Kw * √(2 * a.T * nr)) ^ 2 * nsq φ s := by
  have := H.pos.2.2.1
  rw [mul_pow, Real.sq_sqrt H.pos.1, Real.sq_sqrt (by positivity), mul_assoc]
  refine wt_le H.hKw (mul_nonneg (by positivity) (nsq_nonneg φ _)) fun b => ?_
  simp only [nsq_neg, mul_comm ((B b (i b)).r1 _ _)]
  refine (nsq_ip φ _ _ _ _ (H.hat1 · s)).trans ?_
  rw [mul_comm, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (nsq_nonneg φ _)
  exact (sum_le_card_nsmul _ _ _ fun p _ => (H.C b).r1 ..).trans_eq (by simp; ring)

theorem Hyp.ring1 (d : I → κ → A) (hd : ∀ b ω j, ‖φ ω (d b j)‖ ≤ td) (x : κ → A) :
    ∑ b, nsq φ (d b ⬝ᵥ x) ≤ K * (Fintype.card κ * td ^ 2) * ∑ j, nsq φ (x j) := by
  rw [mul_assoc]
  exact all_le H.hK (mul_nonneg (by positivity) (nn φ ..)) fun b => nsq_ip φ _ _ _ _ fun ω => sup_sum _ _ (fun _ => norm_nonneg _) (hd b ω)

theorem Hyp.key2 (e : κ → A) : ∑ b, nsq φ ((B b (i b)).dA ⬝ᵥ (fun j => a.τ (e j)) + (B b (i b)).dB ⬝ᵥ e) ≤
    4 * (K * (Fintype.card κ * td ^ 2)) * ∑ j, nsq φ (e j) := by
  have := H.K0
  have h := join φ (by positivity) (by positivity) (nn φ ..) (nn φ ..) (H.ring1 _ (fun b => (H.R b (i b)).dA) fun j => a.τ (e j))
    (H.ring1 _ (fun b => (H.R b (i b)).dB) e)
  simp only [H.hτ] at h
  exact h.trans_eq (by ring)

/-- the three terms of E on s that are not share steps -/
theorem Hyp.Es (s : A) : ∑ b, nsq φ (-∑ p ∈ univ ×ˢ range a.T, (B b (i b)).r1 p.1 p.2 * a.at p.1 (p.2+1) s
    - (B b (i b)).rA * s - (B b (i b)).rB * a.τ s) ≤ (√Kw * √(2 * a.T * nr) + 2 * (√K * t)) ^ 2 * nsq φ s := by
  have := H.pos.2.2.2.1
  have q (r : I → A) (hr : ∀ b ω, ‖φ ω (r b)‖ ≤ t) (z : A) : ∑ b, nsq φ (-(r b * z)) ≤ (√K * t) ^ 2 * nsq φ z := by
    rw [mul_pow, Real.sq_sqrt H.K0, mul_assoc]
    exact all_le H.hK (mul_nonneg (sq_nonneg _) (nsq_nonneg φ _)) fun b =>
      (nsq_neg ..).trans_le (nsq_mul φ fun ω => pow_le_pow_left₀ (norm_nonneg _) (hr b ω) 2)
  have := tri φ (by positivity) (by positivity) (nsq_nonneg φ s) (tri φ (by positivity) (by positivity) (nsq_nonneg φ s) (H.shift_sum_bound s)
    (q _ (fun b => (H.R b (i b)).rA) s)) (H.hτ s ▸ q _ (fun b => (H.R b (i b)).rB) (a.τ s) :)
  simp only [sub_eq_add_neg]
  exact this.trans_eq (by ring)

/-- S_j meets one dropped part or one mask a block. -/
theorem Hyp.one (u : I → ℕ) (j : ℕ) {G : ℝ} (hG : #{b | u b = j} ≤ G) (S : ℕ → A) (hS : ∀ v ≠ j, S v = 0) :
    ∑ b, nsq φ (rM b * S (u b) - ∑ v ∈ range (u b), (B b (i b + v + 1)).rS * S v) ≤ (K * t ^ 2 + G * tM ^ 2) * nsq φ (S j) := by
  refine wt_le (w := fun b => t ^ 2 + if u b = j then tM ^ 2 else 0) ?_ (nsq_nonneg φ _) fun b => ?_
  · rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, card_univ]
    exact add_le_add (mul_le_mul_of_nonneg_right H.hK (sq_nonneg _)) (mul_le_mul_of_nonneg_right hG (sq_nonneg _))
  · rcases lt_trichotomy (u b) j with h | h | h
    · rw [hS _ h.ne, sum_eq_zero fun v m => by rw [hS v ((mem_range.1 m).trans h).ne, mul_zero], mul_zero, sub_zero]
      exact le_of_eq_of_le (by simp [nsq]) (mul_nonneg (by positivity) (nsq_nonneg φ _))
    · rw [sum_eq_zero fun v m => by rw [hS v ((mem_range.1 m).trans_eq h).ne, mul_zero], sub_zero, ite_eq_left h, h]
      exact nsq_mul φ fun ω => (pow_le_pow_left₀ (norm_nonneg _) (H.hM b ω) 2).trans (le_add_of_nonneg_left (sq_nonneg _))
    · rw [hS _ h.ne', sum_eq_single_of_mem j (mem_range.2 h) fun v _ c => by rw [hS v c, mul_zero], mul_zero, zero_sub, nsq_neg,
        ite_eq_right h.ne', add_zero]
      exact nsq_mul φ fun ω => pow_le_pow_left₀ (norm_nonneg _) ((H.R ..).rS ω) 2

/-- Norm, the hop of s: the part of N on s and on the errors of rows, key 1, key 2. G bounds the number of groups. -/
theorem Hyp.norm_s (u : I → ℕ) {G : ℝ} (hG : #{b | u b = 0} ≤ G) (S : ℕ → A) (hS : ∀ v ≠ 0, S v = 0) (e1 : ρ → A) (e2 : ι → A) (e3 : κ → A)
    (he : ∀ j ω ω', ‖φ ω (e1 j)‖ = ‖φ ω' (e1 j)‖) :
    ∑ b, nsq φ (M a (B b) (i b) (u b) (e1, e2, e3, 0, 0) + E a (B b) (rM b) (i b) (u b) S) ≤
      (bD + Kw * (Fintype.card ι * (2 * a.T) * n1) + 4 * (K * (Fintype.card κ * td ^ 2))
        + (√Kw * √(2 * a.T * nr) + 2 * (√K * t) + √(K * t ^ 2 + G * tM ^ 2)) ^ 2)
      * (∑ j, nsq φ (e1 j) + ∑ j, nsq φ (e2 j) + ∑ j, nsq φ (e3 j) + nsq φ (S 0)) := by
  obtain ⟨_, _, _, _, hb⟩ := H.pos
  have := H.K0
  have G0 : 0 ≤ G := (Nat.cast_nonneg _).trans hG
  have p := tri φ (by positivity) (Real.sqrt_nonneg (K * t ^ 2 + G * tM ^ 2)) (nsq_nonneg φ _) (H.Es (S 0))
    ((H.one u 0 hG S hS).trans_eq (by rw [Real.sq_sqrt (by positivity)]))
  have z2 := add_nonneg (nn φ univ e1) (nn φ univ e2)
  have := join φ (by positivity) (by positivity) (add_nonneg z2 (nn φ univ e3)) (nsq_nonneg φ _) (join φ (by positivity) (by positivity) z2 (nn φ ..)
    (join φ hb (by positivity) (nn φ ..) (nn φ ..) (H.rows e1 he) (H.U e2)) (H.key2 e3)) p
  exact (le_of_eq (sum_congr rfl fun b _ => congrArg _ (by simp [M, E]))).trans this

/-- The hop of S_j, j >= 1: the part of N on S_j and on the errors of ys_j, yz_j. -/
theorem Hyp.norm_S (u : I → ℕ) (j : ℕ) {G : ℝ} (hG : #{b | u b = j + 1} ≤ G) (S : ℕ → A) (hS : ∀ v ≠ j + 1, S v = 0) (es ez : κ → A) :
    ∑ b, nsq φ (M a (B b) (i b) (u b) (0, 0, 0, Pi.single (j+1) es, Pi.single (j+1) ez) + E a (B b) (rM b) (i b) (u b) S) ≤
      (2 * (K * (Fintype.card κ * td ^ 2)) + (K * t ^ 2 + G * tM ^ 2)) * (∑ c, nsq φ (es c) + ∑ c, nsq φ (ez c) + nsq φ (S (j+1))) := by
  have := H.K0
  have G0 : 0 ≤ G := (Nat.cast_nonneg _).trans hG
  have p (d : I → ℕ → κ → A) (hd : ∀ b v ω c, ‖φ ω (d b v c)‖ ≤ td) (x : κ → A) :
      ∑ b, nsq φ (∑ v ∈ range (u b), d b v ⬝ᵥ (Pi.single (j+1) x : ℕ → κ → A) (v+1)) ≤ K * (Fintype.card κ * td ^ 2) * ∑ c, nsq φ (x c) := by
    refine le_of_eq_of_le (sum_congr rfl fun b _ => congrArg _ ?_) (H.ring1 (fun b => if j < u b then d b j else 0) (fun b ω c => ?_) x)
    · simp [Pi.single_apply, apply_ite (dotProduct _), apply_ite (dotProduct · x)]
    · split
      · exact hd ..
      · simpa using (norm_nonneg _).trans (hd b 0 ω c)
  have := join φ (by positivity) (by positivity) (add_nonneg (nn φ ..) (nn φ ..)) (nsq_nonneg φ _)
    (join φ (by positivity) (by positivity) (nn φ ..) (nn φ ..) (p _ (fun b v => (H.R b (i b + v + 1)).dS) es)
      (p _ (fun b v => (H.R b (i b + v + 1)).dB) ez)) (H.one u (j+1) hG S hS)
  refine (le_of_eq (sum_congr rfl fun b _ => congrArg _ ?_)).trans (this.trans_eq (by ring))
  simp [M, E, hS 0, dotProduct]

end

end LookupBox.BuildRelation
