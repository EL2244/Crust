import Ml87.Glaze.Centred.JointTest.Proof.Share.RestsCode
-- A copy of `Glaze.Centred.JointTest.Proof.Share.RestsSums` at the constants of ML-DSA-87.
/-! # The remainder in numbers: what the program sums -/
namespace JointTest.Share.Rest
open Finset

theorem Iic_nat (n : ℕ) : Iic n = range (n + 1) := by ext; simp [Nat.lt_succ_iff]
theorem sum_Iic₂ {M : Type} [AddCommMonoid M] (x : N2) (f : N2 → M) :
    ∑ y ∈ Iic x, f y = ∑ i ∈ range (x.1 + 1), ∑ j ∈ range (x.2 + 1), f (i, j) := by
  rw [← sum_product', show Iic x = range (x.1 + 1) ×ˢ range (x.2 + 1) by ext; simp [Nat.lt_succ_iff, Prod.le_def]]
theorem Iic_pi {A : Type} [PartialOrder A] [DecidableEq A] [LocallyFiniteOrderBot A] (x : Fin 5 → A) :
    Iic x = Fintype.piFinset fun i => Iic (x i) := by ext; simp [Pi.le_def]

/-- The weight, with the pairs as a part of the degree. -/
def wt (μ a : ℕ) (β β' η r : N2) : ℕ := if η.1 = η.2 then weight μ a β β' η.1 r else 0
theorem inner_eq (b μ a β β' r) : inner b μ a β β' r = ∑ η ∈ Iic r, wt μ a β β' η (r - η) * (2 ^ b) ^ ((r - η).1 + (r - η).2) := by
  rw [inner, nsum_eq, sum_Iic₂]
  refine sum_congr rfl fun m _ => ?_
  simp only [wt, ite_mul, zero_mul, sum_ite_eq, mem_range, Nat.lt_succ_iff, Nat.shiftLeft_eq, pow_mul]
  rfl
theorem wt_zero {μ a} (h : (wick μ).getD a 0 = 0) (β β' η r) : wt μ a β β' η r = 0 := by simp only [wt, weight, h, zero_mul, ite_self]

/-- A choice at one root: the power, the two blocks together, the first block, and the pairs. -/
abbrev Ch := Σ _ : (Σ _ : (Σ _ : ℕ, N2), N2), N2
def choices (μ : ℕ) : Finset Ch :=
  (((Iic (2 * μ)).sigma fun a => Iic (a, a)).sigma fun p => Iic p.2).sigma fun q => Iic ((q.1.1, q.1.1) - q.1.2)
namespace Ch
variable (c : Ch)
def fst : N2 := c.1.2
def snd : N2 := c.1.1.2 - c.1.2
def rest : N2 := (c.1.1.1, c.1.1.1) - c.1.1.2 - c.2
def key : ℕ := c.rest.1 + c.rest.2 + (21 * (c.fst.1 + c.fst.2) + 441 * (c.snd.1 + c.snd.2))
def mass (s : Bool) (μ : ℕ) : ℕ := if Fits s c.fst c.snd then wt μ c.1.1.1 c.fst c.snd c.2 c.rest else 0
end Ch
theorem tot_table (s b μ ψ) : tot ψ (table s b μ) = ∑ c ∈ choices μ, ψ (kind c.fst c.snd) * (c.mass s μ * (2 ^ b) ^ c.key) := by
  let F (a : ℕ) (γ β : N2) : ℕ := ψ (kind β (γ - β)) * (if Fits s β (γ - β) then
    inner b μ a β (γ - β) ((a, a) - γ) <<< (b * (21 * (β.1 + β.2) + 441 * ((γ - β).1 + (γ - β).2))) else 0)
  have e (a γ β) : F a γ β = ∑ η ∈ Iic ((a, a) - γ), let c : Ch := ⟨⟨⟨a, γ⟩, β⟩, η⟩
      ψ (kind c.fst c.snd) * (c.mass s μ * (2 ^ b) ^ c.key) := by
    simp only [F, Ch.mass, Ch.key, Ch.fst, Ch.snd, Ch.rest, ← mul_sum]
    by_cases h : Fits s β (γ - β)
    · simp only [h, if_true, inner_eq, Nat.shiftLeft_eq, pow_mul, sum_mul, pow_add (2 ^ b) (_ + _) (_ + _), mul_assoc]
    · simp [h]
  rw [table, tot_loop ψ (δ := fun a => ∑ γ ∈ Iic (a, a), ∑ β ∈ Iic γ, F a γ β) fun a l => ?_]
  · simp only [choices, sum_sigma, e, Iic_nat, tot, add_zero]
  cases h : Nat.beq ((wick μ).getD a 0) 0
  · rw [cond_false, sum_Iic₂]
    refine tot_loop ψ (fun γ₁ l => tot_loop ψ (fun γ₂ l => ?_) _ _) _ _
    rw [sum_Iic₂]
    refine tot_loop ψ (fun β₁ l => tot_loop ψ (fun β₂ l => ?_) _ _) _ _
    exact tot_put ..
  · simp [e, Ch.mass, wt_zero (Nat.eq_of_beq_eq_true h)]
theorem single_eq (b μ) : single b μ = ∑ c ∈ (Iic (2 * μ)).sigma fun a => Iic (a, a),
    wt μ c.1 (0, 0) (0, 0) c.2 ((c.1, c.1) - c.2) * (2 ^ b) ^ (((c.1, c.1) - c.2).1 + ((c.1, c.1) - c.2).2) := by
  simp only [single, nsum_eq, sum_sigma, inner_eq, Iic_nat]

theorem regroup (μ : Fin 5 → ℕ) (Φ : (Fin 5 → ℕ) → Deg → Deg → Deg → ℝ) :
    ∑ a ∈ Iic fun i => 2 * μ i, ∑ γ ∈ Iic (diag a), ∑ β ∈ Iic γ, ∑ η ∈ Iic (diag a - γ), Φ a γ β η =
      ∑ z ∈ Fintype.piFinset fun i => choices (μ i),
        Φ (fun i => (z i).1.1.1) (fun i => (z i).1.1.2) (fun i => (z i).1.2) fun i => (z i).2 := by
  simp only [Iic_pi]
  exact (pi_sigma _ (fun a => Iic (a, a)) _).trans ((pi_sigma _ (fun p : Σ _ : ℕ, N2 => Iic p.2) fun p β =>
    ∑ η ∈ Fintype.piFinset fun i => Iic (((p i).1, (p i).1) - (p i).2), Φ (fun i => (p i).1) (fun i => (p i).2) β η).trans
      (pi_sigma _ (fun q : Σ _ : (Σ _ : ℕ, N2), N2 => Iic ((q.1.1, q.1.1) - q.1.2)) fun q η =>
        Φ (fun i => (q i).1.1) (fun i => (q i).1.2) (fun i => (q i).2) η))

/-- A sum that reads only the places is read off the digits. -/
theorem read_le {ι T : Type} (s : Finset ι) (G key : ι → ℕ) (p : ι → T) (K : Finset T) (e : T → ℕ) (F : T → ℝ) (F0 : ∀ k, 0 ≤ F k) {b : ℕ}
    (at_ : ∀ z ∈ s, p z ∈ K ∧ key z = e (p z)) (small : ∑ z ∈ s, G z < 2 ^ b) :
    ∑ z ∈ s, G z * F (p z) ≤ ∑ k ∈ K, F k * dig b (∑ z ∈ s, G z * (2 ^ b) ^ key z) (e k) := by
  simp only [dig, Nat.shiftRight_eq_div_pow, pow_mul, digit s G key small, sum_filter, Nat.cast_sum, mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun z hz => le_trans ?_ (single_le_sum (fun k _ => mul_nonneg (F0 k) (Nat.cast_nonneg _)) (at_ z hz).1)
  rw [if_pos (at_ z hz).2, mul_comm]
theorem part_eq : ∀ n < 21, part n = parts.getD n 0 := by
  have check : ∀ n < 21, parts.getD n 0 = if n = 0 then 1 else qsum (fun j => (n - 1).choose j * big (j + 1) * parts.getD (n - 1 - j) 0) n := by
    decide +kernel
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro h
    rw [part, check n h, qsum_eq, sum_attach (range n) fun j => (n - 1).choose j * big (j + 1) * part (n - 1 - j)]
    split_ifs with z
    · rfl
    · exact sum_congr rfl fun j _ => by rw [ih _ (by omega) (by omega)]
theorem parts_nonneg (n : ℕ) : 0 ≤ parts.getD n 0 := by
  have : ∀ x ∈ parts, 0 ≤ x := by decide +kernel
  rw [List.getD_eq_getElem?_getD]
  cases h : parts[n]? with
  | none => exact le_rfl
  | some x => exact this x (List.mem_of_getElem? h)
theorem big_nonneg (n : ℕ) : 0 ≤ big n := by
  unfold big omega
  split_ifs
  · split <;> norm_num
  · exact le_rfl
/-- The weight lies above its real value. -/
theorem le_weight (μ a β β' m r) : ((wick μ).getD a 0 : ℝ) * fac (a, a) * (14 ^ m / m.factorial) / (fac β * fac β' * fac r) ≤ weight μ a β β' m r := by
  have f (x : N2) : 0 < fac x := Nat.mul_pos x.1.factorial_pos x.2.factorial_pos
  have d0 : 0 < fac β * fac β' * m.factorial * fac r := by have := f β; have := f β'; have := f r; have := m.factorial_pos; positivity
  have up : fac (a, a) ≤ (fac (a, a) + (fac β * fac β' * m.factorial * fac r - 1)) / (fac β * fac β' * m.factorial * fac r) *
      (fac β * fac β' * m.factorial * fac r) := by
    generalize fac β * fac β' * m.factorial * fac r = d at d0
    have := Nat.lt_div_mul_add (a := fac (a, a) + (d - 1)) d0
    omega
  rw [weight]
  generalize (fac (a, a) + (fac β * fac β' * m.factorial * fac r - 1)) / (fac β * fac β' * m.factorial * fac r) = t at up
  have up' : (fac (a, a) : ℝ) ≤ t * (fac β * fac β' * m.factorial * fac r) := by exact_mod_cast up
  have : (0 : ℝ) < fac β := by exact_mod_cast f β
  have : (0 : ℝ) < fac β' := by exact_mod_cast f β'
  have : (0 : ℝ) < fac r := by exact_mod_cast f r
  have : (0 : ℝ) < m.factorial := by exact_mod_cast m.factorial_pos
  push_cast
  rw [mul_div_assoc', div_div, div_le_iff₀ (by positivity)]
  calc _ = ((wick μ).getD a 0 : ℝ) * 14 ^ m * fac (a, a) := by ring
    _ ≤ ((wick μ).getD a 0 : ℝ) * 14 ^ m * (t * (fac β * fac β' * m.factorial * fac r)) := by gcongr
    _ = _ := by ring

end JointTest.Share.Rest
