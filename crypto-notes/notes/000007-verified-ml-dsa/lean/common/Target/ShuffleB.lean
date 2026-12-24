import Target.ShuffleA
/-! Many rounds: the potential of the weight contracts. -/
namespace MlDsa.Target.Sn
open Skel Skel.Dist Classical
open Problems (unifT)
open FinSum (FinT univ card)
variable {n : Nat} [NeZero n] {L : Type}

theorem shuffle_cons (ρ : Round n) (l : List (Round n)) (x : Fin n) : shuffle (ρ :: l) x = shuffle l (swapOr x ρ) := rfl
theorem shuffle_inj (l : List (Round n)) (a b : Fin n) (h : shuffle l a = shuffle l b) : a = b := by
  induction l generalizing a b with
  | nil => exact h
  | cons ρ l ih => exact swap_inj ρ a b (ih _ _ h)
theorem half_le {d t c : Rat} (hc : 0 < c) (h0 : 0 ≤ t) (h1 : t ≤ 1) : d * t ≤ d / 2 + (d * d / c + c) / 4 := by
  have u : c * c⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  have i : 0 ≤ c⁻¹ := Rat.le_of_lt (Rat.inv_pos.2 hc)
  have sq : ∀ a : Rat, 0 ≤ a * a := fun a => by
    rcases Rat.le_total (a := 0) (b := a) with h | h
    · exact Rat.mul_nonneg h h
    · have := Rat.mul_nonneg (a := -a) (b := -a) (by grind) (by grind); grind
  have a := Rat.mul_nonneg i (sq (d - c * (2 * t - 1)))
  have b := Rat.mul_nonneg (Rat.le_of_lt hc) (Rat.mul_nonneg h0 (show 0 ≤ 1 - t by grind))
  have e : c⁻¹ * ((d - c * (2 * t - 1)) * (d - c * (2 * t - 1))) =
      d * d * c⁻¹ - 2 * d * (2 * t - 1) + c * ((2 * t - 1) * (2 * t - 1)) := by grind
  rw [e] at a
  rw [Rat.div_def _ c]
  grind
theorem core (xs : List L) {r c : Rat} (hc : 0 < c) (hr : ((xs.length + n : Nat) : Rat) / (2 * n) ≤ r)
    {Φ : (L → Fin n) → Fin n → Rat} (loc : ∀ π π' a, (∀ x ∈ xs, π x = π' x) → Φ π a = Φ π' a) (h01 : ∀ π a, 0 ≤ Φ π a ∧ Φ π a ≤ 1)
    (R : Nat) (g : L → Fin n) (d : Fin n → Rat) (hd : ∀ x ∈ xs, d (g x) = 0) (h0 : lsum (univ (Fin n)) d = 0) :
    ((iid (unifT (Round n)) R).E fun l => lsum (univ (Fin n)) fun a => d a * Φ (fun x => shuffle l (g x)) (shuffle l a)) ≤
      (r ^ R * lsum (univ (Fin n)) (fun a => d a * d a) / c + n * c) / 4 := by
  have ln : ((univ (Fin n)).length : Rat) = n := congrArg _ (FinSum.card_fin n)
  have r0 : 0 ≤ r := Rat.le_trans (div_nonneg' Rat.natCast_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)) hr
  induction R generalizing g d with
  | zero =>
    rw [iid, E_pure, Rat.pow_zero, Rat.one_mul]
    refine Rat.le_trans (lsum_le (g := fun a => d a * (1 / 2) + (d a * d a * (c⁻¹ / 4) + c / 4)) fun a _ => ?_) ?_
    · have := half_le (d := d a) hc (h01 g a).1 (h01 g a).2
      rw [Rat.div_def _ c] at this
      show d a * Φ g a ≤ _
      grind
    · rw [lsum_add, lsum_add, lsum_mul_right, lsum_mul_right, lsum_const, h0, ln, Rat.div_def _ c]
      grind
  | succ R ih =>
    let Ψ := fun (π : L → Fin n) (a : Fin n) => (iid (unifT (Round n)) R).E fun l => Φ (fun x => shuffle l (π x)) (shuffle l a)
    have sw : ∀ (π : L → Fin n) (e : Fin n → Rat) (σ : Fin n → Fin n), ((iid (unifT (Round n)) R).E fun l =>
        lsum (univ (Fin n)) fun a => e a * Φ (fun x => shuffle l (π x)) (shuffle l (σ a))) =
        lsum (univ (Fin n)) fun a => e a * Ψ π (σ a) := fun π e σ => by
      rw [E_lsum]
      exact lsum_congr fun a _ => E_mul_left ..
    rw [iid, E_bind]
    simp only [E_map, shuffle_cons]
    rw [E_congr _ fun ρ => sw (fun x => swapOr (g x) ρ) d (swapOr · ρ),
      round_mean xs g d (Ψ := Ψ) fun π π' a e => E_congr _ fun l => loc _ _ _ fun x hx => by rw [e x hx]]
    have a := E_mono (unifT (Round n)) fun ρ => Rat.le_trans (le_of_eq' (sw (fun x => swapOr (g x) ρ) (next xs g d ρ) id).symm)
      (ih (fun x => swapOr (g x) ρ) (next xs g d ρ) (next_zero xs g d hd ρ) ((sum_same xs g d ρ).trans h0))
    refine Rat.le_trans a ?_
    have s0 : 0 ≤ lsum (univ (Fin n)) fun a => d a * d a := lsum_nonneg fun a _ => by
      rcases Rat.le_total (a := 0) (b := d a) with h | h
      · exact Rat.mul_nonneg h h
      · have := Rat.mul_nonneg (a := -d a) (b := -d a) (by grind) (by grind); grind
    have b := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (round_square xs g d hd h0) (Rat.mul_le_mul_of_nonneg_right hr s0))
      (Rat.mul_nonneg (Rat.pow_nonneg (n := R) r0) (Rat.le_of_lt (Rat.inv_pos.2 hc)))
    rw [E_congr _ (g := fun ρ => r ^ R * c⁻¹ / 4 * lsum (univ (Fin n)) (fun a => next xs g d ρ a * next xs g d ρ a) + n * c / 4)
      fun ρ => by rw [Rat.div_def _ c]; grind, E_add, E_mul_left, E_const, mass_one, Rat.pow_succ, Rat.div_def _ c]
    generalize (unifT (Round n)).E _ = y at b ⊢
    generalize lsum (univ (Fin n)) (fun a => d a * d a) = s at b ⊢
    generalize r ^ R = p at b ⊢
    grind

/-- The places that no point of xs holds under π. -/
noncomputable def free (xs : List L) (π : L → Fin n) : List (Fin n) := (univ (Fin n)).filter fun b => ¬ taken xs π b
theorem sum_free (xs : List (Fin n)) (l : List (Round n)) (φ : Fin n → Rat) :
    lsum (free xs (shuffle l)) φ = lsum (univ (Fin n)) fun a => if a ∈ xs then 0 else φ (shuffle l a) := by
  have f : ∀ (u : List (Fin n)) (p : Fin n → Prop), lsum (u.filter fun b => ¬ p b) φ = lsum u fun b => if p b then 0 else φ b := by
    intro u p
    induction u with
    | nil => rfl
    | cons b u ih => by_cases h : p b <;> simp [List.filter_cons, h, ← ih]
  rw [free, f, ← sum_inj (shuffle l) (shuffle_inj l)]
  refine lsum_congr fun a _ => ?_
  by_cases h : a ∈ xs
  · rw [if_pos h, if_pos ⟨a, h, rfl⟩]
  · rw [if_neg h, if_neg fun ⟨x, hx, e⟩ => h (shuffle_inj l _ _ e ▸ hx)]
/-- One more point: a uniform free place against the place that the rounds give. -/
theorem one_more (xs : List (Fin n)) {y : Fin n} (hy : y ∉ xs) {r c : Rat} (hc : 0 < c) (hr : ((xs.length + n : Nat) : Rat) / (2 * n) ≤ r)
    {Φ : (Fin n → Fin n) → Fin n → Rat} (loc : ∀ π π' a, (∀ x ∈ xs, π x = π' x) → Φ π a = Φ π' a) (h01 : ∀ π a, 0 ≤ Φ π a ∧ Φ π a ≤ 1)
    (R : Nat) : ((iid (unifT (Round n)) R).E fun l => (unif (free xs (shuffle l))).E (Φ (shuffle l))) ≤
      (iid (unifT (Round n)) R).E (fun l => Φ (shuffle l) (shuffle l y)) + (r ^ R / c + n * c) / 4 := by
  let m := lsum (univ (Fin n)) fun a => if a ∈ xs then (0 : Rat) else 1
  have m1 : 1 ≤ m := by
    have := le_lsum_of_mem (u := univ (Fin n)) (f := fun a => if a ∈ xs then (0 : Rat) else 1)
      (fun a _ => by split <;> decide) (FinSum.mem_univ y)
    rwa [if_neg hy] at this
  have u : m⁻¹ * m = 1 := Rat.inv_mul_cancel _ (by grind)
  have i0 : 0 ≤ m⁻¹ := inv_nonneg' (by grind)
  let d := fun a : Fin n => m⁻¹ * (if a ∈ xs then 0 else 1) - if y = a then 1 else 0
  have pt : ∀ φ : Fin n → Rat, lsum (univ (Fin n)) (fun a => d a * φ a) =
      m⁻¹ * lsum (univ (Fin n)) (fun a => if a ∈ xs then 0 else φ a) - φ y := fun φ => by
    rw [← lsum_ite_eq FinSum.nodup_univ (FinSum.mem_univ y) φ, ← lsum_mul_left, ← lsum_sub]
    exact lsum_congr fun a _ => by simp only [d]; split <;> split <;> grind
  have h0 : lsum (univ (Fin n)) d = 0 := by
    have := pt fun _ => 1
    simp only [Rat.mul_one] at this
    rw [this, u]; grind
  have s1 : lsum (univ (Fin n)) (fun a => d a * d a) ≤ 1 := by
    have z : lsum (univ (Fin n)) (fun a => if a ∈ xs then 0 else d a) = 0 := by
      rw [← h0]
      refine lsum_congr fun a _ => ?_
      split
      · next h => simp only [d, if_pos h, if_neg fun e : y = a => hy (e ▸ h)]; grind
      · rfl
    rw [pt, z]
    simp only [d, if_neg hy, if_true]
    grind
  have k := core xs hc hr loc h01 R id d (fun x hx => by
    simp only [d, id, if_pos hx, if_neg fun e : y = x => hy (e ▸ hx)]; grind) h0
  have e : ∀ l : List (Round n), (unif (free xs (shuffle l))).E (Φ (shuffle l)) = Φ (shuffle l) (shuffle l y) +
      lsum (univ (Fin n)) fun a => d a * Φ (fun x => shuffle l (id x)) (shuffle l a) := fun l => by
    have len : ((free xs (shuffle l)).length : Rat) = m := by
      have := sum_free xs l fun _ => 1
      rwa [lsum_const, Rat.mul_one] at this
    rw [E_unif, len, sum_free, pt fun a => Φ (fun x => shuffle l (id x)) (shuffle l a)]
    show _ = Φ (shuffle l) _ + (m⁻¹ * lsum _ (fun a => if a ∈ xs then 0 else Φ (shuffle l) _) - Φ (shuffle l) _)
    grind
  have r0 : 0 ≤ r := Rat.le_trans (div_nonneg' Rat.natCast_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)) hr
  have b := Rat.mul_le_mul_of_nonneg_left s1 (Rat.mul_nonneg (Rat.pow_nonneg (n := R) r0) (Rat.le_of_lt (Rat.inv_pos.2 hc)))
  rw [E_congr _ e, E_add]
  refine Rat.add_le_add_left.2 (Rat.le_trans k ?_)
  rw [Rat.div_def _ c, Rat.div_def _ c]
  generalize lsum (univ (Fin n)) (fun a => d a * d a) = s at b ⊢
  generalize r ^ R = p at b ⊢
  grind
end MlDsa.Target.Sn
