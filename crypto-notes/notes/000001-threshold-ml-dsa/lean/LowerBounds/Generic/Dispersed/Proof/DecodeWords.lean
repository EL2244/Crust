import LowerBounds.Generic.Dispersed.Proof.DecodeNear
/-! # True answers give the words -/
noncomputable section
namespace LowerBounds.Generic.Dispersed
open Classical Finset Common Matrix
namespace Params
variable {S : Signer} {F : Type} [Field F] [Fintype F] {ρ : Params S F} {E : ρ.Enc} (φ : Format)

/-- The bytes of an output. -/
def bytes (o : ρ.Output) : List F := List.ofFn o.1 ++ (List.ofFn fun e => List.ofFn (o.2 e)).flatten
omit [Field F] [Fintype F] in
theorem length_bytes (o : ρ.Output) : (bytes o).length = 3309 + 32 * ρ.extra := by
  simp only [bytes, List.length_append, List.length_ofFn, List.length_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_def,
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
omit [Fintype F] in
theorem bit_fill (h0 : ρ.byte 0 = 0) (o : ρ.Output) {u : ℕ} (hu : ρ.bits ≤ u) : ρ.bit o u = false := by
  have : (bytes o).length ≤ u / 8 := by rw [length_bytes]; unfold Wrap.bits at hu; omega
  change (ρ.byte ((bytes o).getD (u / 8) 0)).val.testBit (u % 8) = false
  rw [List.getD_eq_default _ _ this, h0]; simp

/-- The word `ω_(ν j)` of an output. -/
def word (o : ρ.Output) (ν j : ℕ) : ℕ := ∑ t ∈ range φ.κ, if ρ.bit o (φ.spot ν j t) then 2 ^ t else 0

omit [Field F] [Fintype F] in
theorem dot_sum {ι : Type} (s : Finset ι) (v : ι → Fin E.n → ZMod E.P) (k : Fin E.n → ZMod E.P) :
    E.dot (∑ t ∈ s, v t) k = ∑ t ∈ s, E.dot (v t) k := by
  simp only [FHE.dot, Finset.sum_apply, sum_mul]; exact sum_comm

variable {B' : ℕ} {d : ρ.Public E} {mu : Bytes} {A : Finset (Fin ρ.N)} {dk : Fin E.n → ZMod E.P} {o : ρ.Output}
omit [Fintype F] in
theorem packed_dot (h0 : ρ.byte 0 = 0) (hp : 0 < φ.p₀)
    (good : ∀ (s : ℕ) (u : Fin ρ.bits), ∃ e : ℤ, |e| ≤ B' ∧
      E.dot (E.eval (d.pk, d.eta, A, s) mu d.pub d.ct u) dk = (if ρ.bit o u then (s : ZMod E.P) else 0) + e) (ν j : ℕ) :
    ∃ X : ℤ, E.dot (packed φ d mu A ν j) dk = X ∧ |φ.p₀ * X - E.P * word φ o ν j| ≤ φ.p₀ * (φ.κ * (B' + 1)) := by
  have hp' : (0 : ℤ) < φ.p₀ := by exact_mod_cast hp
  have one : ∀ t, ∃ x : ℤ, E.dot (if h : φ.spot ν j t < ρ.bits then
        E.eval (d.pk, d.eta, A, scale (E := E) φ t) mu d.pub d.ct ⟨_, h⟩ else 0) dk = x ∧
      |φ.p₀ * x - E.P * (if ρ.bit o (φ.spot ν j t) then 2 ^ t else 0 : ℕ)| ≤ φ.p₀ * (B' + 1) := fun t => by
    by_cases h : φ.spot ν j t < ρ.bits
    · obtain ⟨e, he, hd⟩ := good (scale (E := E) φ t) ⟨_, h⟩
      have he' := mul_le_mul_of_nonneg_left he hp'.le
      refine ⟨(if ρ.bit o (φ.spot ν j t) then (scale (E := E) φ t : ℤ) else 0) + e, ?_, ?_⟩
      · rw [dif_pos h, hd]; split_ifs <;> simp
      · split_ifs
        · have := near_spec (2 ^ t * E.P) hp
          rw [show (φ.p₀ : ℤ) * ((scale (E := E) φ t : ℤ) + e) - E.P * (2 ^ t : ℕ) =
            φ.p₀ * e - (((2 ^ t * E.P : ℕ) : ℤ) - φ.p₀ * near (2 ^ t * E.P) φ.p₀) by rw [scale]; push_cast; ring]
          refine (abs_sub _ _).trans ?_
          rw [abs_mul, abs_of_pos hp']
          linarith
        · simp only [zero_add, Nat.cast_zero, mul_zero, sub_zero, abs_mul, abs_of_pos hp']
          linarith
    · refine ⟨0, by rw [dif_neg h]; simp [FHE.dot], ?_⟩
      rw [bit_fill h0 o (not_lt.1 h)]; simp
  choose x hx hx' using one
  refine ⟨∑ t ∈ range φ.κ, x t, ?_, ?_⟩
  · rw [packed, dot_sum, Int.cast_sum]; exact sum_congr rfl fun t _ => hx t
  · rw [word, Nat.cast_sum, mul_sum, mul_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun t _ => hx' t).trans (le_of_eq ?_))
    rw [sum_const, card_range, nsmul_eq_mul]; ring

theorem sum_lt {M : Type} [AddCommMonoid M] {g m : ℕ} (h : g ≤ m) (G : ℕ → M) :
    ∑ j : Fin m with j.val < g, G j = ∑ j : Fin g, G j := by
  rw [sum_filter, Fin.sum_univ_eq_sum_range (fun j => if j < g then G j else 0), Fin.sum_univ_eq_sum_range, ← sum_filter]
  congr 1; ext j; simp only [mem_filter, mem_range]; omega

omit [Field F] [Fintype F] in
/-- On dealt shares the values lie on one polynomial, with the decryptions as its top coefficients. -/
theorem value_eq (hg : φ.g ≤ ρ.gmax) {sh : Fin ρ.N → ρ.Shares E} (hsh : sh ∈ (ρ.deal E dk).support) (ν : ℕ) :
    ∃ c : Fin ρ.f → ZMod E.P, ∀ i, value φ d mu A (sh i) ν =
      ∑ j : Fin φ.g, E.dot (packed φ d mu A ν j) dk * ρ.alpha E i ^ (ρ.f + j.val) + ∑ l, c l * ρ.alpha E i ^ l.val := by
  obtain ⟨R, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hsh
  refine ⟨fun l => ∑ j : Fin ρ.gmax with j.val < φ.g, E.dot (packed φ d mu A ν j) (R j l), fun i => ?_⟩
  rw [← sum_lt hg fun j => E.dot (packed φ d mu A ν j) dk * ρ.alpha E i ^ (ρ.f + j), value]
  simp only [sum_mul]
  rw [sum_comm (s := univ), ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  simp only [FHE.dot, mul_add, sum_add_distrib, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm (s := (univ : Finset (Fin ρ.f)))]

omit [Fintype F] in
theorem words_eq {W : ℕ} (h0 : ρ.byte 0 = 0) (hd : ρ.Decodes E φ B' W)
    (good : ∀ (s : ℕ) (u : Fin ρ.bits), ∃ e : ℤ, |e| ≤ B' ∧
      E.dot (E.eval (d.pk, d.eta, A, s) mu d.pub d.ct u) dk = (if ρ.bit o u then (s : ZMod E.P) else 0) + e)
    {sh : Fin ρ.N → ρ.Shares E} (hsh : sh ∈ (ρ.deal E dk).support) {a : Fin (ρ.f + φ.g) → Fin ρ.N} (ha : StrictMono a)
    (e : Fin ρ.N → Fin φ.np → Fin (2 * φ.Bsm + 1)) (ν : Fin φ.np) (j : Fin φ.g) :
    ρ.words E φ a (fun t => send φ (value φ d mu A (sh (a t))) (e (a t)) ν) j = word φ o ν j := by
  obtain ⟨hN, hP, -, hg, hp, hκ, hNp, hbits, hW, b1, b2, b3⟩ := hd
  have := Fact.mk hp
  choose X hX hX' using fun j => packed_dot φ h0 hp.pos good ν j
  obtain ⟨c, hc⟩ := value_eq φ (d := d) (mu := mu) (A := A) hg hsh ν
  let n : Fin ρ.N → ℤ := fun i => (e i ν).val - φ.Bsm
  choose η hη hη' using fun i => lift_send φ.b (value φ d mu A (sh i) ν + (n i : ZMod E.P))
  have hM : 1 ≤ ρ.N / 2 := by omega
  have hpos : 0 < φ.np * φ.g * φ.κ := lt_of_lt_of_le (by unfold Wrap.bits; omega) hbits
  have hB : 1024 ≤ φ.Bsm := by
    refine le_trans ?_ b3
    have h1 : 0 < φ.g := j.pos
    have h2 : 0 < φ.κ := Nat.pos_of_mul_pos_left hpos
    have : 0 < φ.g * (ρ.N / 2) ^ (ρ.f + φ.g) * φ.κ * (B' + 1) := by positivity
    calc 1024 = 2 ^ 10 * 1 := by norm_num
      _ ≤ 2 ^ 10 * (φ.g * (ρ.N / 2) ^ (ρ.f + φ.g) * φ.κ * (B' + 1)) := Nat.mul_le_mul_left _ this
      _ = _ := by ring
  have digit : ∀ r : Fin φ.g, ((near (φ.p₀ * (∑ t ∈ places ρ.f r, (weight (window a r) (node ρ.N (a t)) : ZMod E.P) *
      (near (E.P * send φ (value φ d mu A (sh (a t))) (e (a t)) ν) (2 ^ φ.b) : ℕ)).val) E.P : ℕ) : ZMod φ.p₀) =
      (((theta a).map (Int.cast : ℤ → ZMod φ.p₀)) *ᵥ fun j => (word φ o ν j : ZMod φ.p₀)) r := fun r => by
    let w : Fin (ρ.f + φ.g) → ℤ := fun t => weight (window a r) (node ρ.N (a t))
    have dv : ∀ m, ∑ t ∈ places ρ.f r, w t * node ρ.N (a t) ^ m =
        if m < ρ.f then 0 else clear (window a r) * hom (window a r) (m - ρ.f) := fun m =>
      (sum_window ha r fun x => weight (window a r) x * x ^ m).symm.trans (divided _ _ m (card_window ha r))
    have th : ∀ j : Fin φ.g, theta a r j = ∑ t ∈ places ρ.f r, w t * node ρ.N (a t) ^ (ρ.f + j.val) := fun j => by
      rw [dv, if_neg (by omega), Nat.add_sub_cancel_left, theta]
    have hw : ∑ t ∈ places ρ.f r, |w t| ≤ W := by
      have := hW a ha r
      rw [sum_window ha r fun x => (weight (window a r) x).natAbs] at this
      simpa only [w, ← Int.natCast_natAbs, ← Nat.cast_sum, Nat.cast_le] using this
    have bound : ∀ (u : Fin (ρ.f + φ.g) → ℤ) (k C : ℤ), 0 ≤ k → 0 ≤ C → (∀ t, k * |u t| ≤ C) →
        k * |∑ t ∈ places ρ.f r, w t * u t| ≤ W * C := fun u k C hk hC hu =>
      calc _ ≤ k * ∑ t ∈ places ρ.f r, |w t * u t| := mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) hk
        _ ≤ ∑ t ∈ places ρ.f r, |w t| * C := by
          rw [mul_sum]
          exact sum_le_sum fun t _ => by
            rw [abs_mul, mul_left_comm]; exact mul_le_mul_of_nonneg_left (hu t) (abs_nonneg _)
        _ ≤ W * C := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hw hC
    let z : ℤ := ∑ j, theta a r j * X j + (∑ t ∈ places ρ.f r, w t * n (a t) + ∑ t ∈ places ρ.f r, w t * η (a t))
    have hz : ∑ t ∈ places ρ.f r, (weight (window a r) (node ρ.N (a t)) : ZMod E.P) *
        (near (E.P * send φ (value φ d mu A (sh (a t))) (e (a t)) ν) (2 ^ φ.b) : ℕ) = (z : ZMod E.P) := by
      have low : ∑ t ∈ places ρ.f r, (w t : ZMod E.P) * ∑ l, c l * ρ.alpha E (a t) ^ l.val = 0 := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_eq_zero fun l _ => ?_
        have := congrArg (Int.cast : ℤ → ZMod E.P) ((dv l.val).trans (if_pos l.isLt))
        push_cast at this
        simp only [mul_left_comm _ (c l), ← mul_sum, alpha, this, mul_zero]
      have top : ∑ t ∈ places ρ.f r, (w t : ZMod E.P) * ∑ j : Fin φ.g, (X j : ZMod E.P) * ρ.alpha E (a t) ^ (ρ.f + j.val) =
          ∑ j, (theta a r j : ZMod E.P) * X j := by
        simp only [mul_sum, th, Int.cast_sum, sum_mul, alpha]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun t _ => by push_cast; ring
      have each : ∀ t, ((near (E.P * send φ (value φ d mu A (sh (a t))) (e (a t)) ν) (2 ^ φ.b) : ℕ) : ZMod E.P) =
          value φ d mu A (sh (a t)) ν + (n (a t) : ZMod E.P) + η (a t) := fun t => hη' (a t)
      simp only [each, hc, hX, mul_add, sum_add_distrib, z]
      push_cast
      rw [← top, add_assoc]
      congr 1
      exact add_eq_left.2 low
    rw [hz, digit_eq φ.p₀ z (∑ j, theta a r j * word φ o ν j)]
    · simp [mulVec, dotProduct]
    have e0 : (φ.p₀ : ℤ) * z - E.P * ∑ j, theta a r j * word φ o ν j =
        ∑ j, theta a r j * (φ.p₀ * X j - E.P * word φ o ν j) + φ.p₀ * (∑ t ∈ places ρ.f r, w t * n (a t)) +
          φ.p₀ * ∑ t ∈ places ρ.f r, w t * η (a t) := by
      simp only [z, mul_add, mul_sub, sum_sub_distrib, mul_sum univ, mul_left_comm (φ.p₀ : ℤ), mul_left_comm (E.P : ℤ)]
      ring
    have hp0 : (0 : ℤ) ≤ φ.p₀ := Int.natCast_nonneg _
    have a1 : 1024 * |∑ j, theta a r j * (φ.p₀ * X j - E.P * word φ o ν j)| ≤ φ.p₀ * W * φ.Bsm := by
      have one : ∀ j : Fin φ.g, |theta a r j * (φ.p₀ * X j - E.P * word φ o ν j)| ≤
          W * ((ρ.N / 2 : ℕ) : ℤ) ^ (ρ.f + φ.g) * (φ.p₀ * (φ.κ * (B' + 1))) := fun j => by
        rw [abs_mul]
        refine mul_le_mul ?_ (hX' j) (abs_nonneg _) (by positivity)
        rw [th, ← one_mul |_|]
        refine bound _ 1 _ zero_le_one (by positivity) fun t => ?_
        rw [one_mul, abs_pow, ← Int.natCast_natAbs]
        exact_mod_cast (Nat.pow_le_pow_left (node_le _ _) _).trans (Nat.pow_le_pow_right hM (by have := j.isLt; omega))
      have b3' : (1024 : ℤ) * φ.g * ((ρ.N / 2 : ℕ) : ℤ) ^ (ρ.f + φ.g) * φ.κ * (B' + 1) ≤ φ.Bsm := by exact_mod_cast b3
      calc _ ≤ 1024 * ∑ _j : Fin φ.g, W * ((ρ.N / 2 : ℕ) : ℤ) ^ (ρ.f + φ.g) * (φ.p₀ * (φ.κ * (B' + 1))) :=
            mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => one j)) (by norm_num)
        _ = φ.p₀ * W * (1024 * φ.g * ((ρ.N / 2 : ℕ) : ℤ) ^ (ρ.f + φ.g) * φ.κ * (B' + 1)) := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left b3' (by positivity)
    have a2 : |φ.p₀ * ∑ t ∈ places ρ.f r, w t * n (a t)| ≤ φ.p₀ * W * φ.Bsm := by
      rw [abs_mul, abs_of_nonneg hp0, mul_assoc, ← one_mul |∑ t ∈ places ρ.f r, w t * n (a t)|]
      refine mul_le_mul_of_nonneg_left (bound _ 1 _ zero_le_one (by positivity) fun t => ?_) hp0
      have := (e (a t) ν).isLt
      rw [one_mul, abs_le]; simp only [n]; omega
    have a3 : 2 * 2 ^ φ.b * |φ.p₀ * ∑ t ∈ places ρ.f r, w t * η (a t)| ≤ φ.p₀ * W * (E.P + 2 ^ φ.b) := by
      rw [abs_mul, abs_of_nonneg hp0, mul_left_comm, mul_assoc (φ.p₀ : ℤ)]
      exact mul_le_mul_of_nonneg_left (bound _ _ _ (by positivity) (by positivity) fun t => hη (a t)) hp0
    rw [e0]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (abs_add_three _ _ _) (by norm_num)) ?_
    exact errors_small (by exact_mod_cast hP.pos) (by positivity) (by positivity) (by exact_mod_cast hB)
      (by exact_mod_cast b1) (by exact_mod_cast b2) a1 a2 a3
  unfold words
  simp only [digit]
  rw [mulVec_mulVec, nonsing_inv_mul _ (invertible _ _ _ _ a ha hp hNp.le), one_mulVec, ZMod.val_natCast]
  exact Nat.mod_eq_of_lt ((bits_lt _ _).trans hκ)

end Params
end LowerBounds.Generic.Dispersed
