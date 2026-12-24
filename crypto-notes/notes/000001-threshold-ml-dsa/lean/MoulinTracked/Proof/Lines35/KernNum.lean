import MoulinTracked.Proof.Lines35.KernExp

open Finset

namespace MoulinTracked.Proof.Lines35.Kern

lemma div_ge (n d : ℕ) (hd : 0 < d) : (n : ℝ) / d ≤ (n / d : ℕ) + 1 := by
  have := Nat.lt_mul_div_succ n hd
  rw [div_le_iff₀ (by exact_mod_cast hd), mul_comm]
  exact_mod_cast this.le

noncomputable def pE (z : ℝ) : ℕ → ℝ
  | 0 => 1
  | k + 1 => 1 + z * pE z k / (9 - k : ℕ)

lemma tay_le (y k : ℕ) : 0 < tay y k ∧ (tay y k : ℝ) ≤ 2 ^ 64 * pE (y / 2 ^ 64) k := by
  induction k with
  | zero => exact ⟨show 0 < 2 ^ 64 by norm_num, by show ((2 ^ 64 : ℕ) : ℝ) ≤ _; norm_num [pE]⟩
  | succ k ih =>
    have e : tay y (k + 1) = 2 ^ 64 + (y * tay y k) >>> 64 / (9 - k) := rfl
    refine ⟨e ▸ Nat.add_pos_left (by norm_num) _, ?_⟩
    have h1 : (((y * tay y k) >>> 64 / (9 - k) : ℕ) : ℝ) ≤ y * tay y k / 2 ^ 64 / (9 - k : ℕ) := by
      refine Nat.cast_div_le.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.cast_div_le.trans_eq (by norm_num)
    have h2 : (y : ℝ) * tay y k / 2 ^ 64 / (9 - k : ℕ) ≤ y * (2 ^ 64 * pE (y / 2 ^ 64) k) / 2 ^ 64 / (9 - k : ℕ) := by
      gcongr; exact ih.2
    rw [e, pE, Nat.cast_add]
    refine (add_le_add le_rfl (h1.trans h2)).trans_eq ?_
    push_cast
    ring

lemma tay_exp (y : ℕ) : (tay y 9 : ℝ) ≤ 2 ^ 64 * Real.exp (y / 2 ^ 64) := by
  refine (tay_le y 9).2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine le_trans (le_of_eq ?_) (Real.sum_le_exp_of_nonneg (by positivity) 10)
  simp only [pE, sum_range_succ, Nat.factorial]
  norm_num
  ring

lemma scaled_eq (a p : ℕ) : scaled a p = a <<< 64 / p := by
  have e : scaled a p = (a <<< 32 / p) <<< 32 + (a <<< 32 % p) <<< 32 / p := rfl
  rw [e, show 64 = 32 + 32 from rfl, Nat.shiftLeft_add]
  generalize a <<< 32 = b
  rcases p.eq_zero_or_pos with rfl | hp
  · simp
  · conv_rhs => rw [← Nat.div_add_mod b p, Nat.shiftLeft_eq, add_mul, mul_assoc, Nat.mul_add_div hp]
    simp only [Nat.shiftLeft_eq]

lemma tilt_ge {S : Sett} {κ u ρ : ℝ} {r : ℕ} (hd : 0 < S.kd) (hκ : κ = S.kn / S.kd) (hu : Real.exp (κ * u) * 2 ^ 64 ≤ S.eu)
    (hr : ρ ^ 2 = (r / 5981) ^ 2) : Real.exp (-(κ * (ρ ^ 2 - u))) * 2 ^ 64 ≤ tilt S r := by
  set y := (S.kn * (r * r)) <<< 64 / (S.kd * 35772361) with hy
  have e : tilt S r = S.eu <<< 64 / tay y 9 + 1 := by rw [hy, ← scaled_eq (S.kn * _)]; rfl
  have hd' : (0 : ℝ) < S.kd := by exact_mod_cast hd
  have h1 : (y : ℝ) / 2 ^ 64 ≤ κ * ρ ^ 2 := by
    rw [div_le_iff₀ (by positivity), hy, Nat.shiftLeft_eq, hκ, hr]
    refine Nat.cast_div_le.trans_eq ?_
    push_cast
    field_simp
    ring
  have h2 : (tay y 9 : ℝ) ≤ 2 ^ 64 * Real.exp (κ * ρ ^ 2) :=
    (tay_exp y).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h1) (by positivity))
  have h0 : (0 : ℝ) < tay y 9 := by exact_mod_cast (tay_le y 9).1
  rw [e, Nat.cast_add, Nat.cast_one]
  refine le_trans ?_ (div_ge _ _ (tay_le y 9).1)
  rw [le_div_iff₀ h0, Nat.shiftLeft_eq]
  push_cast
  calc _ ≤ Real.exp (-(κ * (ρ ^ 2 - u))) * 2 ^ 64 * (2 ^ 64 * Real.exp (κ * ρ ^ 2)) := by gcongr
    _ = Real.exp (κ * u) * 2 ^ 64 * 2 ^ 64 := by
      rw [show κ * u = -(κ * (ρ ^ 2 - u)) + κ * ρ ^ 2 by ring, Real.exp_add]; ring
    _ ≤ _ := by norm_num at hu ⊢; linarith

lemma one_ge {S : Sett} {X E A K n P : ℝ} {h k p : ℕ} (hd : 0 < S.ad) (hA : A = S.an / S.ad) (hX : X = 1 + P + A * (K - n))
    (hK : K * 2 ^ 64 ≤ k) (hn : 1 ≤ n) (hlo : S.lo ≤ A * 2 ^ 64) (hp : (1 + P) * 2 ^ 64 ≤ p + 1)
    (hm : -X * 2 ^ 64 ≤ S.low ∨ -X * 2 ^ 64 + S.lo ≤ p + 1) (h0 : 0 ≤ E) (hE : E * 2 ^ 64 ≤ h) :
    |X| ^ S.f * E ^ S.f * (2 ^ 64) ^ S.f ≤ one S h k p := by
  set U := mx (S.an * k / S.ad + p + 2 - S.lo) S.low with hU
  have e : ((h * U) >>> 64 + 1) ^ S.f ≤ one S h k p := Nat.pow_le_pow_left Nat.left_le_or _
  have eU : U = (S.an * k / S.ad + p + 2 - S.lo) + (S.low - (S.an * k / S.ad + p + 2 - S.lo)) := rfl
  have u1 : ((S.an * k / S.ad : ℕ) : ℝ) + p + 2 ≤ U + S.lo := by
    exact_mod_cast (show S.an * k / S.ad + p + 2 ≤ U + S.lo by omega)
  have u2 : (S.low : ℝ) ≤ U := by exact_mod_cast (show S.low ≤ U by omega)
  have a0 : 0 ≤ A := by rw [hA]; positivity
  have u3 : A * k ≤ (S.an * k / S.ad : ℕ) + 1 := by
    refine le_trans (le_of_eq ?_) (div_ge _ _ hd)
    rw [hA]; push_cast; ring
  have u4 : (0 : ℝ) ≤ (S.an * k / S.ad : ℕ) := Nat.cast_nonneg _
  have hX' : |X| * 2 ^ 64 ≤ U := by
    rcases abs_cases X with ⟨h1, -⟩ | ⟨h1, -⟩ <;> rw [h1]
    · rw [hX]
      nlinarith [mul_le_mul_of_nonneg_left hK a0, mul_le_mul_of_nonneg_left hn a0]
    · rcases hm with h | h <;> linarith
  refine le_trans ?_ (Nat.cast_le.2 e)
  rw [Nat.cast_pow, ← mul_pow, ← mul_pow]
  refine pow_le_pow_left₀ (by positivity) (le_of_mul_le_mul_right (a := (2 : ℝ) ^ 64) (le_trans ?_ (shr_ge _ _)) (by positivity)) _
  rw [Nat.cast_mul]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul hE hX' (by positivity) (Nat.cast_nonneg _))

lemma pf_spec (T : Typ) {S : Sett} (a2 a4 a6 k : ℕ) {Q : ℝ} (hd : 0 < S.pd) (hQ : Q * S.pd = ((qc T S k 3 * a2 + qc T S k 2) * a2 +
    qc T S k 1) * a2 + qc T S k 0 + (qc T S k 4 * a4 + qc T S k 5 * a6)) : Q * 2 ^ 64 ≤ pf T S a2 a4 a6 k + 1 ∧
      (0 ≤ Q ∨ -Q * 2 ^ 64 + S.low + S.lo ≤ pf T S a2 a4 a6 k + 1) := by
  have hd' : (0 : ℝ) < S.pd := by exact_mod_cast hd
  set x := hor (qp T S k) a2 a4 a6
  set y := hor (qn T S k) a2 a4 a6
  have e : pf T S a2 a4 a6 k = if y ≤ x then (x - y) <<< 64 / S.pd else (y - x) <<< 64 / S.pd + (S.low + S.lo) := by
    obtain ⟨d, hd⟩ : ∃ d, S.pd = d + 1 := ⟨S.pd - 1, by omega⟩
    unfold pf
    rw [show Nat.beq S.pd 0 = false by rw [hd]; rfl, ← scaled_eq, ← scaled_eq]
    exact cond_ble _ _ _ _
  have c : ∀ n, (qc T S k n : ℝ) = qp T S k n - qn T S k n := fun n => by
    exact_mod_cast (Int.toNat_sub_toNat_neg (qc T S k n)).symm
  have hxy : Q = (x - y) / S.pd := by
    have e2 : ∀ g, ((hor g a2 a4 a6 : ℕ) : ℝ) = ((g 3 * a2 + g 2) * a2 + g 1) * a2 + g 0 + (g 4 * a4 + g 5 * a6) := fun g => by
      show (((((g 3 * a2 + g 2) * a2 + g 1) * a2 + g 0) + (g 4 * a4 + g 5 * a6) : ℕ) : ℝ) = _
      push_cast; rfl
    rw [eq_div_iff hd'.ne', hQ, e2, e2]
    simp only [c]
    ring
  rw [e]
  split_ifs with h
  · have := div_ge ((x - y) <<< 64) _ hd
    rw [Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_sub h] at this
    rw [Nat.shiftLeft_eq]
    refine ⟨le_trans (le_of_eq ?_) this, Or.inl ?_⟩
    · rw [hxy]; push_cast; ring
    · rw [hxy]; exact div_nonneg (sub_nonneg.2 (Nat.cast_le.2 h)) hd'.le
  · have h' := (not_le.1 h).le
    have := div_ge ((y - x) <<< 64) _ hd
    rw [Nat.shiftLeft_eq, Nat.cast_mul, Nat.cast_sub h'] at this
    have e3 : -Q * 2 ^ 64 = (y - x) * ((2 ^ 64 : ℕ) : ℝ) / S.pd := by rw [hxy]; push_cast; ring
    have q0 : Q ≤ 0 := by rw [hxy]; exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (Nat.cast_le.2 h')) hd'.le
    rw [Nat.shiftLeft_eq]
    refine ⟨(mul_nonpos_of_nonpos_of_nonneg q0 (by positivity)).trans (by positivity), Or.inr ?_⟩
    rw [Nat.cast_add, Nat.cast_add, e3]
    linarith

lemma bin_eq {n k : ℕ} (h : k ≤ n) : bin n k = n.choose k := by
  have e : ∀ n, fact n = n.factorial := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Nat.factorial_succ, ← ih]; rfl
  rw [Nat.choose_eq_factorial_div_factorial h, ← e, ← e, ← e]; rfl

noncomputable def bs : List ℕ → ((ℕ → ℕ) → ℝ) → (ℕ → ℕ) → ℝ
  | [], G, c => G c
  | w :: l, G, c => bs l G (c + Pi.single w 1) + bs l G c

lemma bs_perm {l l' : List ℕ} (h : l.Perm l') (G : (ℕ → ℕ) → ℝ) (c : ℕ → ℕ) : bs l G c = bs l' G c := by
  induction h generalizing c with
  | nil => rfl
  | cons w _ ih => simp only [bs, ih]
  | swap a b l => simp only [bs]; rw [add_right_comm c]; ring
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

lemma bs_append (l l' : List ℕ) (G : (ℕ → ℕ) → ℝ) : bs (l ++ l') G = bs l (bs l' G) := by
  induction l with
  | nil => rfl
  | cons w l ih => funext c; simp only [List.cons_append, bs, ih]

lemma bs_rep (n w : ℕ) (G : (ℕ → ℕ) → ℝ) :
    bs (List.replicate n w) G = fun c => ∑ k ∈ range (n + 1), (n.choose k : ℝ) * G (c + Pi.single w k) := by
  induction n with
  | zero => funext c; simp [bs]
  | succ n ih =>
    funext c
    rw [List.replicate_succ, bs, ih, sum_range_succ' _ (n + 1)]
    simp only [Nat.choose_succ_succ', Nat.cast_add, add_mul, sum_add_distrib, add_assoc, ← Pi.single_add, add_comm 1]
    rw [sum_range_succ (fun k => (n.choose (k + 1) : ℝ) * _), sum_range_succ' (fun k => (n.choose k : ℝ) * G (c + (Pi.single w k : ℕ → ℕ))) n]
    simp

lemma sum_bs : ∀ {n : ℕ} (w : Fin n → ℕ) (G : (ℕ → ℕ) → ℝ) (c : ℕ → ℕ),
    ∑ ζ : Fin n → Bool, G (c + fun v => (side w ζ true).count v) = bs (List.ofFn w) G c
  | 0, w, G, c => by simp [side, bs]; rfl
  | n + 1, w, G, c => by
    rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, List.ofFn_succ, bs,
      ← sum_bs, ← sum_bs]
    congr 1 <;> refine sum_congr rfl fun ζ _ => congrArg G (funext fun v => ?_)
    · by_cases h : w 0 = v
      · simp [side, List.ofFn_succ, Fin.consEquiv, h, add_assoc, add_comm]
      · simp [side, List.ofFn_succ, Fin.consEquiv, h]
    · simp [side, List.ofFn_succ, Fin.consEquiv]

lemma side_map {M : Type} [AddCommMonoid M] (g : ℕ → M) (b : Bool) : ∀ {n : ℕ} (w : Fin n → ℕ) (ζ : Fin n → Bool),
    ((side w ζ b).map g).sum = ∑ x, if ζ x = b then g (w x) else 0
  | 0, w, ζ => by simp [side]
  | n + 1, w, ζ => by
    rw [Fin.sum_univ_succ, ← side_map g b (fun i => w i.succ) fun i => ζ i.succ]
    by_cases h : ζ 0 = b <;> simp [side, List.ofFn_succ, h]

lemma side_perm {n : ℕ} (w : Fin n → ℕ) (ζ : Fin n → Bool) : (side w ζ true ++ side w ζ false).Perm (List.ofFn w) := by
  have := (List.filter_append_perm (fun e : ℕ × Bool => e.2 == true) (List.ofFn fun i => (w i, ζ i))).map Prod.fst
  rw [List.map_append, List.map_ofFn] at this
  rw [side, side, List.filter_congr (p := fun e : ℕ × Bool => e.2 == false) (q := fun e => !(e.2 == true))
    fun e _ => by cases e.2 <;> rfl]
  exact this

lemma perm_pat (T : Typ) (hd : [T.w1, T.w2, T.w3, T.w4, 0].Nodup) {l : List ℕ} (h : ∀ v ∈ l, v ∈ [T.w1, T.w2, T.w3, T.w4, 0]) :
    l.Perm (pat T (l.count T.w1) (l.count T.w2) (l.count T.w3) (l.count T.w4) ++ List.replicate (l.count 0) 0) := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2, b3⟩, ⟨c1, c2⟩, d1, -⟩ := hd
  refine List.perm_iff_count.2 fun v => ?_
  simp only [pat, List.count_append, List.count_replicate, beq_iff_eq]
  by_cases hv : v ∈ [T.w1, T.w2, T.w3, T.w4, 0]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl <;> simp [*, Ne.symm]
  · rw [List.count_eq_zero.2 fun hl => hv (h v hl)]
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hv
    obtain ⟨e1, e2, e3, e4, e5⟩ := hv
    simp [Ne.symm e1, Ne.symm e2, Ne.symm e3, Ne.symm e4, Ne.symm e5]

end MoulinTracked.Proof.Lines35.Kern
