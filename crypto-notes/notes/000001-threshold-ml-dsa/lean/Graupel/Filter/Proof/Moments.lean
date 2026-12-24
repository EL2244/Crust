import Graupel.Filter.Proof.Series
/-! # The first 43 moments of |c(ζ)|², computed by Newton's identities on lists of integers -/
namespace Graupel.Filter
open Finset PowerSeries Common.Challenge
set_option linter.constructorNameAsVariable false

/-- The product of two series, cut at the length of the second. -/
def conv : List ℤ → List ℤ → List ℤ
  | [], q => q.map fun _ => 0
  | x :: p, q => List.zipWith (· + ·) (q.map (x * ·)) (0 :: conv p q)
def alt : List (List ℤ) → List (List ℤ) → List ℤ
  | e :: es, p :: ps => List.zipWith (fun a b => a - es.length * b) (conv e p) (alt es ps)
  | _, _ => List.replicate 43 0
/-- The scale that makes all coefficients integers. -/
def scale : ℕ := 304250263527210
def psum (r a : ℕ) : ℤ := 256 * (∑ i ∈ range (r + 1), (r.descFactorial i / i.factorial : ℕ) * ((r : ℤ) - 2 * i) ^ (2 * a)) *
  ((scale ^ a / a.factorial) ^ 2 : ℕ)
def psums (m n : ℕ) : List (List ℤ) := (List.range' (m + 1) n).map fun r => (List.range 43).map (psum r)
def rows (ps : List (List ℤ)) : ℕ → List (List ℤ)
  | 0 => [1 :: List.replicate 42 0]
  | k + 1 => let l := rows ps k; alt l ps :: l
def top : List ℤ := (rows (psums 0 49) 49).headD []
/-- The value of k at x, with x evaluated first. -/
def force {β : Type} (x : ℤ) (k : ℤ → β) : β :=
  match x with
  | .ofNat 0 => k 0
  | .ofNat (n + 1) => k (.ofNat (n + 1))
  | .negSucc 0 => k (.negSucc 0)
  | .negSucc (n + 1) => k (.negSucc (n + 1))
/-- The base in which a list of coefficients is one integer. -/
def base : ℤ := 2 ^ 5000
def val (l : List ℤ) : ℤ := l.foldr (fun x acc => x + base * acc) 0
def altN : List ℤ → List ℤ → ℤ
  | e :: es, p :: ps => (e * p - es.length * altN es ps) % base ^ 43
  | _, _ => 0
def forces {β : Type} : List ℤ → (List ℤ → β) → β
  | [], k => k []
  | x :: l, k => force x fun x => forces l fun l => k (x :: l)
def loop {β : Type} (ps : List ℤ) (k : ℤ → β) : ℕ → List ℤ → β
  | 0, l => k (l.headD 0)
  | n + 1, l => force (altN l ps) fun r => loop ps k n (r :: l)
def rowsN (ps : List ℤ) : ℕ → List ℤ
  | 0 => [1]
  | k + 1 => altN (rowsN ps k) ps :: rowsN ps k
def topN : ℤ := (rowsN ((psums 0 49).map val) 49).headD 0
def atTop {β : Type} (k : ℤ → β) : β := forces ((psums 0 49).map val) fun ps => loop ps k 49 [1]
theorem force_eq {β : Type} (x : ℤ) (k : ℤ → β) : force x k = k x := by unfold force; split <;> rfl
theorem forces_eq {β : Type} (l : List ℤ) : ∀ k : List ℤ → β, forces l k = k l := by
  induction l with
  | nil => exact fun _ => rfl
  | cons x l ih => exact fun k => by rw [forces, force_eq, ih]
theorem loop_eq {β : Type} (ps) (k : ℤ → β) : ∀ n m, loop ps k n (rowsN ps m) = k ((rowsN ps (m + n)).headD 0)
  | 0, _ => rfl
  | n + 1, m => by rw [loop, force_eq, ← add_assoc, add_right_comm]; exact loop_eq ps k n (m + 1)
theorem atTop_eq {β : Type} (k : ℤ → β) : atTop k = k topN := by
  rw [atTop, forces_eq]; exact loop_eq _ k 49 0

theorem getD_zip (f : ℤ → ℤ → ℤ) {p q : List ℤ} {a : ℕ} (h : a < p.length) (h' : a < q.length) :
    (List.zipWith f p q).getD a 0 = f (p.getD a 0) (q.getD a 0) := by
  simp [List.getD_eq_getElem?_getD, h, h']
theorem length_conv (p q : List ℤ) : (conv p q).length = q.length := by
  induction p generalizing q with
  | nil => simp [conv]
  | cons x p ih => simp [conv, ih]
theorem getD_conv (p q : List ℤ) {a : ℕ} (h : a < q.length) :
    (conv p q).getD a 0 = ∑ b ∈ range (a + 1), p.getD b 0 * q.getD (a - b) 0 := by
  induction p generalizing q a with
  | nil => simp [conv, List.getD_eq_getElem?_getD, h]
  | cons x p ih =>
    rw [conv, getD_zip _ (by simpa using h) (by simp [length_conv]; omega), sum_range_succ', add_comm]
    congr 1
    · cases a with
      | zero => simp
      | succ a =>
        rw [List.getD_cons_succ, ih _ (by omega)]
        refine sum_congr rfl fun b hb => ?_
        rw [List.getD_cons_succ, show a + 1 - (b + 1) = a - b by omega]
    · simp [List.getD_eq_getElem?_getD, h]
theorem val_cons (x l) : val (x :: l) = x + base * val l := rfl
theorem val_zip (k : ℤ) : ∀ p q : List ℤ, p.length ≤ q.length →
    val (List.zipWith (fun a b => a + k * b) p q) ≡ val p + k * val q [ZMOD base ^ p.length]
  | [], _, _ => by simp
  | x :: p, y :: q, h => by
    have := (val_zip k p q (by simpa using h)).mul_left' (c := base)
    rw [List.zipWith_cons_cons, val_cons, val_cons, val_cons, List.length_cons, pow_succ']
    convert this.add_left (x + k * y) using 1; ring
theorem val_map (x : ℤ) (q : List ℤ) : val (q.map (x * ·)) = x * val q := by
  induction q with
  | nil => simp [val]
  | cons y q ih => rw [List.map_cons, val_cons, val_cons, ih]; ring
theorem val_conv (p q : List ℤ) : val (conv p q) ≡ val p * val q [ZMOD base ^ q.length] := by
  induction p with
  | nil => have := val_map 0 q; simp only [zero_mul] at this; rw [conv, this]; simp [val]
  | cons x p ih =>
    have := val_zip 1 (q.map (x * ·)) (0 :: conv p q) (by simp [length_conv])
    simp only [one_mul, List.length_map, val_map, val_cons, zero_add] at this
    rw [conv, val_cons]
    refine this.trans ?_
    convert (ih.mul_left base).add_left (x * val q) using 1; ring
/-- The integers stand for the lists of 43 coefficients. -/
def Packs (l : List (List ℤ)) (n : List ℤ) : Prop := List.Forall₂ (fun r x => val r ≡ x [ZMOD base ^ 43]) l n
theorem val_alt : ∀ (l : List (List ℤ)) (n : List ℤ) (ps : List (List ℤ)), Packs l n → (∀ p ∈ ps, p.length = 43) →
    (alt l ps).length = 43 ∧ val (alt l ps) ≡ altN n (ps.map val) [ZMOD base ^ 43]
  | [], _, _, h, _ => by cases h; exact ⟨rfl, by simp [alt, altN, val]⟩
  | _ :: _, _, [], h, _ => by cases h; exact ⟨rfl, by simp [alt, altN, val]⟩
  | e :: es, _, p :: ps, .cons (b := x) (l₂ := xs) h h', len => by
    obtain ⟨a, b⟩ := val_alt es xs ps h' fun p m => len p (List.mem_cons_of_mem _ m)
    have lp := len p List.mem_cons_self
    have c := val_zip (-es.length) (conv e p) (alt es ps) (by rw [length_conv, lp, a])
    have d := val_conv e p
    rw [length_conv, lp] at c; rw [lp] at d
    refine ⟨by simp [alt, length_conv, lp, a], ?_⟩
    rw [alt, List.map_cons, altN, ← h'.length_eq]
    simp only [neg_mul, ← sub_eq_add_neg] at c
    exact (c.trans ((d.trans (h.mul_right _)).sub (b.mul_left _))).trans (Int.mod_modEq ..).symm
theorem packs_rows (ps) (len : ∀ p ∈ ps, p.length = 43) : ∀ k, Packs (rows ps k) (rowsN (ps.map val) k)
  | 0 => .cons (by simp [val]) .nil
  | k + 1 => .cons (val_alt _ _ _ (packs_rows ps len k) len).2 (packs_rows ps len k)
theorem val_head (ps) (len : ∀ p ∈ ps, p.length = 43) (k : ℕ) (h : k ≠ 0) : ((rows ps k).headD []).length = 43 ∧
    val ((rows ps k).headD []) ≡ (rowsN (ps.map val) k).headD 0 [ZMOD base ^ 43] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h
  exact val_alt _ _ _ (packs_rows _ len k) len
theorem val_top : top.length = 43 ∧ val top ≡ topN [ZMOD base ^ 43] := by
  unfold top topN
  exact val_head _ (fun p m => by obtain ⟨r, -, rfl⟩ := List.mem_map.1 m; simp) 49 (by decide)
theorem val_lt : ∀ l : List ℤ, (∀ x ∈ l, 0 ≤ x ∧ x < base) → 0 ≤ val l ∧ val l < base ^ l.length
  | [], _ => by simp [val]
  | x :: l, h => by
    obtain ⟨a, b⟩ := val_lt l fun y m => h y (List.mem_cons_of_mem _ m)
    obtain ⟨c, d⟩ := h x List.mem_cons_self
    rw [val_cons, List.length_cons, pow_succ']
    exact ⟨by nlinarith, by nlinarith⟩
theorem digit : ∀ (l : List ℤ) (a : ℕ), (∀ x ∈ l, 0 ≤ x ∧ x < base) → val l / base ^ a % base = l.getD a 0
  | [], _, _ => by simp [val]
  | x :: l, a, h => by
    obtain ⟨c, d⟩ := h x List.mem_cons_self
    have b : (0 : ℤ) < base := c.trans_lt d
    cases a with
    | zero => simp [val_cons, Int.emod_eq_of_lt c d]
    | succ a =>
      rw [val_cons, pow_succ', ← Int.ediv_ediv_of_nonneg b.le, Int.add_mul_ediv_left _ _ b.ne', Int.ediv_eq_zero_of_lt c d, zero_add,
        List.getD_cons_succ]
      exact digit l a fun y m => h y (List.mem_cons_of_mem _ m)
noncomputable section
/-- The series has the listed coefficients at even places and zero at odd places, below 86. -/
def Agree (φ : ℂ⟦X⟧) (l : List ℤ) : Prop :=
  l.length = 43 ∧ ∀ n < 86, coeff n φ = coeff n (expand 2 two_ne_zero (mk fun a => ((l.getD a 0 : ℤ) : ℂ)))
theorem Agree.of {φ l} (len : l.length = 43) (even : ∀ a < 43, coeff (2 * a) φ = ((l.getD a 0 : ℤ) : ℂ))
    (odd : ∀ n < 86, Odd n → coeff n φ = 0) : Agree φ l := ⟨len, fun n hn => by
  rcases Nat.even_or_odd' n with ⟨a, rfl | rfl⟩
  · rw [even a (by omega), coeff_expand_mul, coeff_mk]
  · rw [odd _ hn ⟨a, rfl⟩, coeff_expand_of_not_dvd _ _ _ (by omega)]⟩
theorem Agree.even {φ l} (h : Agree φ l) {a} (ha : a < 43) : coeff (2 * a) φ = ((l.getD a 0 : ℤ) : ℂ) := by
  rw [h.2 _ (by omega), coeff_expand_mul, coeff_mk]
theorem Agree.odd {φ l} (h : Agree φ l) {n} (hn : n < 86) (o : Odd n) : coeff n φ = 0 := by
  rw [h.2 _ hn, coeff_expand_of_not_dvd _ _ _ (by obtain ⟨a, rfl⟩ := o; omega)]
theorem Agree.mul {φ ψ p q} (h : Agree φ p) (h' : Agree ψ q) : Agree (φ * ψ) (conv p q) := by
  have e (n) (hn : n < 86) : coeff n (φ * ψ) = coeff n (expand 2 two_ne_zero
      ((mk fun a => ((p.getD a 0 : ℤ) : ℂ)) * mk fun a => ((q.getD a 0 : ℤ) : ℂ))) := by
    rw [map_mul (expand 2 two_ne_zero), coeff_mul, coeff_mul]
    refine sum_congr rfl fun x hx => ?_
    have := HasAntidiagonal.mem_antidiagonal.1 hx
    rw [h.2 _ (by omega), h'.2 _ (by omega)]
  refine .of ((length_conv ..).trans h'.1) (fun a ha => ?_) fun n hn o => ?_
  · rw [e _ (by omega), coeff_expand_mul, coeff_mul, getD_conv _ _ (h'.1 ▸ ha), Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [coeff_mk]; push_cast; rfl
  · rw [e _ hn, coeff_expand_of_not_dvd _ _ _ (by obtain ⟨a, rfl⟩ := o; omega)]
theorem Agree.sub {φ ψ p q} (h : Agree φ p) (h' : Agree ψ q) (k : ℕ) :
    Agree (φ - k * ψ) (List.zipWith (fun a b => a - k * b) p q) :=
  .of (by simp [h.1, h'.1]) (fun a ha => by
    rw [map_sub, ← nsmul_eq_mul, map_nsmul, h.even ha, h'.even ha, getD_zip _ (h.1 ▸ ha) (h'.1 ▸ ha)]; push_cast; simp)
    fun n hn o => by rw [map_sub, ← nsmul_eq_mul, map_nsmul, h.odd hn o, h'.odd hn o]; simp
variable {u : Fin 256 → ℂ} (hu : ∀ a < 43, ∑ k, u k ^ (2 * a) = (scale : ℂ) ^ (2 * a) * (256 * (2 * a).choose a))
include hu
theorem agree_power (r : ℕ) : Agree (power u r) ((List.range 43).map (psum r)) := by
  refine .of (by simp) (fun a ha => ?_) fun n _ o => by rw [coeff_power, odd_sum r o]; simp
  have dvd : a.factorial ∣ scale ^ a := (by decide +kernel : ∀ a < 43, a.factorial ∣ scale ^ a) a ha
  have f : (a.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 a.factorial_ne_zero
  have f2 : ((2 * a).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have c : ((2 * a).choose a : ℂ) * a.factorial * a.factorial = (2 * a).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show a ≤ 2 * a by omega)
    rw [show 2 * a - a = a by omega] at this; exact_mod_cast this
  rw [coeff_power, hu a ha, List.getD_eq_getElem _ _ (by simpa using ha), List.getElem_map, List.getElem_range, psum]
  simp only [← Nat.choose_eq_descFactorial_div_factorial]
  have ch : ((2 * a).choose a : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'
  obtain ⟨t, ht⟩ := dvd
  have ht' : (scale : ℂ) ^ a = a.factorial * t := by exact_mod_cast ht
  rw [ht, Nat.mul_div_cancel_left _ a.factorial_pos, mul_comm 2 a, pow_mul, ht', mul_comm a 2]
  push_cast
  rw [← c]; field_simp
omit hu
variable (u) in
def Rows : ℕ → List (List ℤ) → Prop
  | 0, l => l = []
  | k + 1, l => ∃ r l', l = r :: l' ∧ Agree (k.factorial * elem u k) r ∧ Rows k l'
theorem Rows.length : ∀ {k l}, Rows u k l → l.length = k
  | 0, _, h => by rw [show _ = [] from h]; rfl
  | _ + 1, _, ⟨_, _, e, _, h⟩ => by rw [e, List.length_cons, h.length]
include hu
theorem agree_alt : ∀ k m n l, k ≤ n → Rows u k l → Agree ((k - 1).factorial *
    ∑ i ∈ range k, (-1) ^ i * (elem u (k - 1 - i) * power u (m + 1 + i))) (alt l (psums m n))
  | 0, m, n, _, _, h => by
    rw [show _ = [] from h, alt]
    · exact .of (by simp) (fun a ha => by rw [List.getD_replicate _ ha]; simp) fun _ _ _ => by simp
    · nofun
  | k + 1, m, n + 1, _, le, ⟨r, l, rfl, a, h⟩ => by
    have := (a.mul (agree_power hu (m + 1))).sub (agree_alt k (m + 1) n l (by omega) h) k
    rw [psums, List.range'_succ, List.map_cons, alt, h.length]
    refine (congrArg (Agree · _) ?_).mpr this
    rw [sum_range_succ', Nat.add_sub_cancel, sum_congr rfl fun i _ => show (-1 : ℂ⟦X⟧) ^ (i + 1) * (elem u (k - (i + 1)) *
      power u (m + 1 + (i + 1))) = -((-1) ^ i * (elem u (k - 1 - i) * power u (m + 1 + 1 + i))) by
        rw [show k - (i + 1) = k - 1 - i by omega, show m + 1 + (i + 1) = m + 1 + 1 + i by omega]; ring, sum_neg_distrib]
    cases k with
    | zero => simp
    | succ k => simp only [Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring
theorem rows_agree : ∀ k ≤ 49, Rows u (k + 1) (rows (psums 0 49) k)
  | 0, _ => ⟨_, _, rfl, .of (by simp) (fun a ha => by
        cases a
        · simp [elem]
        · rw [List.getD_cons_succ, List.getD_replicate _ (by omega)]; simp [elem, coeff_one])
      (fun n _ o => by simp [elem, coeff_one, o.pos.ne']), rfl⟩
  | k + 1, le => by
    have ih := rows_agree k (by omega)
    refine ⟨_, _, rfl, ?_, ih⟩
    have := agree_alt hu (k + 1) 0 49 _ le ih
    rwa [Nat.add_sub_cancel, zero_add, ← newton, ← mul_assoc, ← Nat.cast_mul, mul_comm k.factorial, ← Nat.factorial_succ] at this
omit hu
/-- The moments of |c(ζ)|² over the challenges. -/
theorem moments {ζ : ℂ} (hζ : ζ ^ 256 = -1) {a : ℕ} (ha : a < 43) :
    (Nat.factorial 49 * scale ^ (2 * a) : ℕ) * ∑ c ∈ ball 49, spec c ζ ^ a = (a.factorial ^ 2 * top.getD a 0 : ℤ) := by
  let u (j k : Fin 256) : ℂ := scale * (ζ ^ (j : ℕ) * ζ ^ (k : ℕ) + starRingEnd ℂ (ζ ^ (j : ℕ) * ζ ^ (k : ℕ)))
  have one (j) : Nat.factorial 49 * ∑ c ∈ ball 49, (∑ k, (c k : ℂ) * u j k) ^ (2 * a) / (2 * a).factorial = top.getD a 0 := by
    obtain ⟨r, l, e, h, -⟩ := rows_agree (u := u j) (fun a ha => by
      simp only [u, mul_pow]
      rw [← mul_sum, turn_sum hζ _ (by omega), norm_pow, norm_root hζ]; simp) 49 le_rfl
    rw [moment_eq, top, e, List.headD_cons, ← h.even ha, ← nsmul_eq_mul, ← nsmul_eq_mul, map_nsmul]
  have form (j) (c : Fin 256 → ℤ) : ∑ k, (c k : ℂ) * u j k =
      scale * (evalAt c ζ * ζ ^ (j : ℕ) + starRingEnd ℂ (evalAt c ζ * ζ ^ (j : ℕ))) := by
    simp only [u, evalAt, sum_mul, map_sum, map_mul, ← sum_add_distrib, mul_sum, map_intCast]
    exact sum_congr rfl fun k _ => by ring
  have all := sum_congr rfl fun (j : Fin 256) (_ : j ∈ univ) => one j
  simp only [form, mul_pow, ← mul_sum, ← sum_div] at all
  rw [sum_comm, sum_congr rfl fun c _ => turn_sum hζ (evalAt c ζ) (show a < 256 by omega), ← mul_sum] at all
  have f2 : ((2 * a).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have c : ((2 * a).choose a : ℂ) * a.factorial * a.factorial = (2 * a).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show a ≤ 2 * a by omega)
    rw [show 2 * a - a = a by omega] at this; exact_mod_cast this
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at all
  refine Complex.ofReal_injective ?_
  simp only [spec]
  push_cast at all ⊢
  field_simp at all
  refine mul_left_cancel₀ (a := ((2 * a).choose a : ℂ)) (Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne') ?_
  linear_combination all - (top.getD a 0 : ℂ) * c
attribute [local irreducible] ball top topN base scale
theorem top_small : ∀ x ∈ top, 0 ≤ x ∧ x < base := fun x hx => by
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hx
  rw [← List.getD_eq_getElem _ 0 ha]
  rw [val_top.1] at ha
  have m := moments exists_root ha
  have one (c) (hc : c ∈ ball 49) : 0 ≤ spec c (Complex.exp (Real.pi * Complex.I / 256)) ^ a ∧
      spec c (Complex.exp (Real.pi * Complex.I / 256)) ^ a ≤ 2401 ^ a := by
    refine ⟨pow_nonneg (sq_nonneg _) _, pow_le_pow_left₀ (sq_nonneg _) ?_ _⟩
    have : ‖evalAt c (Complex.exp (Real.pi * Complex.I / 256))‖ ≤ 49 := by
      refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => ?_).trans (sum_sq_coeff hc).le)
      rw [norm_mul, norm_pow, norm_root exists_root]
      rcases (mem_ball.1 hc).1 k with h | h | h <;> simp [h]
    exact (pow_le_pow_left₀ (norm_nonneg _) this 2).trans (by norm_num)
  have f : (1 : ℝ) ≤ a.factorial ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 a.factorial_pos)
  have lo := mul_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.factorial 49 * scale ^ (2 * a))) (sum_nonneg fun c hc => (one c hc).1)
  have hi := mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ fun c hc => (one c hc).2)
    (Nat.cast_nonneg (α := ℝ) (Nat.factorial 49 * scale ^ (2 * a)))
  rw [m] at lo hi
  rw [Int.cast_mul, Int.cast_pow, Int.cast_natCast] at lo hi
  have pos : (0 : ℝ) ≤ (top.getD a 0 : ℤ) := nonneg_of_mul_nonneg_right lo (by linarith)
  have room : ∀ a < 43, ((Nat.factorial 49 * scale ^ (2 * a) * (Nat.descFactorial 256 49 / Nat.factorial 49 * 2 ^ 49 * 2401 ^ a) : ℕ) : ℤ) < base := by
    decide +kernel
  refine ⟨by exact_mod_cast pos, lt_of_le_of_lt ?_ (room a ha)⟩
  rw [← Int.cast_le (R := ℝ), Int.cast_natCast, Nat.cast_mul, Nat.cast_mul _ (2401 ^ a), ← Nat.choose_eq_descFactorial_div_factorial,
    ← card_ball, Nat.cast_pow 2401, Nat.cast_ofNat, ← nsmul_eq_mul #(ball 49)]
  exact (le_mul_of_one_le_left pos f).trans hi
theorem top_digit (a : ℕ) : topN % base ^ 43 / base ^ a % base = top.getD a 0 := by
  have h := val_lt top top_small
  rw [val_top.1] at h
  rw [← val_top.2, Int.emod_eq_of_lt h.1 h.2, digit _ _ top_small]
end
end Graupel.Filter
