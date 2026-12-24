import RoomLocal.Tables.Proof.Masses
import RoomLocal.Tables.Proof.Envelopes
/-! # The Hermite coefficients of the ratio, and the main term -/
noncomputable section
namespace RoomLocal.Tables.Proof
open Classical Finset MeasureTheory Real MomentMatching
open AllLive (Xi sharpL sharpLD sharpN sharpD εs)
open AllLive.Witness (edge entry jump idx rule smoothM smoothF variation coefH ext cellMass)
open scoped ENNReal
open MomentMatching.Proof.Hermite (He_zero He_one He_succ_succ)
set_option exponentiation.threshold 600
variable {b : Base} {R : ℕ}

/-! ## The lanes -/
def Lane.next (c : ℕ) (u : Lane) : Lane :=
  ⟨u.neg, u.a, u.p1, u.n1, (u.a * cond u.neg u.n1 u.p1 + c * u.n0) / 2560000, (u.a * cond u.neg u.p1 u.n1 + c * u.p0) / 2560000⟩
theorem stepL_cons {α : Type} (c : ℕ) (u : Lane) (l : List Lane) (s t : ℕ) (k : List Lane → ℕ → ℕ → α) :
    stepL c (u :: l) s t k = stepL c l (s + u.p0) (t + u.n0) fun l' => k (u.next c :: l') := by
  obtain ⟨neg, a, p0, n0, p1, n1⟩ := u
  show force _ (fun p2 => force _ fun n2 => force _ fun s' => force _ fun t' => stepL c l s' t' fun l' => k (⟨neg, a, p1, n1, p2, n2⟩ :: l')) = _
  simp only [force_eq]; rfl
theorem stepL_eq {α : Type} (c : ℕ) (l : List Lane) (s t : ℕ) (k : List Lane → ℕ → ℕ → α) :
    stepL c l s t k = k (l.map (Lane.next c)) (s + (l.map (·.p0)).sum) (t + (l.map (·.n0)).sum) := by
  induction l generalizing s t k with
  | nil => rfl
  | cons u l ih => rw [stepL_cons, ih]; simp only [List.map_cons, List.sum_cons, add_assoc]
/-- The lane follows `κ He_k(x) / 16^k` and the next value, for `z = (x, κ)`, within `e` and `e'`. -/
def Follows (k e e' : ℕ) (u : Lane) (z : ℝ × ℝ) : Prop := (cond u.neg (-u.a) u.a : ℝ) = 160000 * z.1 ∧ u.a ≤ 16 * 100500 ∧
  |(u.p0 : ℝ) - u.n0 - z.2 * (He k z.1 / 16 ^ k)| ≤ e ∧ |(u.p1 : ℝ) - u.n1 - z.2 * (He (k + 1) z.1 / 16 ^ (k + 1))| ≤ e'
theorem div_near (x y : ℕ) {d : ℕ} (hd : 0 < d) : |((x / d : ℕ) : ℝ) - (y / d : ℕ) - ((x : ℝ) - y) / d| ≤ 1 := by
  have a := Nat.cast_div_le (α := ℝ) (m := x) (n := d); have c := Nat.cast_div_le (α := ℝ) (m := y) (n := d)
  have a' := lt_div_succ x hd; have c' := lt_div_succ y hd
  rw [Nat.cast_add, Nat.cast_one] at a' c'
  rw [sub_div, abs_le]; constructor <;> linarith
theorem Follows.next {k e e' : ℕ} {u : Lane} {z : ℝ × ℝ} (h : Follows k e e' u z) :
    Follows (k + 1) e' ((16 * 100500 * e' + 10000 * (k + 1) * e) / 2560000 + 2) (u.next (10000 * (k + 1))) z := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, h2, h4, ?_⟩
  have n := div_near (u.a * cond u.neg u.n1 u.p1 + 10000 * (k + 1) * u.n0) (u.a * cond u.neg u.p1 u.n1 + 10000 * (k + 1) * u.p0) (d := 2560000) (by norm_num)
  have up := lt_div_succ (16 * 100500 * e' + 10000 * (k + 1) * e) (c := 2560000) (by norm_num)
  have sa : |160000 * z.1| ≤ 16 * 100500 := by
    have : (u.a : ℝ) ≤ 16 * 100500 := by exact_mod_cast h2
    rw [← h1]; cases u.neg <;> simpa using this
  have x : ((u.a * cond u.neg u.n1 u.p1 + 10000 * (k + 1) * u.n0 : ℕ) : ℝ) - (u.a * cond u.neg u.p1 u.n1 + 10000 * (k + 1) * u.p0 : ℕ) =
      160000 * z.1 * (u.p1 - u.n1) - 10000 * (k + 1) * (u.p0 - u.n0) := by
    rw [← h1]; cases u.neg <;> simp only [cond_true, cond_false] <;> push_cast <;> ring
  have y : z.2 * (He (k + 1 + 1) z.1 / 16 ^ (k + 1 + 1)) = (160000 * z.1 * (z.2 * (He (k + 1) z.1 / 16 ^ (k + 1))) -
      10000 * (k + 1) * (z.2 * (He k z.1 / 16 ^ k))) / 2560000 := by
    rw [He_succ_succ]; field_simp; ring
  rw [x] at n
  have a1 := mul_le_mul sa h4 (abs_nonneg _) (by norm_num)
  have a2 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 10000 * (k + 1) by positivity)
  rw [← abs_mul] at a1
  rw [← abs_of_nonneg (show (0 : ℝ) ≤ 10000 * (k + 1) by positivity), ← abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 10000 * (k + 1) by positivity)] at a2
  show |(((u.a * cond u.neg u.n1 u.p1 + 10000 * (k + 1) * u.n0) / 2560000 : ℕ) : ℝ) -
    ((u.a * cond u.neg u.p1 u.n1 + 10000 * (k + 1) * u.p0) / 2560000 : ℕ) - _| ≤ _
  rw [y]
  generalize (((u.a * cond u.neg u.n1 u.p1 + 10000 * (k + 1) * u.n0) / 2560000 : ℕ) : ℝ) = P at *
  generalize (((u.a * cond u.neg u.p1 u.n1 + 10000 * (k + 1) * u.p0) / 2560000 : ℕ) : ℝ) = N at *
  rw [Nat.cast_add ((_ : ℕ) / _)] at up ⊢
  generalize (((16 * 100500 * e' + 10000 * (k + 1) * e) / 2560000 : ℕ) : ℝ) = E at *
  obtain ⟨n1, n2⟩ := abs_le.1 n; obtain ⟨b1, b2⟩ := abs_le.1 a1; obtain ⟨c1, c2⟩ := abs_le.1 a2
  push_cast at *
  rw [abs_le]; constructor <;> linarith
theorem follows_sum {k e e' : ℕ} {l : List Lane} {zs : List (ℝ × ℝ)} (h : List.Forall₂ (Follows k e e') l zs) :
    |(((l.map (·.p0)).sum : ℕ) : ℝ) - ((l.map (·.n0)).sum : ℕ) - (zs.map fun z => z.2 * (He k z.1 / 16 ^ k)).sum| ≤ zs.length * e := by
  induction h with
  | nil => simp
  | cons h _ ih =>
    obtain ⟨a1, a2⟩ := abs_le.1 h.2.2.1; obtain ⟨b1, b2⟩ := abs_le.1 ih
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    rw [abs_le]; constructor <;> linarith
theorem runL_succ (bnd cnt n k : ℕ) (l : List Lane) (c : ℤ) (ρ e e' den : ℕ) : runL bnd cnt (n + 1) k l c ρ e e' den =
    let c' := (bnd * c + 10000 * ((((l.map (·.p0)).sum : ℕ) : ℤ) - ((l.map (·.n0)).sum : ℕ))) / 160000
    let ρ' := (bnd * ρ + 10000 * (cnt * e)) / 160000 + 2
    ((c'.natAbs + ρ') ^ 2 * 2 ^ (8 * (k + 1) + 200) / (den * (k + 1)) + 1) :: runL bnd cnt n (k + 1) (l.map (Lane.next (10000 * (k + 1)))) c' ρ' e'
      ((16 * 100500 * e' + 10000 * (k + 1) * e) / 2560000 + 2) (den * (k + 1)) := by
  show force (k + 1) (fun k' => force (10000 * k') fun w => stepL w l 0 0 fun l' s t =>
    forceInt ((bnd * c + 10000 * ((s : ℤ) - t)) / 160000) fun c' => force ((bnd * ρ + 10000 * (cnt * e)) / 160000 + 2) fun ρ' =>
    force ((16 * 100500 * e' + w * e) / 2560000 + 2) fun e'' => force (den * k') fun den' =>
    force ((c'.natAbs + ρ') ^ 2 * 2 ^ (8 * k' + 200) / den' + 1) fun u => u :: runL bnd cnt n k' l' c' ρ' e' e'' den') = _
  simp only [force_eq, forceInt_eq, stepL_eq, zero_add]
theorem runL_length (bnd cnt n k l c ρ e e' den) : (runL bnd cnt n k l c ρ e e' den).length = n := by
  induction n generalizing k l c ρ e e' den with
  | zero => rfl
  | succ n ih => rw [runL_succ, List.length_cons, ih]
theorem runL_bound {bnd cnt A : ℕ} (A0 : 0 < A) {X : ℕ → ℝ} {zs : List (ℝ × ℝ)} (len : zs.length ≤ cnt)
    (step : ∀ k, X (k + 1) = (bnd * X k + 10000 * (zs.map fun z => z.2 * (He k z.1 / 16 ^ k)).sum) / 160000) (n : ℕ) {k : ℕ} {l : List Lane} {c : ℤ}
    {ρ e e' : ℕ} (hl : List.Forall₂ (Follows k e e') l zs) (hc : |X k - c| ≤ ρ) {i : ℕ} (hi : i < n) :
    (X (k + 1 + i) * 16 ^ (k + 1 + i)) ^ 2 * 2 ^ 200 / (A * A * (k + 1 + i).factorial) ≤
      ((runL bnd cnt n k l c ρ e e' (A * A * k.factorial)).getD i 0 : ℕ) := by
  induction n generalizing k l c ρ e e' i with
  | zero => omega
  | succ n ih =>
    rw [runL_succ, mul_assoc (A * A), mul_comm k.factorial, ← Nat.factorial_succ]
    set c' := (bnd * c + 10000 * ((((l.map (·.p0)).sum : ℕ) : ℤ) - ((l.map (·.n0)).sum : ℕ))) / 160000 with hc'
    have near : |X (k + 1) - c'| ≤ ((bnd * ρ + 10000 * (cnt * e)) / 160000 + 2 : ℕ) := by
      have up := lt_div_succ (bnd * ρ + 10000 * (cnt * e)) (c := 160000) (by norm_num)
      have s := (follows_sum hl).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 len) (Nat.cast_nonneg e))
      have m := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) bnd)
      rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) bnd), ← abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) bnd)] at m
      generalize (l.map (·.p0)).sum = s1 at *; generalize (l.map (·.n0)).sum = s2 at *
      have f1 : 160000 * c' ≤ bnd * c + 10000 * ((s1 : ℤ) - s2) := by omega
      have f2 : bnd * c + 10000 * ((s1 : ℤ) - s2) ≤ 160000 * c' + 160000 := by omega
      have g1 := (Int.cast_le (R := ℝ)).2 f1; have g2 := (Int.cast_le (R := ℝ)).2 f2
      rw [Nat.cast_add ((_ : ℕ) / _)] at up ⊢
      generalize (((bnd * ρ + 10000 * (cnt * e)) / 160000 : ℕ) : ℝ) = E at *
      obtain ⟨s3, s4⟩ := abs_le.1 s; obtain ⟨m1, m2⟩ := abs_le.1 m
      rw [step]; push_cast at *
      rw [abs_le]; constructor <;> linarith
    cases i with
    | zero =>
      rw [List.getD_cons_zero, add_zero]
      refine le_trans ?_ (lt_div_succ _ (by positivity))
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, pow_add (2 : ℝ), ← mul_assoc]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
      rw [mul_pow, ← pow_mul, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul, show 4 * ((k + 1) * 2) = 8 * (k + 1) by ring]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      rw [← sq_abs]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [Nat.cast_add, Nat.cast_natAbs, Int.cast_abs]
      linarith [abs_sub_abs_le_abs_sub (X (k + 1)) c']
    | succ i =>
      rw [List.getD_cons_succ, show k + 1 + (i + 1) = k + 1 + 1 + i by omega]
      exact ih (List.forall₂_map_left_iff.2 (hl.imp fun _ _ h => h.next)) near (by omega)
theorem lanesFrom_cons (bnd step c : ℕ) (t : List ℕ) (j a w : ℕ) (ws : List ℕ) : lanesFrom bnd step (c :: t) j a (w :: ws) =
    let x := step * j + bnd; let y := x - 100000 + (100000 - x)
    cond (Nat.beq a c) (lanesFrom bnd step t (j + 1) c ws) (cond (Nat.ble 100000 x)
      ⟨false, 16 * y, (c - a) * w, (a - c) * w, y * ((c - a) * w) / 160000, y * ((a - c) * w) / 160000⟩
      ⟨true, 16 * y, (c - a) * w, (a - c) * w, y * ((a - c) * w) / 160000, y * ((c - a) * w) / 160000⟩ :: lanesFrom bnd step t (j + 1) c ws) := by
  show force (j + 1) (fun j' => cond (Nat.beq a c) (lanesFrom bnd step t j' c ws)
    (force ((c - a) * w) fun p0 => force ((a - c) * w) fun n0 => force (step * j + bnd) fun x => force ((x - 100000) + (100000 - x)) fun y =>
      force (y * p0 / 160000) fun p1 => force (y * n0 / 160000) fun n1 => force (16 * y) fun y' =>
      cond (Nat.ble 100000 x) ⟨false, y', p0, n0, p1, n1⟩ ⟨true, y', p0, n0, n1, p1⟩ :: lanesFrom bnd step t j' c ws)) = _
  simp only [force_eq]
theorem lanes_spec (bnd step g : ℕ) (ω : ℕ → ℝ) (t : List ℕ) (j a : ℕ) (ws : List ℕ) (len : t.length ≤ ws.length) (le : ∀ x ∈ a :: t, x ≤ 2 ^ 63)
    (near : ∀ i < t.length, |(ws.getD i 0 : ℝ) - ω (j + i)| ≤ g) (far : ∀ i < t.length, step * (j + i) + bnd ≤ 200500) :
    ∃ zs : List (ℝ × ℝ), List.Forall₂ (Follows 0 (2 ^ 63 * g) (100500 * (2 ^ 63 * g) / 160000 + 2)) (lanesFrom bnd step t j a ws) zs ∧
      zs.length ≤ t.length ∧ ∀ f : ℝ → ℝ, (zs.map fun z => z.2 * f z.1).sum = ∑ i ∈ range t.length,
        ((t.getD i 0 : ℝ) - (a :: t).getD i 0) * ω (j + i) * f (((step * (j + i) + bnd : ℕ) - 100000) / 10000) := by
  induction t generalizing j a ws with
  | nil => exact ⟨[], .nil, le_rfl, fun _ => by simp⟩
  | cons c t ih =>
    obtain ⟨w, ws, rfl⟩ : ∃ w ws', ws = w :: ws' := by cases ws with
      | nil => simp at len
      | cons w ws => exact ⟨w, ws, rfl⟩
    obtain ⟨zs, z1, z2, z3⟩ := ih (j + 1) c ws (by simpa using len) (fun x hx => le x (List.mem_cons_of_mem _ hx))
      (fun i hi => by simpa [add_assoc, add_comm 1 i] using near (i + 1) (by simpa using hi))
      (fun i hi => by simpa [add_assoc, add_comm 1 i] using far (i + 1) (by simpa using hi))
    have tl (f : ℝ → ℝ) : ∑ i ∈ range (c :: t).length, (((c :: t).getD i 0 : ℝ) - (a :: c :: t).getD i 0) * ω (j + i) *
        f (((step * (j + i) + bnd : ℕ) - 100000) / 10000) =
        ((c : ℝ) - a) * ω j * f (((step * j + bnd : ℕ) - 100000) / 10000) + (zs.map fun z => z.2 * f z.1).sum := by
      rw [List.length_cons, sum_range_succ', z3, add_comm]
      simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero, add_assoc, add_comm 1]
    rw [lanesFrom_cons]
    cases e : Nat.beq a c
    · refine ⟨(((step * j + bnd : ℕ) - 100000) / 10000, ((c : ℝ) - a) * ω j) :: zs, ?_, by simpa using z2, fun f => by rw [tl]; rfl⟩
      simp only [cond_false]
      refine .cons ?_ z1
      have n0 := near 0 (by simp); have f0 := far 0 (by simp)
      rw [List.getD_cons_zero, add_zero] at n0; rw [add_zero] at f0
      have a1 : (a : ℝ) ≤ 2 ^ 63 := by exact_mod_cast le a (by simp)
      have c1 : (c : ℝ) ≤ 2 ^ 63 := by exact_mod_cast le c (by simp)
      have dif : (((c - a) * w : ℕ) : ℝ) - ((a - c) * w : ℕ) = ((c : ℝ) - a) * w := by
        rcases le_total a c with h | h <;> rw [Nat.sub_eq_zero_of_le h] <;> push_cast [Nat.cast_sub h] <;> ring
      have e0 : |(((c - a) * w : ℕ) : ℝ) - ((a - c) * w : ℕ) - ((c : ℝ) - a) * ω j| ≤ (2 ^ 63 * g : ℕ) := by
        rw [dif, ← mul_sub, abs_mul]; push_cast
        exact mul_le_mul (abs_le.2 ⟨by linarith [Nat.cast_nonneg (α := ℝ) c], by linarith [Nat.cast_nonneg (α := ℝ) a]⟩) n0 (abs_nonneg _) (by norm_num)
      generalize step * j + bnd = x at *
      generalize (c - a) * w = p0 at *; generalize (a - c) * w = q0 at *; generalize ((c : ℝ) - a) * ω j = κ at *
      generalize 2 ^ 63 * g = E at *
      set y := x - 100000 + (100000 - x) with hy
      have y1 : y ≤ 100500 := by omega
      have y2 : (y : ℝ) ≤ 100500 := by exact_mod_cast y1
      have e1 : |((y * p0 / 160000 : ℕ) : ℝ) - (y * q0 / 160000 : ℕ) - κ * (y / 160000)| ≤ (100500 * E / 160000 + 2 : ℕ) := by
        have n := div_near (y * p0) (y * q0) (d := 160000) (by norm_num)
        have up := lt_div_succ (100500 * E) (c := 160000) (by norm_num)
        have m := mul_le_mul y2 e0 (abs_nonneg _) (by norm_num)
        rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) y), ← abs_mul] at m
        rw [Nat.cast_add ((_ : ℕ) / _)] at up ⊢
        generalize ((y * p0 / 160000 : ℕ) : ℝ) = P at *; generalize ((y * q0 / 160000 : ℕ) : ℝ) = N at *
        generalize ((100500 * E / 160000 : ℕ) : ℝ) = F at *
        obtain ⟨n1, n2⟩ := abs_le.1 n; obtain ⟨m1, m2⟩ := abs_le.1 m
        push_cast at *
        rw [abs_le]; constructor <;> linarith
      cases s : Nat.ble 100000 x
      · have s' : x < 100000 := lt_of_not_ge fun h => by rw [Nat.ble_eq_true_of_le h] at s; cases s
        have ey : (y : ℝ) = 100000 - x := by rw [show y = 100000 - x by omega, Nat.cast_sub s'.le]; rfl
        refine ⟨by simp only [cond_false, cond_true]; push_cast; rw [ey]; ring, by show 16 * y ≤ _; omega, by simpa [He_zero] using e0, ?_⟩
        rw [← abs_neg] at e1
        refine le_trans (le_of_eq (congrArg _ ?_)) e1
        simp only [cond_false, zero_add, He_one, ey]; ring
      · have s' := Nat.le_of_ble_eq_true s
        have ey : (y : ℝ) = x - 100000 := by rw [show y = x - 100000 by omega, Nat.cast_sub s']; rfl
        refine ⟨by simp only [cond_false, cond_true]; push_cast; rw [ey]; ring, by show 16 * y ≤ _; omega, by simpa [He_zero] using e0, ?_⟩
        refine le_trans (le_of_eq (congrArg _ ?_)) e1
        simp only [cond_true, zero_add, He_one, ey]; ring
    · obtain rfl := Nat.eq_of_beq_eq_true e
      exact ⟨zs, z1, z2.trans (by simp), fun f => by rw [tl]; simp⟩
theorem gapL_ge (l l' : List ℕ) (s : ℕ) : s ≤ gapL l l' s ∧ ∀ i < l.length, i < l'.length → l'.getD i 0 ≤ l.getD i 0 + gapL l l' s := by
  induction l generalizing l' s with
  | nil => exact ⟨le_rfl, fun _ h => by simp at h⟩
  | cons a l ih =>
    cases l' with
    | nil => exact ⟨le_rfl, fun _ _ h => by simp at h⟩
    | cons c l' =>
      have e : gapL (a :: l) (c :: l') s = gapL l l' (max s (c - a)) := (force_eq _ (gapL l l')).trans (by rw [maxN_eq]; rfl)
      obtain ⟨h1, h2⟩ := ih l' (max s (c - a))
      rw [e]
      refine ⟨(le_max_left ..).trans h1, fun i hi hi' => ?_⟩
      cases i with
      | zero => have := (le_max_right ..).trans h1; simp only [List.getD_cons_zero]; omega
      | succ i => exact h2 i (by simpa using hi) (by simpa using hi')

/-! ## The coefficients -/
theorem Fit.plain (h : Fit b R) : AllLive.Witness.Plain b.row :=
  ⟨h.toShape.m_pos, by show b.m ≤ 100; rcases h.m with e | e <;> omega, by linarith [h.B_mem.2], h.last, by linarith [h.p_mem.1]⟩
theorem squares_length (w J : ℕ) : (squares b w J).length = J := by simp only [squares, force_eq, forceL_eq, runL_length]
theorem squares_spec (h : Fit b R) (w : ℕ) {J i : ℕ} (hi : i < J) :
    coefH (δf b.row.B (rule b.row)) (i + 1) ^ 2 ≤ (squares b w J).getD i 0 / 2 ^ 200 := by
  have m0 := h.toShape.m_pos
  have mr : (0 : ℝ) < b.m := by exact_mod_cast m0
  have s0 : 0 < 2 ^ w := by positivity
  have d0 : 0 < 2 * b.m ^ 2 := by positivity
  have d2 : 2 ≤ 2 * b.m ^ 2 := by nlinarith
  have s1 : (0 : ℝ) < S1 := by exact_mod_cast S1_pos
  have p0 : 0 < b.row.p := by linarith [h.p_mem.1]
  obtain ⟨r1, r2⟩ := AllLive.Witness.sqrt_two_pi
  have one : ((2 ^ w : ℕ) : ℝ) = 2 ^ w * exp 0 := by simp
  simp only [squares, force_eq, forceL_eq]
  set lo := chain w 0 _ (10 * b.m + 1) (2 ^ w) _
  set hi' := chain w 1 _ (10 * b.m + 1) (2 ^ w) _
  set A := 250662827463100050241 * b.plo * 2 ^ 63 * 2 ^ w / (10 ^ 20 * S1)
  set A' := 250662827463100050243 * b.phi * 2 ^ 63 * 2 ^ w / (10 ^ 20 * S1) + 1
  have expo (k : ℕ) : 0 + (k : ℝ) * -(((1 : ℕ) : ℝ) / (2 * b.m ^ 2 : ℕ)) + k * (k - 1) / 2 * -((2 : ℝ) / (2 * b.m ^ 2 : ℕ)) = -((k : ℝ) / b.m) ^ 2 / 2 := by
    push_cast; field_simp; ring
  have encl {k : ℕ} (hk : k < 10 * b.m + 1) : |(lo.getD k 0 : ℝ) - 2 ^ w * exp (-((k : ℝ) / b.m) ^ 2 / 2)| ≤ gapL lo hi' 0 := by
    have a1 := neg_le (n := 72) (a := 1) s0 d0 (by omega) (by norm_num); have a2 := neg_le (n := 72) (a := 2) s0 d0 d2 (by norm_num)
    have c1 := le_neg (n := 72) (a := 1) s0 d0 (by norm_num); have c2 := le_neg (n := 72) (a := 2) s0 d0 (by norm_num)
    rw [Nat.cast_pow 2 w, Nat.cast_ofNat] at a1 a2 c1 c2
    have u := chain_le a2 one.le a1 hk; have v := le_chain c2 one.ge c1 hk
    have z := (Nat.cast_le (α := ℝ)).2 ((gapL_ge lo hi' 0).2 k (by rw [chain_length]; exact hk) (by rw [chain_length]; exact hk))
    rw [expo] at u v; rw [Nat.cast_add] at z
    have := Nat.cast_nonneg (α := ℝ) (gapL lo hi' 0)
    rw [abs_le]; constructor <;> linarith
  have llen : lo.length = 10 * b.m + 1 := chain_length ..
  have tlen : b.tab.tail.length = 20 * b.m + 1 := by rw [List.length_tail, h.len]; rfl
  have tab : b.tab.headD 0 :: b.tab.tail = b.tab := by
    have := h.len
    cases e : b.tab with
    | nil => simp [e] at this
    | cons a l => rfl
  have stp : ((10000 / b.m : ℕ) : ℝ) = 10000 / b.m := by rcases h.m with e | e <;> rw [e] <;> norm_num
  obtain ⟨zs, z1, z2, z3⟩ := lanes_spec b.bnd (10000 / b.m) (gapL lo hi' 0) (fun j => 2 ^ w * exp (-edge b.row j ^ 2 / 2)) b.tab.tail 0 (b.tab.headD 0)
    (lo.reverse ++ lo.tail) (by simp [tlen, llen]; omega) (tab.symm ▸ h.le) (fun j hj => by
      rw [tlen] at hj
      have ed : edge b.row (0 + j) = ((j : ℝ) - 10 * b.m) / b.m := by
        show ((0 + j : ℕ) : ℝ) / b.m - 10 = _; rw [zero_add]; field_simp
      rw [ed]
      rcases le_or_gt j (10 * b.m) with c | c
      · rw [List.getD_append _ _ _ _ (by simp [llen]; omega), List.getD_eq_getElem?_getD, List.getElem?_reverse (by omega),
          ← List.getD_eq_getElem?_getD, llen, show 10 * b.m + 1 - 1 - j = 10 * b.m - j by omega]
        have := encl (k := 10 * b.m - j) (by omega)
        rwa [Nat.cast_sub c, ← neg_sq, ← neg_div, neg_sub, Nat.cast_mul, Nat.cast_ofNat] at this
      · rw [List.getD_append_right _ _ _ _ (by simp [llen]; omega), List.length_reverse, llen, List.getD_eq_getElem?_getD, List.getElem?_tail,
          ← List.getD_eq_getElem?_getD, show j - (10 * b.m + 1) + 1 = j - 10 * b.m by omega]
        have := encl (k := j - 10 * b.m) (by omega)
        rwa [Nat.cast_sub c.le, Nat.cast_mul, Nat.cast_ofNat] at this)
    fun j hj => by
      have := h.bnd.2
      rw [tlen] at hj
      rcases h.m with e | e <;> rw [e] at hj ⊢ <;> omega
  set T : ℝ := √(2 * π) * 2 ^ 63 * 2 ^ w
  have T0 : 0 < T := by positivity
  let X (k : ℕ) : ℝ := T * AllLive.Witness.moment b.row k / 16 ^ k
  have step (k : ℕ) : X (k + 1) = (b.bnd * X k + 10000 * (zs.map fun z => z.2 * (He k z.1 / 16 ^ k)).sum) / 160000 := by
    rw [z3 fun x => He k x / 16 ^ k, tlen, tab]
    simp only [X, AllLive.Witness.moment_succ', b.B_eq]
    have : T * ∑ j ∈ range (20 * b.row.m + 1), jump b.row j * (AllLive.Witness.pdf0 (edge b.row j) * He k (edge b.row j + b.bnd / 10 ^ 4)) =
        16 ^ k * ∑ j ∈ range (20 * b.m + 1), ((b.tab.tail.getD j 0 : ℝ) - b.tab.getD j 0) * (2 ^ w * exp (-edge b.row (0 + j) ^ 2 / 2)) *
          (He k (((10000 / b.m * (0 + j) + b.bnd : ℕ) - 100000) / 10000) / 16 ^ k) := by
      rw [mul_sum, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have x : (((10000 / b.m * (0 + j) + b.bnd : ℕ) : ℝ) - 100000) / 10000 = edge b.row j + b.bnd / 10 ^ 4 := by
        rw [zero_add, Nat.cast_add, Nat.cast_mul, stp]; show _ = (j : ℝ) / b.m - 10 + _; field_simp; ring
      have q : √(2 * π) ≠ 0 := by positivity
      rw [x, zero_add, jump, h.toShape.entry_eq, h.toShape.entry_eq, List.getD_eq_getElem?_getD (l := b.tab.tail), List.getElem?_tail,
        ← List.getD_eq_getElem?_getD]
      simp only [T, AllLive.Witness.pdf0, ProbabilityTheory.gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
      field_simp
    rw [mul_add, this]
    generalize (∑ j ∈ range (20 * b.m + 1), _ : ℝ) = sm
    field_simp; ring
  have X0 : X 0 = √(2 * π) * b.row.p * 2 ^ 63 * 2 ^ w := by simp only [X, T, AllLive.Witness.moment_zero]; ring
  have lo0 : (A : ℝ) ≤ X 0 := by
    refine Nat.cast_div_le.trans ?_
    rw [X0, div_le_iff₀ (Nat.cast_pos.2 (Nat.mul_pos (by norm_num) S1_pos))]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have := mul_le_mul (show (250662827463100050241 : ℝ) ≤ √(2 * π) * 10 ^ 20 by linarith) h.plo (Nat.cast_nonneg _) (by positivity)
    calc _ ≤ √(2 * π) * 10 ^ 20 * (S1 * b.row.p) * 2 ^ 63 * 2 ^ w := by gcongr
      _ = _ := by ring
  have hi0 : X 0 ≤ A' := by
    refine le_trans ?_ (lt_div_succ _ (Nat.mul_pos (by norm_num) S1_pos))
    rw [X0, le_div_iff₀ (Nat.cast_pos.2 (Nat.mul_pos (by norm_num) S1_pos))]
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have := mul_le_mul (show √(2 * π) * 10 ^ 20 ≤ (250662827463100050243 : ℝ) by linarith) h.phi (by positivity) (by norm_num)
    calc _ = √(2 * π) * 10 ^ 20 * (S1 * b.row.p) * 2 ^ 63 * 2 ^ w := by ring
      _ ≤ _ := by gcongr
  have AA : A ≤ A' := by exact_mod_cast lo0.trans hi0
  have A0 : 0 < A := by
    refine Nat.div_pos ?_ (Nat.mul_pos (by norm_num) S1_pos)
    have := h.lo
    calc 10 ^ 20 * S1 ≤ 250662827463100050241 * b.plo * 1 * 1 := by omega
      _ ≤ _ := by gcongr <;> exact Nat.one_le_two_pow
  have key := runL_bound A0 (z2.trans tlen.le) step J (k := 0) (c := A) (ρ := A' - A) z1
    (by rw [Nat.cast_sub AA, Int.cast_natCast, abs_le]; constructor <;> linarith) hi
  rw [Nat.factorial_zero, mul_one, zero_add, add_comm 1 i] at key
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ key
  have A1 : (0 : ℝ) < A := by exact_mod_cast A0
  have f0 : (0 : ℝ) < ((i + 1).factorial : ℕ) := by positivity
  rw [AllLive.Witness.coefH_δf h.plain, if_neg (Nat.succ_ne_zero i), div_pow, mul_pow, Real.sq_sqrt f0.le, mul_div_right_comm]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have e : X (i + 1) * 16 ^ (i + 1) = T * AllLive.Witness.moment b.row (i + 1) := div_mul_cancel₀ _ (by positivity)
  have a2 : (A : ℝ) * A ≤ (T * b.row.p) ^ 2 := by
    rw [← sq]; exact pow_le_pow_left₀ A1.le (lo0.trans_eq (by rw [X0]; simp only [T]; ring)) 2
  rw [e]
  calc _ = (T * AllLive.Witness.moment b.row (i + 1)) ^ 2 / ((T * b.row.p) ^ 2 * (i + 1).factorial) := by field_simp
    _ ≤ _ := by gcongr

/-! ## The main term -/
theorem le_hornerUp (a x : ℕ) {d : ℕ} (hd : 0 < d) (l : List ℕ) :
    ∑ i ∈ range l.length, (a / d : ℝ) ^ (i + 1) * l.getD i 0 + (a / d) ^ (l.length + 1) * x ≤ hornerUp a d x l := by
  induction l with
  | nil => exact le_trans (le_of_eq (by simp; ring)) (lt_div_succ (x * a) hd)
  | cons u l ih =>
    refine le_trans ?_ (lt_div_succ ((u + hornerUp a d x l) * a) hd)
    rw [List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_succ' (a / d : ℝ) (_ + 1), mul_assoc, ← mul_sum]
    have := mul_le_mul_of_nonneg_left ih (show (0 : ℝ) ≤ a / d by positivity)
    push_cast; rw [mul_div_assoc]; linarith
theorem pow_gap_le {N d : ℝ≥0∞} {n e : ℝ} (n0 : 0 ≤ n) (e0 : 0 ≤ e) (hN : N ≤ .ofReal n) (hd : d ≤ .ofReal e) (k : ℕ) :
    (N + d) ^ k - N ^ k ≤ .ofReal ((n + e) ^ k - n ^ k) := by
  lift N to NNReal using ne_top_of_le_ne_top ENNReal.ofReal_ne_top hN
  lift d to NNReal using ne_top_of_le_ne_top ENNReal.ofReal_ne_top hd
  have a : (N : ℝ) ≤ n := by simpa [ENNReal.le_ofReal_iff_toReal_le, n0] using hN
  have b : (d : ℝ) ≤ e := by simpa [ENNReal.le_ofReal_iff_toReal_le, e0] using hd
  have : ((N : ℝ) + d) ^ k - N ^ k ≤ (n + e) ^ k - n ^ k := by
    rw [← Commute.mul_geom_sum₂ (.all _ _), ← Commute.mul_geom_sum₂ (.all (n + e) n), add_sub_cancel_left, add_sub_cancel_left]
    gcongr
  rw [tsub_le_iff_right, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal (p := d), ← ENNReal.ofReal_add N.coe_nonneg d.coe_nonneg,
    ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow N.coe_nonneg,
    ← ENNReal.ofReal_add (sub_nonneg.2 (pow_le_pow_left₀ n0 (by linarith) k)) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith)
theorem W_cast : (W : ℝ) = 2 ^ 100 := by rw [W_eq]; norm_num
theorem sharpN_le (h : Fit b R) {sq : List ℕ} {chi g r : ℕ} (hsq : ∀ i < sq.length, coefH (δf b.row.B (rule b.row)) (i + 1) ^ 2 ≤ sq.getD i 0 / 2 ^ 200)
    (hchi : ∫ x, δf b.row.B (rule b.row) x ^ 2 ∂γ1 ≤ chi / 2 ^ 200) (hr : r ≤ g) (hg : 0 < g) :
    sharpN b.γ g b.row.B (rule b.row) r ≤ .ofReal (sqrtHi (hornerUp ((b.V - 3050000) * r) (b.V * g) chi sq) / W) := by
  obtain ⟨γ0, γ1'⟩ := h.γ_mem
  have v0 : 0 < b.V := by have := h.V.1; omega
  have v : (0 : ℝ) < b.V := by exact_mod_cast v0
  have g0 : (0 : ℝ) < g := by exact_mod_cast hg
  have q0 : 0 ≤ b.γ * r / g := by positivity
  have q1 : b.γ * r / g < 1 := by
    have : (r : ℝ) ≤ g := by exact_mod_cast hr
    rw [div_lt_one g0]; nlinarith [Nat.cast_nonneg (α := ℝ) r]
  have e : (((b.V - 3050000) * r : ℕ) : ℝ) / (b.V * g : ℕ) = b.γ * r / g := by
    rw [Nat.cast_mul, Nat.cast_sub h.V.1.le, Base.γ]; push_cast; field_simp
  have H := le_hornerUp ((b.V - 3050000) * r) chi (Nat.mul_pos v0 hg) sq
  have Q := (Nat.cast_le (α := ℝ)).2 (le_sqrtHi (hornerUp ((b.V - 3050000) * r) (b.V * g) chi sq))
  rw [e] at H; rw [Nat.cast_pow] at Q
  refine AllLive.Witness.n2_Tr_le_head (Real.sqrt_nonneg _) ((Real.sqrt_lt' one_pos).2 (by linarith))
    AllLive.Witness.measurable_δf (AllLive.Witness.memLp_δf h.plain) (sq.length + 1) (by positivity) (Real.sq_sqrt q0).le hchi ?_
  rw [sum_range_succ', AllLive.Witness.coefH_δf h.plain 0, if_pos rfl, div_pow _ (W : ℝ), W_cast, ← pow_mul (2 : ℝ), le_div_iff₀ (by positivity)]
  refine le_trans ?_ (H.trans Q)
  rw [add_mul, add_mul, sum_mul, mul_assoc _ (_ / _), div_mul_cancel₀ _ (by positivity), zero_pow two_ne_zero, mul_zero, zero_mul, add_zero]
  refine add_le_add_left (sum_le_sum fun i hi => ?_) _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (by positivity)).1 (hsq i (mem_range.1 hi))) (by positivity)
theorem mains_succ {α : Type} (sq : List ℕ) (chi g r : ℕ) (k : ℕ → ℕ → α) : mains b sq chi g (r + 1) k =
    let N := sqrtHi (hornerUp ((b.V - 3050000) * (r + 1)) (b.V * g) chi sq)
    mains b sq chi g r fun L D => k (L + (g.choose (r + 1) * N ^ (r + 1) / W ^ r + 1))
      (D + (g.choose (r + 1) * ((N + 2 ^ 47) ^ (r + 1) - N ^ (r + 1)) / W ^ r + 1)) := by
  show force (r + 1) (fun r' => force (sqrtHi (hornerUp ((b.V - 3050000) * r') (b.V * g) chi sq)) fun N => force (binom g r') fun C =>
    force (W ^ r) fun d => mains b sq chi g r fun L D => force (L + (C * N ^ r' / d + 1)) fun L' =>
      force (D + (C * ((N + 2 ^ 47) ^ r' - N ^ r') / d + 1)) fun D' => k L' D') = _
  simp only [force_eq, binom_eq]
theorem mains_spec (h : Fit b R) {sq : List ℕ} {chi g : ℕ} (hsq : ∀ i < sq.length, coefH (δf b.row.B (rule b.row)) (i + 1) ^ 2 ≤ sq.getD i 0 / 2 ^ 200)
    (hchi : ∫ x, δf b.row.B (rule b.row) x ^ 2 ∂γ1 ≤ chi / 2 ^ 200) : ∃ L D : ℕ, (∀ (α : Type) (k : ℕ → ℕ → α), mains b sq chi g g k = k L D) ∧
      sharpL b.γ g b.row.B (rule b.row) ≤ .ofReal (L / W) ∧ sharpLD b.γ g b.row.B (rule b.row) (env h.toShape) ≤ .ofReal (2 * D / W) := by
  have W0 : 0 < W := by rw [W_eq]; positivity
  have Wr : (0 : ℝ) < W := by exact_mod_cast W0
  have part (r : ℕ) (hr : r ≤ g) : ∃ L D : ℕ, (∀ (α : Type) (k : ℕ → ℕ → α), mains b sq chi g r k = k L D) ∧
      ∑ i ∈ Icc 1 r, (g.choose i : ℝ≥0∞) * sharpN b.γ g b.row.B (rule b.row) i ^ i ≤ .ofReal (L / W) ∧
      ∑ i ∈ Icc 1 r, (g.choose i : ℝ≥0∞) * ((sharpN b.γ g b.row.B (rule b.row) i + sharpD b.γ g b.row.B (rule b.row) (env h.toShape) i) ^ i -
        sharpN b.γ g b.row.B (rule b.row) i ^ i) ≤ .ofReal (D / W) := by
    induction r with
    | zero => exact ⟨0, 0, fun _ _ => rfl, by simp, by simp⟩
    | succ r ih =>
      obtain ⟨L, D, e, l, d⟩ := ih (by omega)
      have n := sharpN_le h hsq hchi hr (by omega)
      have dd := sharpD_le h hr
      refine ⟨_, _, fun α k => by rw [mains_succ]; exact e .., ?_, ?_⟩ <;>
        rw [sum_Icc_succ_top (by omega), Nat.cast_add, add_div, ENNReal.ofReal_add (by positivity) (by positivity)]
      · refine add_le_add l ((mul_le_mul_right (pow_le_pow_left' n _) _).trans ?_)
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (lt_div_succ _ (by positivity)) Wr.le))
        push_cast; rw [div_pow, pow_succ (W : ℝ)]; field_simp
      · refine add_le_add d ((mul_le_mul_right (pow_gap_le (by positivity) (by positivity) n dd _) _).trans ?_)
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (lt_div_succ _ (by positivity)) Wr.le))
        have : (1 / 2 ^ 53 : ℝ) = (2 ^ 47 : ℕ) / W := by rw [W_cast]; norm_num
        rw [this, ← add_div, ← Nat.cast_add, Nat.cast_mul, Nat.cast_sub (Nat.pow_le_pow_left (Nat.le_add_right ..) _), Nat.cast_pow, Nat.cast_pow,
          Nat.cast_pow W, div_pow, div_pow, pow_succ (W : ℝ)]
        field_simp
  obtain ⟨L, D, e, l, d⟩ := part g le_rfl
  refine ⟨L, D, e, l, (mul_le_mul_right d 2).trans_eq ?_⟩
  rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), mul_div_assoc]
end RoomLocal.Tables.Proof
