import Model.Smooth.Theta1
set_option linter.unusedSectionVars false
namespace Sm
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo exp tsum rho th

open Classical in
/-- The limit of the Riemann sums (1/N) Σ_k exp(−(k/N)²/2t), that is √(2πt). -/
noncomputable def G (t : ℝ) : ℝ :=
  if h : ∃ y, IsLim (fun N : Nat => th ((N : ℝ) * N * t) 0 / (N : ℝ)) y then Classical.choose h else 0
noncomputable def kappa : ℝ := G 1 * G 1
noncomputable def eps (t : ℝ) : ℝ := th t 0 / G t - 1

variable {s t t' c c' x y : ℝ}

theorem sq_var_pos (ht : 0 < t) {N : Nat} (hN : 0 < N) : 0 < (N : ℝ) * N * t :=
  Noise.mul_pos' (Noise.mul_pos' (Noise.cast_pos hN) (Noise.cast_pos hN)) ht

theorem th_sq_near (ht : 0 < t) {M : Nat} (hM : 0 < M) (c : ℝ) :
    th ((M : ℝ) * M * t) c ≤ (M : ℝ) * (th t 0 + 2) ∧ (M : ℝ) * (th t 0 - 2) ≤ th ((M : ℝ) * M * t) c := by
  rw [← th_split ht hM c, ← sumTo_const, ← sumTo_const]
  constructor
  · exact sumTo_le (fun j _ => th_le_add_two ht _ _)
  · exact sumTo_le (fun j _ => by have := th_le_add_two ht 0 ((c - (j : ℝ)) / (M : ℝ)); grind)

theorem th_cross (ht : 0 < t) {N M : Nat} (hN : 0 < N) (hM : 0 < M) :
    (M : ℝ) * th ((N : ℝ) * N * t) 0 ≤ (N : ℝ) * th ((M : ℝ) * M * t) 0 + 2 * N + 2 * M := by
  have a := (th_sq_near (sq_var_pos ht hN) hM 0).2
  have b := (th_sq_near (sq_var_pos ht hM) hN 0).1
  rw [show (N : ℝ) * N * ((M : ℝ) * M * t) = (M : ℝ) * M * ((N : ℝ) * N * t) by grind] at b
  generalize th ((M : ℝ) * M * ((N : ℝ) * N * t)) 0 = X at *
  generalize th ((N : ℝ) * N * t) 0 = A at *
  generalize th ((M : ℝ) * M * t) 0 = B at *
  grind

theorem small_div (C : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ N0 : Nat, 0 < N0 ∧ ∀ M : Nat, N0 ≤ M → C ≤ (M : ℝ) * ε := by
  obtain ⟨n, hn⟩ := Real.archimedean (C * ε⁻¹)
  refine ⟨n + 1, by omega, fun M hM => ?_⟩
  have h1 : (n : ℝ) ≤ (M : ℝ) := Noise.cast_le (by omega)
  have h2 := Noise.mul_le_right (Std.le_of_lt hε) (Std.le_trans hn h1)
  have m := Field.mul_inv_cancel (a := ε) (by grind)
  generalize ε⁻¹ = i at *
  have e : C * i * ε = C := by grind
  rwa [e] at h2

theorem mul_div_self (X : ℝ) {N : Nat} (hN : 0 < N) : (N : ℝ) * (X / (N : ℝ)) = X := by
  have m := Field.mul_inv_cancel (Noise.cast_ne (K := ℝ) hN)
  rw [Field.div_eq_mul_inv]
  generalize (N : ℝ)⁻¹ = i at *
  grind

theorem lim_le_of_near {x : Nat → ℝ} {y b C : ℝ} (h : IsLim x y) (hb : ∀ M : Nat, 0 < M → (M : ℝ) * (x M - b) ≤ C) :
    y ≤ b := by
  apply le_of_forall_pos
  intro ε hε
  obtain ⟨M0, h0⟩ := h (ε / 2) (by grind)
  obtain ⟨N0, n0, hn⟩ := small_div C (ε := ε / 2) (by grind)
  have a := (h0 (M0 + N0) (by omega)).2
  have b1 := Std.le_trans (hb (M0 + N0) (by omega)) (hn (M0 + N0) (by omega))
  have b2 := Noise.le_of_mul_le (Noise.cast_pos (K := ℝ) (a := M0 + N0) (by omega)) b1
  grind

theorem lim_ge_of_near {x : Nat → ℝ} {y b C : ℝ} (h : IsLim x y) (hb : ∀ M : Nat, 0 < M → (M : ℝ) * (b - x M) ≤ C) :
    b ≤ y := by
  apply le_of_forall_pos
  intro ε hε
  obtain ⟨M0, h0⟩ := h (ε / 2) (by grind)
  obtain ⟨N0, n0, hn⟩ := small_div C (ε := ε / 2) (by grind)
  have a := (h0 (M0 + N0) (by omega)).1
  have b1 := Std.le_trans (hb (M0 + N0) (by omega)) (hn (M0 + N0) (by omega))
  have b2 := Noise.le_of_mul_le (Noise.cast_pos (K := ℝ) (a := M0 + N0) (by omega)) b1
  grind

theorem G_isLim (ht : 0 < t) : IsLim (fun N : Nat => th ((N : ℝ) * N * t) 0 / (N : ℝ)) (G t) := by
  have ex : ∃ y, IsLim (fun N : Nat => th ((N : ℝ) * N * t) 0 / (N : ℝ)) y := by
    apply Real.complete
    intro ε hε
    obtain ⟨N0, n0, hn⟩ := small_div 4 hε
    refine ⟨N0, fun m n hm hn' => ?_⟩
    have m0 : (0 : ℝ) < (m : ℝ) := Noise.cast_pos (by omega)
    have n1 : (0 : ℝ) < (n : ℝ) := Noise.cast_pos (by omega)
    have cr := th_cross ht (N := m) (M := n) (by omega) (by omega)
    have e1 := mul_div_self (th ((m : ℝ) * m * t) 0) (N := m) (by omega)
    have e2 := mul_div_self (th ((n : ℝ) * n * t) 0) (N := n) (by omega)
    have k1 := Noise.mul_le_left (Std.le_of_lt n1) (hn m hm)
    have k2 := Noise.mul_le_left (Std.le_of_lt m0) (hn n hn')
    apply Noise.le_of_mul_le (Noise.mul_pos' m0 n1)
    show (m : ℝ) * n * (th ((m : ℝ) * m * t) 0 / (m : ℝ) - th ((n : ℝ) * n * t) 0 / (n : ℝ)) ≤ (m : ℝ) * n * ε
    generalize th ((m : ℝ) * m * t) 0 / (m : ℝ) = gm at *
    generalize th ((n : ℝ) * n * t) 0 / (n : ℝ) = gn at *
    rw [← e1, ← e2] at cr
    generalize (m : ℝ) = p at *
    generalize (n : ℝ) = r at *
    have e3 : p * r * (gm - gn) = r * (p * gm) - p * (r * gn) := by grind
    have e4 : p * r * ε = r * (p * ε) := by grind
    have e5 : p * (r * ε) = r * (p * ε) := by grind
    rw [e3, e4]; rw [e5] at k2
    generalize r * (p * gm) = A at *
    generalize p * (r * gn) = B at *
    generalize r * (p * ε) = E at *
    grind
  unfold G
  rw [dif_pos ex]
  exact Classical.choose_spec ex

attribute [local irreducible] G

theorem G_near0 (ht : 0 < t) {N : Nat} (hN : 0 < N) :
    th ((N : ℝ) * N * t) 0 ≤ (N : ℝ) * G t + 2 ∧ (N : ℝ) * G t ≤ th ((N : ℝ) * N * t) 0 + 2 := by
  have lim := IsLim.smul (N : ℝ) (G_isLim ht)
  constructor
  · have := lim_ge_of_near lim (b := th ((N : ℝ) * N * t) 0 - 2) (C := 2 * N) (fun M hM => by
      have cr := th_cross ht hN hM
      have e := mul_div_self (th ((M : ℝ) * M * t) 0) hM
      generalize th ((M : ℝ) * M * t) 0 / (M : ℝ) = g at *
      rw [← e] at cr
      generalize th ((N : ℝ) * N * t) 0 = A at *
      grind)
    grind
  · exact lim_le_of_near lim (C := 2 * N) (fun M hM => by
      have cr := th_cross ht hM hN
      have e := mul_div_self (th ((M : ℝ) * M * t) 0) hM
      generalize th ((M : ℝ) * M * t) 0 / (M : ℝ) = g at *
      rw [← e] at cr
      generalize th ((N : ℝ) * N * t) 0 = A at *
      grind)

theorem G_near (ht : 0 < t) {N : Nat} (hN : 0 < N) (c : ℝ) :
    th ((N : ℝ) * N * t) c ≤ (N : ℝ) * G t + 4 ∧ (N : ℝ) * G t ≤ th ((N : ℝ) * N * t) c + 4 := by
  have a := G_near0 ht hN
  have b1 := th_le_add_two (sq_var_pos ht hN) c 0
  have b2 := th_le_add_two (sq_var_pos ht hN) 0 c
  generalize (N : ℝ) * G t = X at *
  constructor <;> grind

theorem G_pos (ht : 0 < t) : 0 < G t := by
  have key : rho t 1 ≤ G t := by
    apply le_of_forall_nat (C := 4)
    intro N hN
    have T := sq_var_pos ht hN
    have a := ((th_hasSum T 0).ub.inj (T := All) (fun n : Nat => (n : Int)) (fun _ _ => trivial)
      (fun _ _ _ _ h => by omega)).sumTo_le N
    have b : sumTo N (fun _ => rho t 1) ≤ sumTo N (fun n : Nat => rho ((N : ℝ) * N * t) ((((n : Int)) : ℝ) - 0)) :=
      sumTo_le (fun n hn => by
        rw [← rho_scale (h := (N : ℝ)) (Noise.cast_ne hN) ht 1, Ring.intCast_natCast]
        apply rho_anti T
        have h1 := Noise.cast_nonneg (K := ℝ) n
        have h2 : (n : ℝ) ≤ (N : ℝ) := Noise.cast_le (by omega)
        exact Noise.mul_le_mul4 (by grind) (by grind) (by grind) (by grind))
    rw [sumTo_const] at b
    exact Std.le_trans b (Std.le_trans a (G_near ht hN 0).1)
  have := rho_pos t 1
  grind

theorem G_mono (ht : 0 < t) (h : t ≤ t') : G t ≤ G t' := by
  apply le_of_forall_nat (C := 8)
  intro N hN
  have n0 := Noise.cast_nonneg (K := ℝ) N
  have a := (G_near ht hN 0).2
  have b := (G_near (t := t') (by grind) hN 0).1
  have c := th_mono (sq_var_pos ht hN) (Noise.mul_le_left (Noise.mul_nonneg' n0 n0) h) 0
  generalize (N : ℝ) * G t = X at *
  generalize (N : ℝ) * G t' = Y at *
  grind

theorem G_nat_scale (ht : 0 < t) {M : Nat} (hM : 0 < M) : G ((M : ℝ) * M * t) = (M : ℝ) * G t := by
  have key : ∀ N : Nat, 0 < N → (N : ℝ) * G ((M : ℝ) * M * t) ≤ (N : ℝ) * ((M : ℝ) * G t) + 8 ∧
      (N : ℝ) * ((M : ℝ) * G t) ≤ (N : ℝ) * G ((M : ℝ) * M * t) + 8 := fun N hN => by
    have a := G_near (sq_var_pos ht hM) hN 0
    have b := G_near ht (N := N * M) (Nat.mul_pos hN hM) 0
    rw [Noise.cast_mul, show (N : ℝ) * M * ((N : ℝ) * M) * t = (N : ℝ) * N * ((M : ℝ) * M * t) by grind,
      Semiring.mul_assoc (N : ℝ) (M : ℝ) (G t)] at b
    generalize (N : ℝ) * G ((M : ℝ) * M * t) = X at *
    generalize (N : ℝ) * ((M : ℝ) * G t) = Y at *
    constructor <;> grind
  exact Std.le_antisymm (le_of_forall_nat (fun N hN => (key N hN).1)) (le_of_forall_nat (fun N hN => (key N hN).2))

theorem exists_nat_sqrt {y : ℝ} (hy : 0 ≤ y) : ∃ n : Nat, (n : ℝ) * n ≤ y ∧ y < ((n : ℝ) + 1) * ((n : ℝ) + 1) := by
  have ind : ∀ K : Nat, y < (K : ℝ) * K → ∃ n : Nat, (n : ℝ) * n ≤ y ∧ y < ((n : ℝ) + 1) * ((n : ℝ) + 1) := by
    intro K
    induction K with
    | zero => intro h; rw [Noise.cast_zero] at h; grind
    | succ K ih =>
      intro h
      by_cases c : y < (K : ℝ) * K
      · exact ih c
      · rw [Noise.cast_add, Noise.cast_one] at h
        exact ⟨K, by grind, h⟩
  obtain ⟨K, hK⟩ := Real.archimedean y
  apply ind (K + 1)
  have k0 := Noise.cast_nonneg (K := ℝ) K
  have k1 := Noise.mul_nonneg' k0 k0
  rw [Noise.cast_add, Noise.cast_one]
  grind

theorem kappa_pos : 0 < kappa := by
  have g := G_pos (t := 1) (by grind)
  exact Noise.mul_pos' g g

theorem G_sq (ht : 0 < t) : G t * G t = kappa * t := by
  have hg := G_pos (t := 1) (by grind)
  have gt := G_pos ht
  have kp := kappa_pos
  have key : ∀ N : Nat, 0 < N → (N : ℝ) * (G t * G t) ≤ (N : ℝ) * (kappa * t) + (t + 2) * kappa ∧
      (N : ℝ) * (kappa * t) ≤ (N : ℝ) * (G t * G t) + (t + 2) * kappa := fun N hN => by
    have T := sq_var_pos ht hN
    have n0 : (0 : ℝ) < (N : ℝ) := Noise.cast_pos hN
    have n1 : (1 : ℝ) ≤ (N : ℝ) := by rw [← Noise.cast_one]; exact Noise.cast_le hN
    obtain ⟨n, h1, h2⟩ := exists_nat_sqrt (Std.le_of_lt T)
    have m0 := Noise.cast_nonneg (K := ℝ) n
    have sc := G_nat_scale ht hN
    have up : (N : ℝ) * G t ≤ ((n : ℝ) + 1) * G 1 := by
      have a := G_nat_scale (t := 1) (by grind) (M := n + 1) (by omega)
      rw [Noise.cast_add, Noise.cast_one] at a
      rw [← sc, ← a]
      exact G_mono T (by grind)
    have lo : (n : ℝ) * G 1 ≤ (N : ℝ) * G t := by
      rcases Nat.eq_zero_or_pos n with e | e
      · rw [e, Noise.cast_zero]; have := Noise.mul_pos' n0 gt; grind
      · rw [← sc, ← G_nat_scale (t := 1) (by grind) e]
        exact G_mono (sq_var_pos (by grind) e) (by grind)
    have u2 := Noise.mul_le_mul4 (Std.le_of_lt (Noise.mul_pos' n0 gt)) up (Std.le_of_lt (Noise.mul_pos' n0 gt)) up
    have l2 := Noise.mul_le_mul4 (Noise.mul_nonneg' m0 (Std.le_of_lt hg)) lo (Noise.mul_nonneg' m0 (Std.le_of_lt hg)) lo
    have two : 2 * (n : ℝ) ≤ (N : ℝ) * (t + 1) := by
      apply Noise.le_of_mul_le n0
      have := th_sq_nonneg ((n : ℝ) - N)
      grind
    have u3 := Noise.mul_le_right (Std.le_of_lt kp)
      (show ((n : ℝ) + 1) * ((n : ℝ) + 1) ≤ (N : ℝ) * N * t + (N : ℝ) * (t + 2) by grind)
    have l3 := Noise.mul_le_right (Std.le_of_lt kp)
      (show (N : ℝ) * N * t ≤ (n : ℝ) * n + (N : ℝ) * (t + 2) by grind)
    unfold kappa at *
    generalize G t = g at *
    generalize G 1 = g1 at *
    generalize (N : ℝ) = p at *
    generalize (n : ℝ) = r at *
    constructor
    · apply Noise.le_of_mul_le n0
      have e1 : p * (p * (g * g)) = p * g * (p * g) := by grind
      have e2 : p * (p * (g1 * g1 * t) + (t + 2) * (g1 * g1)) = (p * p * t + p * (t + 2)) * (g1 * g1) := by grind
      have e3 : (r + 1) * g1 * ((r + 1) * g1) = (r + 1) * (r + 1) * (g1 * g1) := by grind
      rw [e1, e2]; rw [e3] at u2
      exact Std.le_trans u2 u3
    · apply Noise.le_of_mul_le n0
      have e1 : p * (p * (g1 * g1 * t)) = p * p * t * (g1 * g1) := by grind
      have e2 : p * (p * (g * g) + (t + 2) * (g1 * g1)) = p * g * (p * g) + p * (t + 2) * (g1 * g1) := by grind
      have e3 : (r * r + p * (t + 2)) * (g1 * g1) = r * g1 * (r * g1) + p * (t + 2) * (g1 * g1) := by grind
      rw [e1, e2]; rw [e3] at l3
      generalize p * (t + 2) * (g1 * g1) = E at *
      generalize p * g * (p * g) = A at *
      generalize r * g1 * (r * g1) = B at *
      generalize p * p * t * (g1 * g1) = F at *
      grind
  exact Std.le_antisymm (le_of_forall_nat (fun N hN => (key N hN).1)) (le_of_forall_nat (fun N hN => (key N hN).2))

theorem eq_of_sq_eq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : a * a = b * b) : a = b := by
  have m := Field.mul_inv_cancel (a := a + b) (by grind)
  generalize (a + b)⁻¹ = i at *
  have e : a - b = (a * a - b * b) * i := by grind
  rw [h] at e
  grind

theorem G_scale {h : ℝ} (hh : 0 < h) (ht : 0 < t) : G (h * h * t) = h * G t := by
  have T : 0 < h * h * t := Noise.mul_pos' (Noise.mul_pos' hh hh) ht
  apply eq_of_sq_eq (G_pos T) (Noise.mul_pos' hh (G_pos ht))
  have a := G_sq ht
  rw [G_sq T, show h * G t * (h * G t) = h * h * (G t * G t) by grind, a]
  grind

theorem G_mul {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (h : a * b = c * d) :
    G a * G b = G c * G d := by
  apply eq_of_sq_eq (Noise.mul_pos' (G_pos ha) (G_pos hb)) (Noise.mul_pos' (G_pos hc) (G_pos hd))
  rw [show G a * G b * (G a * G b) = G a * G a * (G b * G b) by grind,
    show G c * G d * (G c * G d) = G c * G c * (G d * G d) by grind, G_sq ha, G_sq hb, G_sq hc, G_sq hd,
    show kappa * a * (kappa * b) = kappa * kappa * (a * b) by grind, h]
  grind

theorem th_zero (ht : 0 < t) : th t 0 = G t * (1 + eps t) := by
  have m := Field.mul_inv_cancel (a := G t) (by have := G_pos ht; grind)
  unfold eps
  rw [Field.div_eq_mul_inv]
  generalize (G t)⁻¹ = i at *
  grind

end Sm
