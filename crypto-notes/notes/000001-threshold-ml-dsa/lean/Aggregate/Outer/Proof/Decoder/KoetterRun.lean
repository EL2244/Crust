import Aggregate.Outer.Proof.Decoder.KoetterInv

open Polynomial Finset
open scoped Classical

namespace Aggregate.Iop.Koetter

open Aggregate.Iop.Decoder

variable {K : Type} [Field K] {N D B M m : ℕ}

theorem shiftAt_add (x y : K) (P Q : K[X][X]) : shiftAt x y (P + Q) = shiftAt x y P + shiftAt x y Q := by
  simp [shiftAt, Polynomial.map_add]

theorem shiftAt_C_mul (x y : K) (p : K[X]) (Q : K[X][X]) :
    shiftAt x y (C p * Q) = C (p.comp (X + C x)) * shiftAt x y Q := by
  simp [shiftAt, Polynomial.map_mul]

theorem lin_hasse (x y : K) (a b : ℕ) : Lin (hasse x y a b) where
  add P Q := by simp [hasse, shiftAt_add]
  smul c Q := by simp [hasse, shiftAt_C_mul]

theorem hasse_shift_zero (x y : K) (b : ℕ) (Q : K[X][X]) : hasse x y 0 b (C (X - C x) * Q) = 0 := by
  rw [hasse, shiftAt_C_mul, coeff_C_mul]
  simp

theorem hasse_shift_succ (x y : K) (a b : ℕ) (Q : K[X][X]) :
    hasse x y (a + 1) b (C (X - C x) * Q) = hasse x y a b Q := by
  rw [hasse, shiftAt_C_mul, coeff_C_mul]
  simp [hasse, coeff_X_mul]

theorem chain_block (x y : K) (b : ℕ) : ∀ n : ℕ,
    Chain (fun _ => True) ((List.range n).map fun a => (x, hasse x y a b))
  | 0 => trivial
  | n + 1 => by
    rw [List.range_succ, List.map_append]
    refine Chain.append (chain_block x y b n) ⟨lin_hasse x y n b, fun Q hQ => ?_, trivial⟩
    cases n with
    | zero => exact hasse_shift_zero x y b Q
    | succ n =>
      exact (hasse_shift_succ x y n b Q).trans
        (hQ.2 (x, hasse x y n b) (List.mem_map.2 ⟨n, by simp, rfl⟩))

theorem chain_conds (xs y : Fin N → K) : Chain (fun _ => True) (conds xs y m) :=
  Chain.flatMap _ (fun x => Chain.flatMap _ (fun b => chain_block (xs x) (y x) b (m - b)) _) _

theorem Chain.take : ∀ {cs : List (K × (K[X][X] → K))} {S : K[X][X] → Prop} (n : ℕ),
    Chain S cs → Chain S (cs.take n)
  | [], _, _, _ => by simp [Chain]
  | _ :: _, _, 0, _ => by simp [Chain]
  | _ :: _, _, n + 1, h => ⟨h.1, h.2.1, Chain.take n h.2.2⟩

theorem inv_after (xs y : Fin N → K) (n : ℕ) : Inv D B M
    (fun Q => True ∧ ∀ c ∈ (conds xs y m).take n, c.2 Q = 0) (after xs y D m B M n) :=
  Inv.foldl _ ⟨fun _ _ _ _ => trivial, fun _ _ _ => trivial⟩ ((chain_conds xs y).take n) Inv.start

theorem sum_range_sub (m : ℕ) : ((List.range m).map fun b => m - b).sum = m * (m + 1) / 2 := by
  have h : ∑ b ∈ range m, (m - b) = ∑ b ∈ range (m + 1), b := by
    rw [← Finset.sum_range_reflect, Finset.sum_range_succ', add_zero]
    refine Finset.sum_congr rfl fun b hb => ?_
    have := Finset.mem_range.1 hb
    omega
  rw [show ((List.range m).map fun b => m - b).sum = ∑ b ∈ range m, (m - b) from rfl, h, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]

theorem length_conds (xs y : Fin N → K) : (conds xs y m).length = conditions N m := by
  simp [conds, conditions, List.length_flatMap, sum_range_sub]

theorem meets_iff (xs y : Fin N → K) (Q : K[X][X]) : (∀ c ∈ conds xs y m, c.2 Q = 0) ↔
    ∀ x a b, a + b < m → ((shiftAt (xs x) (y x) Q).coeff b).coeff a = 0 := by
  simp only [conds, List.mem_flatMap, List.mem_map, List.mem_range, List.mem_finRange, true_and]
  constructor
  · intro h x a b hab
    exact h _ ⟨x, b, by omega, a, by omega, rfl⟩
  · rintro h _ ⟨x, b, hb, a, ha, rfl⟩
    exact h x a b (by omega)

theorem live_iff {Q : K[X][X]} (h0 : Q ≠ 0) (hd : Q.natDegree ≤ B) :
    Live D B M Q ↔ ∀ j i, (Q.coeff j).coeff i ≠ 0 → j ≤ B ∧ i + D * j < M := by
  constructor
  · intro hl j i hji
    have hj : Q.coeff j ≠ 0 := by rintro e; simp [e] at hji
    refine ⟨(le_natDegree_of_ne_zero hj).trans hd, ?_⟩
    have h1 := lt_of_le_of_lt (term_le (D := D) (B := B) hj) hl
    have h2 := le_natDegree_of_ne_zero hji
    unfold term at h1
    have h3 := Nat.lt_of_mul_lt_mul_right (lt_of_le_of_lt (Nat.le_add_right _ _) h1)
    omega
  · intro h
    obtain ⟨j, hj, e⟩ := exists_lead (D := D) (B := B) h0
    obtain ⟨h1, h2⟩ := h j _ (leadingCoeff_ne_zero.2 hj)
    unfold Live
    rw [e]
    unfold term
    have := Nat.mul_le_mul_right (B + 1) (Nat.succ_le_of_lt h2)
    rw [Nat.succ_mul] at this
    omega

theorem koetter_of (hI : InterpStmt) : KoetterStmt := by
  intro K _ N D m B M xs hc y
  obtain ⟨Q, h0, hQ⟩ := hI K N D m B M xs y hc
  have hinv := inv_after (D := D) (B := B) (M := M) (m := m) xs y (conditions N m)
  rw [List.take_of_length_le (length_conds xs y).le] at hinv
  have hd : Q.natDegree ≤ B := by
    have hl : Q.coeff Q.natDegree ≠ 0 := leadingCoeff_ne_zero.2 h0
    exact (hQ.1 _ _ (leadingCoeff_ne_zero.2 hl)).1
  have hl : Live D B M Q := (live_iff h0 hd).2 hQ.1
  have hex : ∃ j, Live D B M (after xs y D m B M (conditions N m) j) :=
    ⟨⟨rank D B Q % (B + 1), Nat.mod_lt _ (Nat.succ_pos B)⟩, lt_of_le_of_lt
      ((hinv _).2.2.2.2 Q ⟨trivial, (meets_iff xs y Q).2 hQ.2⟩ h0 hd rfl hl) hl⟩
  obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (xs := List.finRange (B + 1))
    (p := fun j => decide (Live D B M (after xs y D m B M (conditions N m) j)))).2
    (hex.imp fun j hj => ⟨List.mem_finRange j, decide_eq_true hj⟩))
  have hl : Live D B M (after xs y D m B M (conditions N m) j) := by simpa using List.find?_some hj
  unfold koetter
  rw [hj, Option.elim_some]
  obtain ⟨g0, gd, -, gs, -⟩ := hinv j
  exact ⟨g0, (live_iff g0 gd).1 hl, (meets_iff xs y _).1 (gs hl).2⟩

theorem coeff_comp_add (u : K) (a : ℕ) (p : K[X]) :
    (p.comp (X + C u)).coeff a = p.sum fun i c => i.choose a * u ^ (i - a) * c := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, hp, hq, sum_add_index] <;> simp [mul_add]
  | monomial i c =>
    rw [sum_monomial_index _ _ (by simp), monomial_comp, coeff_C_mul, coeff_X_add_C_pow]
    ring

theorem hasse_sum (u v : K) (a b : ℕ) (Q : K[X][X]) : hasse u v a b Q =
    Q.sum fun j p => j.choose b * v ^ (j - b) * p.sum fun i c => i.choose a * u ^ (i - a) * c := by
  simp only [← coeff_comp_add]
  induction Q using Polynomial.induction_on' with
  | add P Q hP hQ => rw [(lin_hasse u v a b).add, hP, hQ, sum_add_index] <;> simp [mul_add]
  | monomial j p =>
    rw [sum_monomial_index _ _ (by simp), hasse, shiftAt, map_monomial, monomial_comp, coeff_C_mul,
      coeff_X_add_C_pow, ← C_pow, ← C_eq_natCast, ← C_mul, coeff_mul_C, coe_compRingHom_apply]
    ring

end Aggregate.Iop.Koetter
