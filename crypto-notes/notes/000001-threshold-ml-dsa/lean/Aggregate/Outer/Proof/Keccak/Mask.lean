import Aggregate.Outer.Proof.Keccak.Rows

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Keccak

variable {E : Type} [Field E] [Fintype E] [CharP E 2] {ly : Layout}

def Btop (w : ℕ → ℕ → Fin 64 → E) (k n : ℕ) (x : Fin 5) (y : ℕ) (z : Fin 64) : E :=
  Bi w k n 5 x y z +
    if k = 2 then (if x = 1 then w n y z else if x = 2 then w n (8 + y) z else 0) else 0

def Otop (w : ℕ → ℕ → Fin 64 → E) (k n : ℕ) (x : Fin 5) (y : ℕ) (z : Fin 64) : E :=
  (if y < 5 then
    (if k = 0 ∨ k = 1 then w n (24 + (x + 5 * y)) z else 0) +
    (if (k = 4 ∨ k = 5) ∧ x + 5 * y < 7 then w n (49 + (x + 5 * y)) z else 0) +
    (if k = 5 ∧ 17 ≤ x + 5 * y then w n (39 + (x + 5 * y)) z else 0) else 0) +
  (if k = 2 then
    ![w n (8 + y) z + w n (16 + y) z, w n y z, w n (8 + y) z, 0, w n y z] x else 0) +
  if k % 4 < 2 ∧ x = 0 ∧ y = 0 then bitOf (rc (k / 4) 5) z else 0

def mask (k : ℕ) (x : Fin 5) (y : ℕ) : Prop :=
  k / 4 = 0 ∨ 5 ≤ y ∨ x + 5 * y < 7 ∨ (17 ≤ x + 5 * y ∧ k % 4 = 1)

noncomputable def err (ly : Layout) (w : ℕ → ℕ → Fin 64 → E) (x : Fin 5) (t y : ℕ) (z : Fin 64) : E :=
  if mask (kindOf ly t) x y then
    chi5 (fun x' => Btop w (kindOf ly t) (instOf ly t) x' y z) x +
      Otop w (kindOf ly t) (instOf ly t) x y z else 0

def RowOk (w : ℕ → ℕ → Fin 64 → E) (k n : ℕ) : Prop :=
  ∀ y < 8, ∀ z x, (if mask k x y then chi5 (fun x' => Btop w k n x' y z) x + Otop w k n x y z
    else 0) = 0

section Rows
omit [Fintype E]
variable (w : ℕ → ℕ → Fin 64 → E) (n : ℕ)

theorem add_eq_zero_two {a b : E} : a + b = 0 ↔ a = b := by
  rw [← CharTwo.sub_eq_add, sub_eq_zero]

omit [CharP E 2] in
theorem err_unit {k : ℕ} (hk : k % 4 < 2) (x y : Fin 5) (z : Fin 64) :
    chi5 (fun x' => Btop w k n x' y z) x + Otop w k n x y z =
      run (k / 4) (S0 w k n) 6 x y z +
        ((if k = 0 ∨ k = 1 then w n (24 + lane x y) z else 0) +
        (if (k = 4 ∨ k = 5) ∧ lane x y < 7 then w n (49 + lane x y) z else 0) +
        (if k = 5 ∧ 17 ≤ lane x y then w n (39 + lane x y) z else 0)) := by
  have h2 : k ≠ 2 := by omega
  have e : run (k / 4) (S0 w k n) 6 =
      iota (rc (k / 4) 5) (chi (lin3 (run (k / 4) (S0 w k n) 5))) := rfl
  rw [e]
  simp only [chi5, Btop, Bi, Otop, Si, h2, hk, y.2, if_true, if_false, dif_pos, add_zero, Fin.eta,
    iota, chi, lane, true_and, Fin.val_eq_zero_iff]
  ring_nf

omit [CharP E 2] in
theorem err_high {k y : ℕ} (hk : k ≠ 2) (hy : 5 ≤ y) (x : Fin 5) (z : Fin 64) :
    chi5 (fun x' => Btop w k n x' y z) x + Otop w k n x y z = 0 := by
  have h5 : ¬ y < 5 := by omega
  have h0 : y ≠ 0 := by omega
  simp [chi5, Btop, Bi, Otop, hk, h5, h0]

omit [CharP E 2] in
theorem lin3_zero (x y : Fin 5) (z : Fin 64) : lin3 (0 : State E) x y z = 0 := by
  simp [lin3, piStep, rhoStep, theta]

omit [CharP E 2] in
theorem Bi_other {k : ℕ} (hk : ¬ k % 4 < 2) (i : ℕ) (x : Fin 5) (y : ℕ) (z : Fin 64) :
    Bi w k n i x y z = 0 := by
  simp [Bi, Si, hk, lin3_zero]

theorem rowOk_unit {k : ℕ} (hk : k % 4 < 2) :
    RowOk w k n ↔ ∀ (x y : Fin 5) (z : Fin 64), mask k x y → run (k / 4) (S0 w k n) 6 x y z =
      (if k = 0 ∨ k = 1 then w n (24 + lane x y) z else 0) +
        (if (k = 4 ∨ k = 5) ∧ lane x y < 7 then w n (49 + lane x y) z else 0) +
        (if k = 5 ∧ 17 ≤ lane x y then w n (39 + lane x y) z else 0) := by
  constructor
  · intro h x y z hm
    have := h y (by omega) z x
    rwa [if_pos hm, err_unit w n hk, add_eq_zero_two] at this
  · intro h y _ z x
    split_ifs with hm
    · by_cases hy : y < 5
      · exact (err_unit w n hk x ⟨y, hy⟩ z).trans (add_eq_zero_two.2 (h x ⟨y, hy⟩ z hm))
      · exact err_high w n (by omega) (by omega) x z
    · rfl

theorem rowOk_first {k : ℕ} (hk : k = 0 ∨ k = 1) :
    RowOk w k n ↔ run 0 (S0 w k n) 6 = fun x y z => w n (24 + lane x y) z := by
  rw [rowOk_unit w n (by omega)]
  have h4 : k / 4 = 0 := by omega
  have ha : k ≠ 4 := by omega
  have hb : k ≠ 5 := by omega
  simp only [mask, h4, hk, ha, hb, or_self, true_or, if_true, false_and, if_false, add_zero, forall_const]
  simp only [funext_iff]

theorem rowOk_second {k : ℕ} (hk : k = 4 ∨ k = 5) :
    RowOk w k n ↔ ∀ x y : Fin 5,
      (lane x y < 7 → run 1 (S0 w k n) 6 x y = w n (49 + lane x y)) ∧
      (k = 5 → 17 ≤ lane x y → run 1 (S0 w k n) 6 x y = w n (39 + lane x y)) := by
  rw [rowOk_unit w n (by omega)]
  have h4 : k / 4 = 1 := by omega
  have ha : ¬ (k = 0 ∨ k = 1) := by omega
  have hm : ∀ x y : Fin 5, mask k x y ↔ lane x y < 7 ∨ (k = 5 ∧ 17 ≤ lane x y) := fun x y => by
    have := y.2
    unfold mask lane
    omega
  simp only [h4, ha, hk, hm, if_false, true_and, zero_add]
  constructor
  · intro h x y
    refine ⟨fun hl => funext fun z => ?_, fun h5 hl => funext fun z => ?_⟩
    · rw [h x y z (Or.inl hl), if_pos hl, if_neg (by omega), add_zero]
    · rw [h x y z (Or.inr ⟨h5, hl⟩), if_neg (by omega), if_pos ⟨h5, hl⟩, zero_add]
  · rintro h x y z (hl | ⟨h5, hl⟩)
    · rw [(h x y).1 hl, if_pos hl, if_neg (by omega), add_zero]
    · rw [(h x y).2 h5 hl, if_neg (by omega), if_pos ⟨h5, hl⟩, zero_add]

theorem rowOk_and : RowOk w 2 n ↔ ∀ y < 8, ∀ z, w n (16 + y) z = w n y z * w n (8 + y) z := by
  have hB : ∀ x y z, Bi w 2 n 5 x y z = 0 := fun x y z => Bi_other w n (by norm_num) 5 x y z
  have h2 : ∀ a : E, a + a = 0 := CharTwo.add_self_eq_zero
  have key : ∀ y z (x : Fin 5), chi5 (fun x' => Btop w 2 n x' y z) x + Otop w 2 n x y z =
      if x = 0 then w n y z * w n (8 + y) z + w n (16 + y) z else 0 := by
    intro y z x
    fin_cases x <;> simp [chi5, Btop, Otop, hB, h2]
    linear_combination h2 (w n (8 + y) z)
  unfold RowOk
  simp only [mask, key, true_or, if_true, Nat.reduceDiv]
  refine forall₂_congr fun y _ => forall_congr' fun z => ⟨fun h => ?_, fun h x => ?_⟩
  · exact (add_eq_zero_two.1 (by simpa using h 0)).symm
  · split_ifs
    · exact add_eq_zero_two.2 h.symm
    · rfl

theorem rowOk_other {k : ℕ} (hk : k = 3 ∨ k = 6 ∨ k = 7) : RowOk w k n := by
  intro y _ z x
  have hB : ∀ x y z, Bi w k n 5 x y z = 0 := fun x y z => Bi_other w n (by omega) 5 x y z
  rcases hk with rfl | rfl | rfl <;> simp [chi5, Btop, Otop, hB]

end Rows

section Cast
omit [Fintype E]

theorem run_map {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') (j : ℕ) (A : State R)
    (i : ℕ) : run j (fun x y z => φ (A x y z)) i = fun x y z => φ (run j A i x y z) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    funext x y z
    simp only [run, ih, iota, chi, piStep, rhoStep, theta, bitOf, map_add, map_mul, map_sum, map_one,
      apply_ite φ, map_zero]

def bitHom (E : Type) [Field E] [CharP E 2] : ZMod 2 →+* E := ZMod.castHom (dvd_refl 2) E

theorem ite_eq_bitHom (a : ZMod 2) : (if a = 1 then 1 else 0 : E) = bitHom E a := by
  have : a = 0 ∨ a = 1 := by revert a; decide
  rcases this with rfl | rfl <;> simp

variable {K : Type} [Field K] [Algebra (ZMod 2) K] (β : Module.Basis (Fin 64) (ZMod 2) K)
  (W : ℕ → K)

theorem wordsIn_eq (n c : ℕ) (z : Fin 64) :
    wordsIn (E := E) ly β W n c z = bitHom E (word β ly W n c z) := ite_eq_bitHom _

theorem S0_first {b : ℕ} (hb : b < ly.nb) (n : ℕ) :
    S0 (wordsIn (E := E) ly β W) (cls ly b) n = fun x y z => bitHom E (sIn β ly W b n x y z) := by
  funext x y z
  unfold S0 sIn laneColumn cls
  by_cases h : b < ly.nn
  · have h' : ¬ ly.nn ≤ b := by omega
    simp only [h, h', if_true, false_and, if_false]
    split_ifs <;> simp [wordsIn_eq]
  · have h' : ly.nn ≤ b := by omega
    simp only [h, h', hb, if_true, if_false, true_and, one_ne_zero]
    split_ifs <;> first | omega | simp [wordsIn_eq]

theorem S0_second {k : ℕ} (hk : k = 4 ∨ k = 5) (n : ℕ) :
    S0 (wordsIn (E := E) ly β W) k n = fun x y z => bitHom E (middle β ly W n x y z) := by
  funext x y z
  rcases hk with rfl | rfl <;> simp [S0, laneColumn, middle, wordsIn_eq]

theorem unitOk_iff {b : ℕ} (hb : b < ly.nb) (n : ℕ) :
    UnitOk β ly W b n ↔ RowOk (wordsIn (E := E) ly β W) (cls ly b) n ∧
      RowOk (wordsIn (E := E) ly β W) (4 + cls ly b) n := by
  have hc : cls ly b = 0 ∧ b < ly.nn ∨ cls ly b = 1 ∧ ly.nn ≤ b := by
    unfold cls; split_ifs <;> omega
  have inj := (bitHom E).injective
  rw [rowOk_first _ _ (by omega), rowOk_second _ _ (by omega), S0_first β W hb,
    S0_second β W (by omega), run_map, run_map]
  unfold UnitOk
  simp only [half_zero, half_one]
  refine and_congr ?_ (forall₂_congr fun x y => and_congr ?_ ?_)
  · simp only [funext_iff, wordsIn_eq, inj.eq_iff, middle]
  · simp only [funext_iff, wordsIn_eq, inj.eq_iff]
  · simp only [funext_iff, wordsIn_eq, inj.eq_iff]
    exact imp_congr_left (by omega)

theorem andOk_iff (n : ℕ) : AndOk β ly W n ↔ RowOk (wordsIn (E := E) ly β W) 2 n := by
  rw [rowOk_and]
  simp only [AndOk, wordsIn_eq, ← map_mul, (bitHom E).injective.eq_iff]

end Cast

theorem item5_iff (h : Fits ly) {K : Type} [Field K] [Algebra (ZMod 2) K]
    (β : Module.Basis (Fin 64) (ZMod 2) K) (W : ℕ → K) :
    Item5 β ly W ↔ ∀ t < 2 ^ ly.fv, ∀ y < 8, ∀ z x, err ly (wordsIn (E := E) ly β W) x t y z = 0 := by
  change _ ↔ ∀ t < 2 ^ ly.fv, RowOk (wordsIn (E := E) ly β W) (kindOf ly t) (instOf ly t)
  have hlf : ly.nb + ly.na ≤ 2 ^ ly.lf := Nat.le_pow_clog (by norm_num) _
  constructor
  · intro hI t ht
    obtain ⟨hU, hA⟩ := hI (uOf ly t) (uOf_lt h ht)
    have hj : jOf ly t = 0 ∨ jOf ly t = 1 := by unfold jOf; omega
    unfold kindOf instOf
    by_cases hb : bOf ly t < ly.nb
    · have := (unitOk_iff (E := E) β W hb _).1 (hU _ hb)
      rcases hj with hj | hj <;> rw [hj]
      · simpa using this.1
      · simpa using this.2
    · by_cases hb' : bOf ly t < ly.nb + ly.na
      · have hc : cls ly (bOf ly t) = 2 := by
          have := h.2.2.2.2.1
          unfold cls; split_ifs <;> omega
        rw [hc]
        rcases hj with hj | hj <;> rw [hj]
        · exact (andOk_iff β W _).1 (hA _ (by omega) hb')
        · exact rowOk_other _ _ (by norm_num)
      · have hc : cls ly (bOf ly t) = 3 := by
          have := h.2.2.2.2.1
          unfold cls; split_ifs <;> omega
        exact rowOk_other _ _ (by omega)
  · intro hR u hu
    have row : ∀ j < 2, ∀ b < 2 ^ ly.lf,
        RowOk (wordsIn (E := E) ly β W) (4 * j + cls ly b) (u + 2 ^ ly.lu * b) := by
      intro j hj b hb
      obtain ⟨t, ht, e1, e2, e3⟩ := exists_row h hu hj hb
      have := hR t ht
      rwa [kindOf, instOf, e1, e2, e3] at this
    refine ⟨fun b hb => (unitOk_iff (E := E) β W hb _).2 ⟨?_, ?_⟩, fun b hb hb' => ?_⟩
    · simpa using row 0 (by norm_num) b (by omega)
    · simpa using row 1 (by norm_num) b (by omega)
    · have hc : cls ly b = 2 := by
        have := h.2.2.2.2.1
        unfold cls; split_ifs <;> omega
      have := row 0 (by norm_num) b (by omega)
      rw [hc] at this
      exact (andOk_iff (E := E) β W _).2 this

end Aggregate.Iop.Keccak
