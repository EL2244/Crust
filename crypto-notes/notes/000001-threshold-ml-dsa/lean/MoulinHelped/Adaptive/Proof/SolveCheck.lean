import MoulinHelped.Adaptive.Proof.SolvePlan
import MoulinHelped.Adaptive.Static.Proof.Check.Change
/-! # The move of the plain values keeps the lists of the check -/
open Moulin MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Patch
open Classical Finset Moulin.Proof MoulinHelped.Adaptive.Chg
open Moulin.Engine (nth)
variable {P : Plan} {y : Course} {u : ℕ → Fp} {U : Dealt}

omit [Bad] in
theorem flatten_at (x : ℕ → Kp) (N i : ℕ) (c : Fin 8) : flatten x (N + 8 * i + c - N) = Check.coords (x i) c := by
  have e1 : (N + 8 * i + c - N) / 8 = i := by omega
  have e2 : Fin.ofNat 8 (N + 8 * i + c - N) = c := Fin.ext (by simp only [Fin.val_ofNat]; omega)
  unfold flatten
  rw [e1, e2]
omit [Bad] in
theorem quad_move (hp : ∀ n < P.signs + P.masks + 8 * P.quads, U false n = plainMove P y u n) {i : ℕ} (hi : i < P.quads) :
    P.quad (read U) (8 * i) = checkMove P y u i := by
  have one (c : Fin 8) : U false (P.signs + P.masks + 8 * i + c) = Check.coords (checkMove P y u i) c := by
    have lt : ¬ P.signs + P.masks + 8 * i + c < P.signs + P.masks := by omega
    exact (hp _ (by omega)).trans ((if_neg lt).trans (flatten_at _ _ i c))
  show ofCoords (fun c => U false _) = _
  simp only [one]
  exact Check.coords.symm_apply_apply _
omit [Bad] in
theorem quad_zero {V : Dealt} (h : V false = 0) (n : ℕ) : P.quad (read V) n = 0 := by
  show ofCoords (fun c => V false _) = 0
  rw [h]
  exact ofCoords.map_zero
omit [Bad] in
theorem spot_cases (P : Plan) (y : Course) : (spot P y = 0 ∧ ∀ p ∈ Icc (P.k2 + 1) (2 * P.k2), y.r₂ ≠ (p : Kp)) ∨
    (P.k2 + 1 ≤ spot P y ∧ spot P y ≤ 2 * P.k2 ∧ y.r₂ = (spot P y : Kp)) := by
  unfold spot
  rcases e : (List.range' (P.k2 + 1) P.k2).find? fun p : ℕ => y.r₂ = (p : Kp) with _ | p
  · refine .inl ⟨rfl, fun p hp => ?_⟩
    have := List.find?_eq_none.1 e p (List.mem_range'_1.2 (by rw [mem_Icc] at hp; omega))
    simpa using this
  · have m := List.mem_range'_1.1 (List.mem_of_find?_eq_some e)
    have := List.find?_some e
    exact .inr ⟨m.1, by show p ≤ _; omega, by simpa using this⟩
omit [Bad] in
theorem spot_ne (hS : P.fourth.Ok) (far : ∀ e ∈ Icc 1 P.k2, y.r₂ ≠ (e : Kp)) :
    weightAt (range (2 * P.k2 + 1)) (Nat.cast : ℕ → Fp) (spot P y) y.r₂ ≠ 0 := by
  have inj : Set.InjOn (Nat.cast : ℕ → Fp) (range (2 * P.k2 + 1) : Finset ℕ) := hS.2.1
  rcases spot_cases P y with ⟨e, h⟩ | ⟨h1, h2, h⟩
  · rw [e]
    refine prod_ne_zero_iff.2 fun b hb => mul_ne_zero (sub_ne_zero.2 ?_) ?_
    · rw [map_natCast]
      simp only [mem_erase, mem_range] at hb
      by_cases c : b ≤ P.k2
      · exact far b (mem_Icc.2 (by omega))
      · exact h b (mem_Icc.2 (by omega))
    · simp only [mem_erase, mem_range] at hb
      exact (map_ne_zero _).2 (inv_ne_zero (sub_ne_zero.2 fun e =>
        hb.1 (inj (mem_coe.2 (mem_range.2 (by omega))) (mem_coe.2 (mem_range.2 hb.2)) e).symm))
  · have := Chk.weight_self (K := Kp) inj (mem_range.2 (show spot P y < 2 * P.k2 + 1 by omega))
    rw [map_natCast, ← h] at this
    rw [this]; exact one_ne_zero
omit [Bad] in
/-- One mask of the last fold moves the claimed product by its weight. -/
theorem last_move (hS : P.fourth.Ok) {c c' : InnerProduct} (hz : c'.z = c.z) {ρ ρ' : ℕ → Kp} {a : Kp}
    (hρ : ∀ m < 2 * P.k2, ρ' m = ρ m + if m = spot P y - 1 then a else 0) (τ : Check.Sums) :
    (P.fourth.folded c' ρ' τ y.r₂).z = (P.fourth.folded c ρ τ y.r₂).z + weightAt (range (2 * P.k2 + 1)) (Nat.cast : ℕ → Fp) (spot P y) y.r₂ * a := by
  have k : 1 < P.k2 + 1 := hS.1
  have s : spot P y = 0 ∨ P.k2 + 1 ≤ spot P y ∧ spot P y ≤ 2 * P.k2 := (spot_cases P y).imp (·.1) fun h => ⟨h.1, h.2.1⟩
  have one (n : ℕ) (hn : n ∈ range (2 * P.k2 + 1)) : P.fourth.opened c' ρ' τ n = P.fourth.opened c ρ τ n + if n = spot P y then a else 0 := by
    have lt := mem_range.1 hn
    have op (c : InnerProduct) (ρ : ℕ → Kp) : P.fourth.opened c ρ τ n = if n < 1 then nth τ n + ρ n else
      if n = 1 then c.z - ∑ m ∈ Ico 1 P.k2, (nth τ m + ρ m) else nth τ (n - 1) + ρ (n - 1) := rfl
    rw [op, op]
    by_cases h0 : n < 1
    · rw [if_pos h0, if_pos h0, hρ n (by omega), add_assoc]
      congr 2
      exact if_congr (by omega) rfl rfl
    rw [if_neg h0, if_neg h0]
    by_cases h1 : n = 1
    · rw [if_pos h1, if_pos h1, if_neg (by omega), add_zero, hz]
      refine congrArg _ (sum_congr rfl fun m hm => ?_)
      rw [mem_Ico] at hm
      rw [hρ m (by omega), if_neg (by omega), add_zero]
    · rw [if_neg h1, if_neg h1, hρ _ (by omega), add_assoc]
      congr 2
      exact if_congr (by omega) rfl rfl
  show ∑ n ∈ range (2 * P.k2 + 1), weightAt (range (2 * P.k2 + 1)) (Nat.cast : ℕ → Fp) n y.r₂ • P.fourth.opened c' ρ' τ n =
    ∑ n ∈ range (2 * P.k2 + 1), weightAt (range (2 * P.k2 + 1)) (Nat.cast : ℕ → Fp) n y.r₂ • P.fourth.opened c ρ τ n + _
  rw [sum_congr rfl fun n hn => by rw [one n hn, smul_add], sum_add_distrib]
  congr 1
  rw [sum_eq_single_of_mem (spot P y) (mem_range.2 (by omega)) fun n _ hn => by rw [if_neg hn, smul_zero], if_pos rfl, smul_eq_mul]

theorem checksKept : ChecksKept := by
  intro P y u U hS far below hk hp
  have k1 : 0 < P.k1 := hS.2.1.1
  have k2 : 1 < P.k2 + 1 := hS.2.2.1.1
  have s : spot P y ≤ 2 * P.k2 := by rcases spot_cases P y with h | h <;> omega
  have q {i : ℕ} (hi : i < 3 + 2 * P.k1 + 2 * P.k2) := quad_move hp (i := i) hi
  let V : Dealt := fun b => if b then u else 0
  have ag : Agrees P.top V U := fun b n lt => by
    cases b
    · have lt' : n < P.signs + P.masks := lt
      rw [hp n (by omega), plainMove, if_pos lt']; rfl
    · exact hk n lt
  have cb : combined (read U) y.r₀.1 y.seen = combined (read V) y.r₀.1 y.seen := ag.weighed below _
  have p3 : P.pairs3 y.seen y.r₀.1 y.r₁ U = P.pairs3 y.seen y.r₀.1 y.r₁ V := by funext a b; rw [Plan.pairs3, cb, Plan.pairs3]
  have hw := w0_ne far hS
  have ex (b : Dealt) : lastThree P y b 0 = w0 P y.r₂ * P.x₀ b + P.fourth.ext (P.pairs3 y.seen y.r₀.1 y.r₁ b 0 0).x y.r₂ 0 :=
    ext_cons (P.claim3 b y.seen y.r₀.1 y.τ₂ y.r₁).x (P.pairs3 y.seen y.r₀.1 y.r₁ b 0 0).x (fun _ => rfl) rfl y.r₂
  have ey (b : Dealt) : lastThree P y b 1 = w0 P y.r₂ * P.y₀ b + P.fourth.ext (P.pairs3 y.seen y.r₀.1 y.r₁ b 0 0).y y.r₂ 0 :=
    ext_cons (P.claim3 b y.seen y.r₀.1 y.τ₂ y.r₁).y (P.pairs3 y.seen y.r₀.1 y.r₁ b 0 0).y (fun _ => rfl) rfl y.r₂
  have x0 : P.x₀ U = -(lastThree P y V 0 - lastThree P y 0 0) / w0 P y.r₂ := by
    have e := q (i := 2 * P.k1 + 1) (by omega)
    rw [show 8 * (2 * P.k1 + 1) = 16 * P.k1 + 8 by ring, checkMove, if_pos rfl] at e
    exact e
  have y0 : P.y₀ U = -(lastThree P y V 1 - lastThree P y 0 1) / w0 P y.r₂ := by
    have e := q (i := 2 * P.k1 + 2) (by omega)
    rw [show 8 * (2 * P.k1 + 2) = 16 * P.k1 + 16 by ring, checkMove, if_neg (by omega), if_pos rfl] at e
    exact e
  have m2 (m : ℕ) (hm : m < 2 * P.second.len - 2) : P.mask2 U m = P.mask2 V m := by
    have hm' : m < 2 * P.k1 - 2 := hm
    have e := q (i := m + 3) (by omega)
    rw [show 8 * (m + 3) = 24 + 8 * m by ring, checkMove, if_neg (by omega), if_neg (by omega), if_neg (by omega)] at e
    exact e.trans (quad_zero rfl _).symm
  have m4 (m : ℕ) (hm : m < 2 * P.k2) : P.mask4 U m = P.mask4 V m + if m = spot P y - 1 then
      -(lastThree P y V 2 - lastThree P y 0 2) / weightAt (range (2 * P.k2 + 1)) (Nat.cast : ℕ → Fp) (spot P y) y.r₂ else 0 := by
    have e := q (i := 2 * P.k1 + 3 + m) (by omega)
    rw [show 8 * (2 * P.k1 + 3 + m) = 16 * P.k1 + 24 + 8 * m by ring, checkMove, if_neg (by omega), if_neg (by omega)] at e
    rw [show P.mask4 V m = 0 from quad_zero rfl _, zero_add]
    exact e.trans (if_congr (by omega) rfl rfl)
  have z3 : (P.claim3 U y.seen y.r₀.1 y.τ₂ y.r₁).z = (P.claim3 V y.seen y.r₀.1 y.τ₂ y.r₁).z := by
    show (P.second.folded (claim1 U y.seen y.r₀.1) (P.mask2 U) y.τ₂ y.r₁).z = (P.second.folded (claim1 V y.seen y.r₀.1) (P.mask2 V) y.τ₂ y.r₁).z
    rw [claim1, cb, Aff.folded_masks P.second hS.2.1.1 _ m2]; rfl
  refine ⟨fun n hn => ?_, funext fun i => ?_⟩
  · have e := q (i := n) (by omega)
    rw [checkMove, if_neg (by omega), if_neg (by omega), if_neg (by omega)] at e
    exact e.trans (quad_zero rfl _).symm
  have h0 : lastThree P y U 0 = lastThree P y 0 0 := by
    have e := ex V
    rw [show P.x₀ V = 0 from quad_zero rfl _, mul_zero, zero_add] at e
    rw [ex U, x0, p3, ← e, mul_div_cancel₀ _ hw]; ring
  have h1 : lastThree P y U 1 = lastThree P y 0 1 := by
    have e := ey V
    rw [show P.y₀ V = 0 from quad_zero rfl _, mul_zero, zero_add] at e
    rw [ey U, y0, p3, ← e, mul_div_cancel₀ _ hw]; ring
  have h2 : lastThree P y U 2 = lastThree P y 0 2 := by
    have e := last_move hS.2.2.1 z3 m4 y.τ₄
    rw [mul_div_cancel₀ _ (spot_ne hS.2.2.1 far)] at e
    exact (show lastThree P y U 2 = lastThree P y V 2 + -(lastThree P y V 2 - lastThree P y 0 2) from e).trans (by ring)
  fin_cases i
  exacts [h0, h1, h2]
end MoulinHelped.Adaptive.Patch
