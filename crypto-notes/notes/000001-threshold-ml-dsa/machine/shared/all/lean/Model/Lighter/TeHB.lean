import Model.Lighter.TeHA
/-! The loops of the checker. -/
namespace Lighter.TeH
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej Rej.Num
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos' avg avgVec avg_eq avg_congr avg_le avg_add avg_mul_left avg_mul_right avg_const avg_comm)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

theorem withL_eq (l : List Nat) : ∀ k, withL l k = k l := by
  induction l with
  | nil => intro k; rfl
  | cons x l ih => intro k; show force x (fun x' => withL l fun t => k (x' :: t)) = _; rw [force_eq]; exact ih _
theorem tabN_getD (f : Nat → Nat) (n : Nat) : ∀ j m, m < n → (tabN f n j).getD m 0 = f (j + m) := by
  induction n with
  | zero => intro _ _ h; omega
  | succ n ih =>
    intro j m hm
    show (force (Nat.succ j) fun j' => f j :: tabN f n j').getD m 0 = _
    rw [force_eq]
    cases m with
    | zero => rfl
    | succ m => rw [List.getD_cons_succ, ih _ m (by omega)]; congr 1; omega
theorem axp_getD (x : Nat) (b : List Nat) : ∀ (acc : List Nat) (m : Nat), (axp x b acc).getD m 0 = x * b.getD m 0 + acc.getD m 0 := by
  induction b with
  | nil => intro acc m; show acc.getD m 0 = _; simp
  | cons y b ih =>
    intro acc m
    cases acc with
    | nil =>
      show (force (x * y) fun s => s :: axp x b []).getD m 0 = _
      rw [force_eq]
      cases m with
      | zero => simp
      | succ m => rw [List.getD_cons_succ, ih]; simp
    | cons a t =>
      show (force (x * y + a) fun s => s :: axp x b t).getD m 0 = _
      rw [force_eq]
      cases m with
      | zero => simp
      | succ m => rw [List.getD_cons_succ, ih]; simp
theorem drop_getD (l : List Nat) (a m : Nat) : (l.drop a).getD m 0 = l.getD (a + m) 0 := by
  simp [List.getD_eq_getElem?_getD]
theorem take_getD (l : List Nat) {a m : Nat} (h : m < a) : (l.take a).getD m 0 = l.getD m 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt h]
theorem mixL_ge (N j : Nat) (Q : List Nat) (F : Nat → ℝ) : ∀ (l : List Nat) (p : Nat),
    (∀ a, a ≤ l.length → F a ≤ ((Q.getD (N * a + j) 0 : Nat) : ℝ)) → mixR F l p ≤ (((mixL N Q l p).getD j 0 : Nat) : ℝ)
  | [], p, h => by
    show _ ≤ (((normL (axp (𝐔 - p) Q [])).getD j 0 : Nat) : ℝ)
    have := h 0 (Nat.le_refl _)
    rw [Nat.mul_zero, Nat.zero_add] at this
    rw [normL_eq, axp_getD, mixR, Noise.cast_add, Noise.cast_mul]
    have a := mul_le_left (Noise.cast_nonneg (K := ℝ) (𝐔 - p)) this
    have b := Noise.cast_nonneg (K := ℝ) (([] : List Nat).getD j 0)
    grind
  | c :: l, p, h => by
    show _ ≤ (((normL (axp (c - p) (Q.drop (N * (l.length + 1))) (mixL N Q l c))).getD j 0 : Nat) : ℝ)
    have ih := mixL_ge N j Q F l c fun a ha => h a (by rw [List.length_cons]; omega)
    have a := mul_le_left (Noise.cast_nonneg (K := ℝ) (c - p)) (h (l.length + 1) (Nat.le_refl _))
    rw [normL_eq, axp_getD, drop_getD, mixR, Noise.cast_add, Noise.cast_mul]
    grind

def Cell (c b a : List Nat) (q : List Quad) : Prop := ∀ k, k < q.length → q.getD k (0, 0, 0, 0) =
  (a.getD k 0, (b.getD k 0 - a.getD k 0) * 2 ^ 64, c.getD k 0 - b.getD k 0, 2 ^ 64 - c.getD k 0)
theorem withQ_spec (c : List Nat) : ∀ (b a : List Nat) (k : List Quad → Bool), withQ c b a k = true → ∃ q, Cell c b a q ∧ k q = true ∧
    q.length ≤ c.length ∧ q.length ≤ b.length ∧ q.length ≤ a.length := by
  induction c with
  | nil => intro b a k h; exact ⟨[], fun _ h => absurd h (Nat.not_lt_zero _), h, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  | cons x c ih =>
    intro b a k h
    cases b with
    | nil => exact absurd h (by show ¬ (false = true); simp)
    | cons y b =>
      cases a with
      | nil => exact absurd h (by show ¬ (false = true); simp)
      | cons z a =>
        have h' : (force ((y - z) * 2 ^ 64) fun u => force (x - y) fun v => force (2 ^ 64 - x) fun w =>
          withQ c b a fun t => k ((z, u, v, w) :: t)) = true := h
        rw [force_eq, force_eq, force_eq] at h'
        obtain ⟨q, h1, h2, h3⟩ := ih b a _ h'
        refine ⟨_, fun i hi => ?_, h2, by simp only [List.length_cons]; omega⟩
        cases i with
        | zero => rfl
        | succ i => simp only [List.getD_cons_succ]; exact h1 i (by simp only [List.length_cons] at hi; omega)

noncomputable def SS : ℝ := ((2 ^ 64 : Nat) : ℝ)
theorem SS_pos : 0 < SS := Noise.cast_pos (Nat.two_pow_pos 64)
theorem mul_up {x y : ℝ} {a b : Nat} (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : x * SS ≤ (a : ℝ)) (hb : y * SS ≤ (b : ℝ)) :
    x * y * SS ≤ ((a * b / 2 ^ 64 + 1 : Nat) : ℝ) := by
  have e := Noise.le_div_succ_mul_cast (K := ℝ) (a * b) (Nat.two_pow_pos 64)
  rw [Noise.cast_mul] at e
  have p := SS_pos
  have m := Noise.mul_le_mul4 (mul_nonneg' hx (Std.le_of_lt p)) ha (mul_nonneg' hy (Std.le_of_lt p)) hb
  unfold SS at *
  generalize ((2 ^ 64 : Nat) : ℝ) = S at *
  apply Noise.le_of_mul_le p
  grind
theorem upow_ge {x : ℝ} {b : Nat} (hx : 0 ≤ x) (hb : x * SS ≤ (b : ℝ)) (i : Nat) : ∀ (z : Nat) (ζ : ℝ), 0 ≤ ζ → ζ * SS ≤ (z : ℝ) →
    ζ * x ^ i * SS ≤ ((upow b i z : Nat) : ℝ) := by
  induction i with
  | zero => intro z ζ _ h; show ζ * x ^ 0 * SS ≤ (z : ℝ); grind
  | succ i ih =>
    intro z ζ h0 h
    show _ ≤ ((force (z * b / 2 ^ 64 + 1) (upow b i) : Nat) : ℝ)
    have := ih _ (ζ * x) (mul_nonneg' h0 hx) (mul_up h0 hx h hb)
    rw [force_eq, Semiring.pow_succ]; grind
def val (E e e2 : Nat) (q : Quad) : Nat := q.1 * E + q.2.1 + q.2.2.1 * e + q.2.2.2 * e2
theorem loopK_spec {x : ℝ} {mu E e e2 bd : Nat} (hx : 0 ≤ x) (hm : x * SS ≤ (mu : ℝ)) (l : List Quad) : ∀ (z : Nat) (ζ : ℝ), 0 ≤ ζ →
    ζ * SS ≤ (z : ℝ) → loopK mu E e e2 bd l z = true → ∀ k, k < l.length →
      ζ * x ^ (k + 1) * SS * ((val E e e2 (l.getD k (0, 0, 0, 0)) : Nat) : ℝ) ≤ (bd : ℝ) := by
  induction l with
  | nil => intro _ _ _ _ _ k hk; exact absurd hk (Nat.not_lt_zero _)
  | cons q l ih =>
    intro z ζ h0 h hl k hk
    have hl' : (force (z * mu / 2 ^ 64 + 1) fun z' => cond (Nat.ble (z' * val E e e2 q) bd) (loopK mu E e e2 bd l z') false) = true := hl
    rw [force_eq] at hl'
    have u := mul_up h0 hx h hm
    generalize z * mu / 2 ^ 64 + 1 = z' at hl' u
    cases hb : Nat.ble (z' * val E e e2 q) bd with
    | false => rw [hb] at hl'; exact absurd hl' (by simp)
    | true =>
      rw [hb, cond_true] at hl'
      cases k with
      | zero =>
        have c := of_ble hb
        rw [Noise.cast_mul] at c
        have d := mul_le_right (Noise.cast_nonneg (K := ℝ) (val E e e2 q)) u
        rw [List.getD_cons_zero, Semiring.pow_succ, Semiring.pow_zero]; grind
      | succ k =>
        have := ih z' (ζ * x) (mul_nonneg' h0 hx) u hl' k (by simp only [List.length_cons] at hk; omega)
        rw [List.getD_cons_succ, Semiring.pow_succ x (k + 1)]; grind
theorem allN_spec (f : Nat → Bool) (n : Nat) : ∀ i0, allN f n i0 = true → ∀ i, i0 ≤ i → i < i0 + n → f i = true := by
  induction n with
  | zero => intro _ _ i h1 h2; omega
  | succ n ih =>
    intro i0 h i h1 h2
    have h' : cond (f i0) (force (Nat.succ i0) (allN f n)) false = true := h
    rw [force_eq] at h'
    cases e : f i0 with
    | false => rw [e] at h'; exact absurd h' (by simp)
    | true =>
      rw [e, cond_true] at h'
      by_cases c : i = i0
      · rw [c, e]
      · exact ih _ h' i (by omega) (by omega)
end Lighter.TeH
