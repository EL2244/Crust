import Model.Reject.Basic1
import Model.Smooth.Process
set_option linter.unusedSectionVars false
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

structure Pos {α : Type} (E : (α → ℝ) → ℝ) : Prop extends LinExp E where
  mono : ∀ F G, (∀ x, F x ≤ G x) → E F ≤ E G

variable {α β : Type} {E : (α → ℝ) → ℝ}

theorem Pos.of_mean (h : Mean E) : Pos E := ⟨h.toLinExp, h.mono⟩
theorem pos_sumTo (n : Nat) : Pos (fun F : Nat → ℝ => sumTo n F) where
  add F G := sumTo_add n F G
  smul c F := sumTo_mul_left n c F
  mono _ _ h := sumTo_le (fun i _ => h i)
theorem pos_sumVec (n m : Nat) : Pos (fun F : List Nat → ℝ => sumVec n m F) where
  add F G := sumVec_add n m F G
  smul c F := sumVec_mul_left n m c F
  mono _ _ h := sumVec_le (fun l _ _ => h l)
theorem Pos.weight (h : Pos E) {w : α → ℝ} (hw : ∀ x, 0 ≤ w x) : Pos (fun F => E (fun x => w x * F x)) where
  add F G := by
    show E _ = E _ + E _
    rw [← h.add]; congr 1; funext x; grind
  smul c F := by
    show E _ = c * E _
    rw [← h.smul]; congr 1; funext x; grind
  mono F G k := h.mono _ _ (fun x => mul_le_left (hw x) (k x))
theorem Pos.comp (h : Pos E) (e : α → β) : Pos (fun F : β → ℝ => E (fun x => F (e x))) where
  add _ _ := h.add _ _
  smul _ _ := h.smul _ _
  mono _ _ k := h.mono _ _ (fun x => k (e x))
theorem Pos.bind {E' : α → (β → ℝ) → ℝ} (h : Pos E) (h' : ∀ a, Pos (E' a)) :
    Pos (fun F : α × β → ℝ => E (fun a => E' a (fun b => F (a, b)))) where
  add F G := by
    show E _ = E _ + E _
    rw [← h.add]; congr 1; funext a; exact (h' a).add _ _
  smul c F := by
    show E _ = c * E _
    rw [← h.smul]; congr 1; funext a; exact (h' a).smul _ _
  mono F G k := h.mono _ _ (fun a => (h' a).mono _ _ (fun b => k (a, b)))
theorem lin_zero (h : LinExp E) : E (fun _ => 0) = 0 := by
  have := h.smul 0 (fun _ => 0)
  rw [show (fun _ : α => (0 : ℝ) * 0) = fun _ => 0 by funext _; grind] at this
  rw [this]; grind
theorem lin_sub (h : LinExp E) (F G : α → ℝ) : E (fun x => F x - G x) = E F - E G := by
  have := h.add F (fun x => -1 * G x)
  rw [h.smul] at this
  rw [show (fun x => F x - G x) = (fun x => F x + -1 * G x) by funext x; grind, this]; grind
theorem lin_mul_right (h : LinExp E) (F : α → ℝ) (c : ℝ) : E (fun x => F x * c) = E F * c := by
  rw [show (fun x => F x * c) = (fun x => c * F x) by funext x; grind, h.smul]; grind
theorem lin_sumTo (h : LinExp E) (n : Nat) (F : Nat → α → ℝ) :
    E (fun x => sumTo n (fun i => F i x)) = sumTo n (fun i => E (F i)) := by
  induction n with
  | zero => simp only [sumTo_zero]; exact lin_zero h
  | succ n ih => simp only [sumTo_succ]; rw [h.add, ih]
theorem lin_sumVec (h : LinExp E) (n m : Nat) (F : List Nat → α → ℝ) :
    E (fun x => sumVec n m (fun w => F w x)) = sumVec n m (fun w => E (F w)) := by
  induction m generalizing F with
  | zero => rfl
  | succ m ih =>
    simp only [sumVec_succ]
    rw [lin_sumTo h n (fun i x => sumVec n m (fun l => F (i :: l) x))]
    exact sumTo_congr (fun i _ => ih (fun l => F (i :: l)))
theorem Pos.nonneg (h : Pos E) {F : α → ℝ} (hF : ∀ x, 0 ≤ F x) : 0 ≤ E F := by
  have := h.mono (fun _ => 0) F hF
  rwa [lin_zero h.toLinExp] at this
theorem Pos.ab_le (h : Pos E) (F : α → ℝ) : ab (E F) ≤ E (fun x => ab (F x)) := by
  have a := h.mono F _ (fun x => (le_ab (F x)).1)
  have b := h.mono (fun x => -1 * F x) (fun x => ab (F x)) (fun x => by have := (le_ab (F x)).2; grind)
  rw [h.smul] at b
  exact Rej.ab_le a (by grind)
theorem Pos.cs_sq (h : Pos E) (F G : α → ℝ) :
    E (fun x => F x * G x) * E (fun x => F x * G x) ≤ E (fun x => F x * F x) * E (fun x => G x * G x) := by
  have key : ∀ t : ℝ, 0 ≤ E (fun x => F x * F x) - 2 * t * E (fun x => F x * G x) + t * t * E (fun x => G x * G x) := fun t => by
    have := h.nonneg (F := fun x => (F x - t * G x) * (F x - t * G x)) (fun x => sq_nn _)
    rwa [show (fun x => (F x - t * G x) * (F x - t * G x))
      = (fun x => (F x * F x - 2 * t * (F x * G x)) + t * t * (G x * G x)) by funext x; grind,
      h.add, lin_sub h.toLinExp, h.smul, h.smul] at this
  have hA := h.nonneg (F := fun x => F x * F x) (fun x => sq_nn _)
  have hB := h.nonneg (F := fun x => G x * G x) (fun x => sq_nn _)
  generalize E (fun x => F x * F x) = A at *
  generalize E (fun x => G x * G x) = B at *
  generalize E (fun x => F x * G x) = C at *
  by_cases b0 : B = 0
  · by_cases c0 : C = 0
    · rw [c0, b0]; grind
    · have m := Field.mul_inv_cancel c0
      have := key ((A + 1) * C⁻¹)
      generalize C⁻¹ = j at *
      rw [b0, show 2 * ((A + 1) * j) * C = 2 * (A + 1) * (C * j) by grind, m] at this
      grind
  · have m := Field.mul_inv_cancel b0
    have := mul_le_left hB (key (C * B⁻¹))
    generalize B⁻¹ = j at *
    rw [show B * (A - 2 * (C * j) * C + C * j * (C * j) * B) = A * B - 2 * (C * C) * (B * j) + C * C * ((B * j) * (B * j)) by grind,
      m] at this
    grind
theorem Pos.cs (h : Pos E) (F G : α → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : E (fun x => F x * F x) ≤ a * a) (hG : E (fun x => G x * G x) ≤ b * b) :
    ab (E (fun x => F x * G x)) ≤ a * b := by
  have c := h.cs_sq F G
  have p := Noise.mul_le_mul4 (h.nonneg (F := fun x => F x * F x) (fun x => sq_nn _)) hF
    (h.nonneg (F := fun x => G x * G x) (fun x => sq_nn _)) hG
  apply RealForm.le_of_sq_le (mul_nonneg' ha hb)
  rw [ab_sq]; grind
theorem jensen_sq (h : Mean E) (F : α → ℝ) : E F * E F ≤ E (fun x => F x * F x) := by
  have := (Pos.of_mean h).cs_sq F (fun _ => 1)
  simp only [Semiring.mul_one] at this
  rwa [h.const, Semiring.mul_one] at this
theorem jensen_pow (h : Mean E) {F : α → ℝ} (hF : ∀ x, 0 ≤ F x) (q : Nat) : E F ^ q ≤ E (fun x => F x ^ q) := by
  cases q with
  | zero => simp only [Semiring.pow_zero]; rw [h.const]; exact Std.le_refl _
  | succ n =>
    have m0 := (Pos.of_mean h).nonneg hF
    have := h.mono _ _ (fun x => tangent_pow (hF x) m0 n)
    rw [h.smul, h.add, h.const, Semiring.pow_succ] at this
    rw [Semiring.pow_succ]
    generalize E F ^ n = L at *
    grind
namespace BasicAux
theorem lim_inv_succ : IsLim (fun N : Nat => ((N : ℝ) + 1)⁻¹) 0 := by
  apply isLim_of_near (C := 1); intro n _
  have n0 := Noise.cast_nonneg (K := ℝ) n
  have i := Noise.inv_pos' (show (0 : ℝ) < (n : ℝ) + 1 by grind)
  have m := Field.mul_inv_cancel (a := (n : ℝ) + 1) (by grind)
  have p := mul_nonneg' n0 (Std.le_of_lt i)
  generalize ((n : ℝ) + 1)⁻¹ = j at *
  constructor <;> grind
theorem le_pow_of_forall {x c : ℝ} (p : Nat) (h : ∀ ε : ℝ, 0 < ε → x ≤ (c + ε) ^ p) : x ≤ c ^ p := by
  have l := lim_pow (Sm.IsLim.add (Sm.IsLim.const c) lim_inv_succ) p
  rw [show c + 0 = c by grind] at l
  exact l.ge 0 (fun n _ => h _ (Noise.inv_pos' (by have := Noise.cast_nonneg (K := ℝ) n; grind)))
theorem ab_pow_even (a : ℝ) (q : Nat) : ab a ^ (2 * q) = a ^ (2 * q) := by
  rw [Noise.pow_mul', Noise.pow_mul', Semiring.pow_two, Semiring.pow_two, ab_sq]
theorem convex_two {u v a b : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (ha : 0 < a) (hb : 0 < b) (n : Nat) :
    (u + v) ^ (n + 1) ≤ (a + b) ^ n * (u ^ (n + 1) / a ^ n + v ^ (n + 1) / b ^ n) := by
  have i := Noise.inv_pos' (show 0 < a + b by grind)
  have m := Field.mul_inv_cancel (a := a + b) (by grind)
  have l0 : 0 ≤ (u + v) * (a + b)⁻¹ := mul_nonneg' (by grind) (Std.le_of_lt i)
  have e : u + v = (u + v) * (a + b)⁻¹ * (a + b) := by
    rw [show (u + v) * (a + b)⁻¹ * (a + b) = (u + v) * ((a + b) * (a + b)⁻¹) by grind, m]; grind
  generalize (u + v) * (a + b)⁻¹ = l at *
  have t1 := tangent_ratio hu ha l0 n
  have t2 := tangent_ratio hv hb l0 n
  have s : l ^ (n + 1) * (a + b) ≤ u ^ (n + 1) / a ^ n + v ^ (n + 1) / b ^ n := by
    have e2 : ((n : ℝ) + 1) * l ^ n * u + ((n : ℝ) + 1) * l ^ n * v = ((n : ℝ) + 1) * (l ^ (n + 1) * (a + b)) := by
      rw [Semiring.pow_succ, show ((n : ℝ) + 1) * l ^ n * u + ((n : ℝ) + 1) * l ^ n * v = ((n : ℝ) + 1) * l ^ n * (u + v) by grind, e]
      grind
    generalize u ^ (n + 1) / a ^ n = U at *
    generalize v ^ (n + 1) / b ^ n = V at *
    generalize l ^ (n + 1) = L at *
    generalize l ^ n = L' at *
    grind
  have := mul_le_left (pow_nonneg' (show 0 ≤ a + b by grind) n) s
  rw [e, CommSemiring.mul_pow, Semiring.pow_succ (a + b) n]
  generalize u ^ (n + 1) / a ^ n + v ^ (n + 1) / b ^ n = U at *
  generalize l ^ (n + 1) = L at *
  generalize (a + b) ^ n = S at *
  grind
theorem div_pow_le {x a : ℝ} (ha : 0 < a) (n : Nat) (h : x ≤ a ^ (n + 1)) : x * (a ^ n)⁻¹ ≤ a := by
  have p := Noise.pow_pos' ha n
  have m := Field.mul_inv_cancel (a := a ^ n) (by grind)
  have := mul_le_right (Std.le_of_lt (Noise.inv_pos' p)) h
  rw [Semiring.pow_succ, show a ^ n * a * (a ^ n)⁻¹ = a * (a ^ n * (a ^ n)⁻¹) by grind, m] at this
  grind
theorem mink_pos (h : Pos E) (q : Nat) (hq : 0 < q) (F G : α → ℝ) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hF : E (fun x => F x ^ (2 * q)) ≤ a ^ (2 * q)) (hG : E (fun x => G x ^ (2 * q)) ≤ b ^ (2 * q)) :
    E (fun x => (F x + G x) ^ (2 * q)) ≤ (a + b) ^ (2 * q) := by
  obtain ⟨n, hn⟩ : ∃ n, 2 * q = n + 1 := ⟨2 * q - 1, by omega⟩
  have pw : ∀ x, (F x + G x) ^ (2 * q)
      ≤ (a + b) ^ n * (F x ^ (2 * q) * (a ^ n)⁻¹ + G x ^ (2 * q) * (b ^ n)⁻¹) := fun x => by
    have c := convex_two (ab_nonneg (F x)) (ab_nonneg (G x)) ha hb n
    rw [← hn, ab_pow_even, ab_pow_even, Field.div_eq_mul_inv, Field.div_eq_mul_inv] at c
    rw [← ab_pow_even]
    exact Std.le_trans (pow_le_pow_left' (ab_nonneg _) (ab_add _ _) _) c
  have := h.mono _ _ pw
  rw [h.smul, h.add, lin_mul_right h.toLinExp, lin_mul_right h.toLinExp] at this
  rw [hn] at hF hG
  have a1 := div_pow_le ha n hF
  have b1 := div_pow_le hb n hG
  rw [← hn] at a1 b1
  have := Std.le_trans this (mul_le_left (pow_nonneg' (show 0 ≤ a + b by grind) n) (show _ ≤ a + b by grind))
  rw [hn] at this ⊢
  rwa [Semiring.pow_succ (a + b) n]
end BasicAux

theorem Pos.mink (h : Pos E) (q : Nat) (hq : 0 < q) (F G : α → ℝ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hF : E (fun x => F x ^ (2 * q)) ≤ a ^ (2 * q)) (hG : E (fun x => G x ^ (2 * q)) ≤ b ^ (2 * q)) :
    E (fun x => (F x + G x) ^ (2 * q)) ≤ (a + b) ^ (2 * q) :=
  BasicAux.le_pow_of_forall _ (fun ε hε => by
    have := BasicAux.mink_pos h q hq F G (a := a + ε / 2) (b := b + ε / 2) (by grind) (by grind)
      (Std.le_trans hF (pow_le_pow_left' ha (by grind) _)) (Std.le_trans hG (pow_le_pow_left' hb (by grind) _))
    rwa [show a + ε / 2 + (b + ε / 2) = a + b + ε by grind] at this)
theorem Pos.mink_sum (h : Pos E) (q : Nat) (hq : 0 < q) (m : Nat) (F : Nat → α → ℝ) (a : Nat → ℝ)
    (ha : ∀ i, i < m → 0 ≤ a i) (hF : ∀ i, i < m → E (fun x => F i x ^ (2 * q)) ≤ a i ^ (2 * q)) :
    E (fun x => sumTo m (fun i => F i x) ^ (2 * q)) ≤ sumTo m a ^ (2 * q) := by
  induction m with
  | zero =>
    simp only [sumTo_zero]
    obtain ⟨n, hn⟩ : ∃ n, 2 * q = n + 1 := ⟨2 * q - 1, by omega⟩
    rw [hn, Semiring.pow_succ, Semiring.mul_zero, lin_zero h.toLinExp]; exact Std.le_refl _
  | succ m ih =>
    simp only [sumTo_succ]
    exact h.mink q hq _ _ (sumTo_nonneg (fun i hi => ha i (by omega))) (ha m (by omega))
      (ih (fun i hi => ha i (by omega)) (fun i hi => hF i (by omega))) (hF m (by omega))
theorem Pos.holder (h : Pos E) (b : Nat) {p q : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x) :
    E p ^ (b + 1) ≤ E (fun x => p x ^ (b + 1) / q x ^ b) * E q ^ b := by
  have key : ∀ l : ℝ, 0 ≤ l → ((b : ℝ) + 1) * l ^ b * E p
      ≤ E (fun x => p x ^ (b + 1) / q x ^ b) + (b : ℝ) * l ^ (b + 1) * E q := fun l hl => by
    have := h.mono _ _ (fun x => tangent_ratio (hp x) (hq x) hl b)
    rwa [h.smul, h.add, h.smul] at this
  have P0 := h.nonneg hp
  have Q0 := h.nonneg (fun x => Std.le_of_lt (hq x))
  have S0 : 0 ≤ E (fun x => p x ^ (b + 1) / q x ^ b) := h.nonneg (fun x => by
    rw [Field.div_eq_mul_inv]
    exact mul_nonneg' (pow_nonneg' (hp x) _) (Noise.inv_nonneg' (pow_nonneg' (Std.le_of_lt (hq x)) _)))
  generalize E (fun x => p x ^ (b + 1) / q x ^ b) = S at *
  generalize E p = P at *
  generalize E q = Q at *
  have b0 := Noise.cast_nonneg (K := ℝ) b
  by_cases q0 : Q = 0
  · cases b with
    | zero =>
      have := key 1 (by grind)
      rw [Noise.cast_zero, Semiring.pow_zero] at this
      rw [Semiring.pow_zero, Semiring.pow_succ, Semiring.pow_zero]; grind
    | succ c =>
      have p0 : P = 0 := by
        apply Classical.byContradiction; intro np
        have pp : 0 < P := by grind
        have i := Noise.inv_pos' pp
        have m := Field.mul_inv_cancel np
        have s1 := mul_nonneg' (show 0 ≤ S + 1 by grind) (Std.le_of_lt i)
        have l1 : 1 ≤ 1 + (S + 1) * P⁻¹ := by grind
        have k := key _ (show 0 ≤ 1 + (S + 1) * P⁻¹ by grind)
        have g := Noise.pow_le_pow_exp l1 (show 1 ≤ c + 1 by omega)
        rw [Semiring.pow_one] at g
        have g2 := mul_le_right P0 g
        have g3 : 0 ≤ ((c + 1 : Nat) : ℝ) * ((1 + (S + 1) * P⁻¹) ^ (c + 1) * P) :=
          mul_nonneg' b0 (mul_nonneg' (pow_nonneg' (by grind) _) P0)
        rw [show (1 + (S + 1) * P⁻¹) * P = P + (S + 1) * (P * P⁻¹) by grind, m] at g2
        rw [q0] at k
        generalize (1 + (S + 1) * P⁻¹) ^ (c + 1) = L at *
        generalize (1 + (S + 1) * P⁻¹) ^ (c + 1 + 1) = L' at *
        grind
      rw [p0, q0, Semiring.pow_succ (0 : ℝ) (c + 1), Semiring.pow_succ (0 : ℝ) c]; grind
  · have qp : 0 < Q := by grind
    have i := Noise.inv_pos' qp
    have m := Field.mul_inv_cancel q0
    have k := key (P * Q⁻¹) (mul_nonneg' P0 (Std.le_of_lt i))
    have e : P = P * Q⁻¹ * Q := by rw [show P * Q⁻¹ * Q = P * (Q * Q⁻¹) by grind, m]; grind
    generalize P * Q⁻¹ = l at *
    have s : l ^ b * P ≤ S := by
      rw [Semiring.pow_succ, show (b : ℝ) * (l ^ b * l) * Q = (b : ℝ) * l ^ b * (l * Q) by grind, ← e] at k
      generalize l ^ b = L at *
      grind
    have := mul_le_right (pow_nonneg' Q0 b) s
    have e2 : P ^ (b + 1) = l ^ b * P * Q ^ b := by
      rw [Semiring.pow_succ]
      conv => lhs; lhs; rw [e]
      rw [CommSemiring.mul_pow]; grind
    rw [e2]; exact this

end Rej
