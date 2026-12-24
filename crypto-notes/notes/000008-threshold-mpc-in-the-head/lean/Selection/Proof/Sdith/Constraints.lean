import Faest.Proof.UPolyGF
import Selection.Proof.Sdith.Field
/-! The constraints have degree 4 and vanish at the witness. -/
namespace Selection.Sdith
open Faest UPoly
open Eval (ev ev_bind ev_pure)
variable {P : Params}

section
variable {R : Type} [Zero R] [Add R] [Mul R] {const : K → R}

/-- A relation between `R` and `K` with degrees that the operations respect. -/
structure Respects (const : K → R) (Rel : R → K → Nat → Prop) : Prop where
  zero : ∀ d, Rel 0 0 d
  const : ∀ c d, Rel (const c) c d
  add : ∀ {p a q b d}, Rel p a d → Rel q b d → Rel (p + q) (a + b) d
  mul : ∀ {p a q b d e}, Rel p a d → Rel q b e → Rel (p * q) (a * b) (d + e)
  mono : ∀ {p a d e}, Rel p a d → d ≤ e → Rel p a e

variable {Rel : R → K → Nat → Prop} (h : Respects const Rel)
include h

theorem Respects.total {n d} {f : Nat → R} {g : Nat → K} (hf : ∀ j, Rel (f j) (g j) d) :
    Rel (total n f) (total n g) d := by
  induction n with
  | zero => exact h.zero d
  | succ n ih => exact h.add ih (hf n)

theorem Respects.weighted {s n d} {x : Nat → R} {y : Nat → K} (hx : ∀ j, Rel (x j) (y j) d) :
    Rel (weighted const s n x) (weighted id s n y) d :=
  h.total fun j => h.mono (h.mul (h.const _ 0) (hx j)) (by omega)

theorem Respects.mux {col x : Nat → R} {col' y : Nat → K} (hc : ∀ g, Rel (col g) (col' g) 0)
    (hx : ∀ j, Rel (x j) (y j) 1) (j g) : Rel (mux col x j g) (mux col' y j g) j := by
  induction j generalizing g with
  | zero => exact hc g
  | succ j ih =>
    refine h.add (h.mono (ih _) (by omega)) (h.total fun k => ?_)
    split
    · exact h.mul (h.add (ih _) (ih _)) (hx _)
    · exact h.zero _

theorem Respects.eval (F : Constraints) {x : Nat → R} {y : Nat → K} (hx : ∀ j, Rel (x j) (y j) 1) :
    Rel (F.eval const x) (F.eval id y) 4 :=
  h.add (h.total fun _ => h.add (h.mux (fun _ => h.const _ 0) (fun _ => hx _) 4 0)
    (h.mono (h.mul (h.weighted (d := 2) fun _ => h.add (h.mul (h.weighted fun _ => hx _) (h.weighted fun _ => hx _))
      (h.mono (h.weighted fun _ => hx _) (by omega))) (h.const _ 0)) (by omega))) (h.const _ 4)
end

theorem length_mulCoeffs_le (p q : List K) : (mulCoeffs p q).length ≤ p.length + q.length - 1 := by
  induction p with
  | nil => simp [mulCoeffs]
  | cons a p ih => cases p with
    | nil => simp [mulCoeffs]
    | cons b p =>
      rw [mulCoeffs, length_addCoeffs]
      · simp only [List.length_cons, List.length_map] at *; omega
      · simp

theorem respects_eval (X : K) :
    Respects Poly.const fun p a d => evalLow p.coeffs X = a ∧ p.coeffs.length ≤ d + 1 where
  zero _ := ⟨rfl, Nat.zero_le _⟩
  const c _ := ⟨by simp [Poly.const]; grind, by simp [Poly.const]⟩
  add := by
    rintro p _ q _ d ⟨rfl, hp⟩ ⟨rfl, hq⟩
    exact ⟨evalLow_addCoeffs _ _ _, by show (addCoeffs _ _).length ≤ _; rw [length_addCoeffs]; omega⟩
  mul := by
    rintro p _ q _ d e ⟨rfl, hp⟩ ⟨rfl, hq⟩
    exact ⟨evalLow_mulCoeffs _ _ _, Nat.le_trans (length_mulCoeffs_le _ _) (by omega)⟩
  mono h h' := ⟨h.1, by omega⟩

theorem evalLow_five {p : List K} (h : p.length ≤ 5) (X : K) : evalLow p X = total 5 fun k => p.getD k 0 * X ^ k := by
  simp only [total, GF.pow_succ, GF.pow_zero]
  match p, h with
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ | [_, _, _, _], _ | [_, _, _, _, _], _ => simp; grind

theorem constraintsDegree : ConstraintsDegree := by
  intro F w V X
  have := (respects_eval X).eval F (x := fun l => ⟨[w l, V l]⟩) (y := fun l => w l + X * V l)
    fun l => ⟨by simp; grind, Nat.le_refl _⟩
  rw [← this.1, evalLow_five this.2]; rfl

/-! The value depends on the 616 coordinates of the witness only. -/

section
variable {R : Type} [Zero R] [Add R] [Mul R] {const : K → R}

theorem atMostOne_congr {μ} {d d' : Nat → R} (h : ∀ k < μ - 1, d k = d' k) :
    atMostOne const μ d = atMostOne const μ d' := by
  have (s n) (hn : n ≤ μ - 1) : weighted const s n d = weighted const s n d' :=
    total_congr fun k hk => by rw [h k (by omega)]
  rw [atMostOne, atMostOne, this _ _ (Nat.le_refl _), this _ (μ - 2) (by omega), this _ (μ - 2) (by omega)]

theorem mux_congr {col x x' : Nat → R} (h : ∀ l < 11, x l = x' l) {j} (hj : j ≤ 4) (g) :
    mux col x j g = mux col x' j g := by
  induction j generalizing g with
  | zero => rfl
  | succ j ih =>
    simp only [mux, ih (by omega)]
    refine congrArg _ (total_congr fun k hk => ?_)
    rw [h _ (by unfold arity at hk; split at hk <;> omega)]

theorem eval_congr (F : Constraints) {x x' : Nat → R} (h : ∀ l < 616, x l = x' l) :
    F.eval const x = F.eval const x' := by
  refine congrArg (· + _) (total_congr fun c hc => ?_)
  rw [mux_congr (x' := fun l => x' (11 * c + l)) (fun l hl => h _ (by omega)) (Nat.le_refl _)]
  refine congrArg (_ + · * _) (total_congr fun j hj => congrArg _ (atMostOne_congr fun k hk => h _ ?_))
  unfold arity at hk; split at hk <;> omega
end

/-! The witness -/

theorem atMostOne_digit : ∀ μ ∈ [3, 4], ∀ p < 4, atMostOne id μ (fun k => (.ofBool (p == k + 1) : K)) = 0 := by
  decide +kernel

theorem mux_step {col x : Nat → K} {j g p : Nat} (hx : ∀ k < arity j - 1, x (3 * j + k) = .ofBool (p == k + 1))
    (hp : p < arity j) (hi : arity j * g + p < inputs j) : mux col x (j + 1) g = mux col x j (arity j * g + p) := by
  simp only [mux]
  cases p with
  | zero =>
    rw [total_zero, GF.add_zero]; rfl
    intro k hk
    rw [hx k hk]; simp [GF.mul_zero]
  | succ p =>
    rw [total_single (k := p) (by omega), ite_eq_left (by omega), hx p (by omega)]
    · simp only [beq_self_eq_true, GF.ofBool_true, Nat.add_assoc]; grind
    · intro k hk hne
      rw [hx k hk, show (p + 1 == k + 1) = false by simpa using hne.symm]; simp [GF.mul_zero]

theorem mux_position {col x : Nat → K} {p : Nat} (hp : p < 185)
    (hx : ∀ j < 4, ∀ k < arity j - 1, x (3 * j + k) = .ofBool (p / 4 ^ j % 4 == k + 1)) : mux col x 4 0 = col p := by
  rw [mux_step (hx 3 (by omega)), mux_step (hx 2 (by omega)), mux_step (hx 1 (by omega)), mux_step (hx 0 (by omega))]
  · exact congrArg col (by simp only [arity, Nat.reduceEqDiff, reduceIte, Nat.reducePow]; omega)
  all_goals simp only [arity, inputs, Nat.reduceEqDiff, reduceIte, Nat.reducePow]; omega

theorem batch_add (F : Constraints) (a b : Word 432) : F.batch (a + b) = F.batch a + F.batch b := by
  simp only [Constraints.batch, part_add, GF.mul_add, total_add]

theorem batch_zero (F : Constraints) : F.batch 0 = 0 := total_zero fun _ _ => by rw [part_zero, GF.mul_zero]

theorem eval_encode (H γ) {pos : Nat → Nat} (hp : ∀ c, pos c < 185) :
    Constraints.eval id ⟨H, syndrome H pos, γ⟩ (fun l => (.ofBool ((encodeWitness pos).bit l) : K)) = 0 := by
  have hx (c) (hc : c < 56) (j) (hj : j < 4) (k) (hk : k < arity j - 1) :
      (encodeWitness pos).bit (11 * c + (3 * j + k)) = (pos c / 4 ^ j % 4 == k + 1) := by
    have : k < 3 ∧ 3 * j + k < 11 := by unfold arity at hk; split at hk <;> omega
    simp only [encodeWitness, Word.bit, getLsbD_bvOfFn]
    rw [show (11 * c + (3 * j + k)) / 11 = c by omega, show (11 * c + (3 * j + k)) % 11 = 3 * j + k by omega,
      show (3 * j + k) / 3 = j by omega, show (3 * j + k) % 3 = k by omega, decide_eq_true (by omega), Bool.true_and]
  simp only [Constraints.eval, id, syndrome]
  rw [map_total _ (batch_zero _) (batch_add _), GF.add_eq_zero_iff]
  refine total_congr fun c hc => ?_
  rw [mux_position (hp c) fun j hj k hk => by rw [hx c hc j hj k hk], weighted, total_zero (n := 4), GF.zero_mul, GF.add_zero]
  intro j hj
  rw [atMostOne_congr (d' := fun k => .ofBool (pos c / 4 ^ j % 4 == k + 1)) fun k hk => by
      rw [Nat.add_assoc, hx c hc j hj k hk],
    atMostOne_digit _ (by unfold arity; split <;> simp) _ (Nat.mod_lt _ (by decide)), GF.mul_zero]

theorem witness_parts (x : Word 616) : witness (.ofFn fun j => x.part (128 * j) 128) = x := by
  refine word_ext fun l hl => ?_
  simp only [witness, Word.bit, Word.part, BitVec.getLsbD_setWidth, BitVec.getLsbD_append, Vector.getElem_ofFn,
    BitVec.getLsbD_extractLsb', hl, decide_true, Bool.true_and]
  repeat' split
  all_goals rw [decide_eq_true (by omega), Bool.true_and]; exact congrArg _ (by omega)

theorem eval_witness {f : Fns P} {pk w} (hk : KeyPair f pk w) (h) :
    (ev (S := O P) f (constraints pk h)).eval id (fun l => (.ofBool ((witness w).bit l) : K)) = 0 := by
  obtain ⟨pos, hp, e⟩ := hk
  rw [yields_iff (det_keyPair ..)] at e
  simp only [keyPair, ev_bind, ev_pure, Prod.mk.injEq] at e
  have hy : pk.y = _ := (congrArg PK.y e.1).symm
  simp only [constraints, ev_bind, ev_pure, hy, ← e.2, witness_parts]
  exact eval_encode _ _ hp

theorem constraintsVanish : ConstraintsVanish := by
  intro P f pk w h F hk e
  rw [yields_iff (det_constraints ..)] at e
  exact e ▸ eval_witness hk h

end Selection.Sdith
