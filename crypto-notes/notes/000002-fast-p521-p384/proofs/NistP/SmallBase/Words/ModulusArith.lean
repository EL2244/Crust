import NistP.SmallBase.Words.ModulusEval
import NistP.SmallBase.Words.Spec
/-! # What the specifications say of numbers -/
namespace NistP.SmallBase.Words.Modulus
open Isa NistP.Arith NistP.Cert.Inv NistP.Inversion
set_option maxHeartbeats 400000
set_option exponentiation.threshold 700

theorem num_shift {b s n : Nat} {x y : List W} {f : List W → Nat → Int} (hf : f = uAt ∨ f = sAt) (h : x.length = s) :
    num b (f (x ++ y)) s n = num b (f y) 0 n :=
  num_congr fun i _ => by rcases hf with rfl | rfl <;> simp [uAt, sAt, List.getElem?_append_right, h]

/-! ## Sides without signs -/

def unsigned (s : Side) : Bool :=
  s.words.all (fun e => e.2.lo == 0 && decide (e.1 < vbase) && s.words.get e.1 == e.2) && s.rels.isEmpty && s.dvds.isEmpty &&
    (s.elems ++ s.sums.map (·.1)).all (·.all fun e => decide (e.1 < vbase))

theorem int_u {s : Side} (h : unsigned s = true) (x : List W) {i : Nat} (hi : i < vbase) : s.words.int x i = uAt x i := by
  simp only [unsigned, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  have : (s.words.get i).lo = 0 := by
    unfold Ranges.get
    cases e : s.words.lookup i with
    | none => rfl
    | some r => exact (h.1.1.1 _ (mem_of_lookup e)).1.1
  have := (x.getD i 0).isLt
  rw [Ranges.int_lt _ _ hi, dec, ‹(s.words.get i).lo = 0›, uAt]; omega

theorem val_u {s : Side} (h : unsigned s = true) (x : List W) {e : Fe} (he : e ∈ s.elems ++ s.sums.map (·.1)) : e.val s.words x = valWith (uAt x) e := by
  rw [val_eq]
  refine valWith_congr fun a ha => int_u h x ?_
  simp only [unsigned, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact h.2 e he a ha

theorem inRange_u {s : Side} (h : unsigned s = true) (x : List W) : s.InRange x ↔
    (∀ e ∈ s.words, uAt x e.1 ≤ e.2.hi) ∧ ∀ e ∈ s.sums, e.2.lo ≤ valWith (uAt x) e.1 ∧ valWith (uAt x) e.1 ≤ e.2.hi := by
  have h' := h
  simp only [unsigned, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq, List.isEmpty_iff] at h'
  simp only [Side.InRange, h'.1.1.2, h'.1.2, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine and_congr (forall₂_congr fun e he => ?_) (forall₂_congr fun e he => ?_)
  · rw [int_u h x (h'.1.1.1 e he).1.2, (h'.1.1.1 e he).2]
  · rw [val_u h x (List.mem_append_right _ (List.mem_map_of_mem he))]

theorem vals_u {s : Side} (h : unsigned s = true) (x : List W) : s.vals x = s.elems.map (valWith (uAt x)) :=
  List.map_congr_left fun _ he => val_u h x (List.mem_append_left _ he)

variable {f : List W → List W} {P Q : List W → Prop}

macro "prog_at " h:ident : tactic => `(tactic|
  simp [side, Slp.eval, Slp.runLines, Expr.eval, comb, valWith, valWith_limbs, -mul_eq_mul_left_iff] at $h:ident)

theorem diff_fact (h : diff.Holds f P) (x : List W) :
    uAt (f x) 9 ≤ 1 ∧ num 64 (uAt (f x)) 0 9 - 2 ^ 576 * uAt (f x) 9 = num 64 (uAt x) 0 9 - num 64 (uAt x) 9 9 := by
  obtain ⟨-, r, c⟩ := h x ((inRange_u (by decide +kernel) x).2 (by simp [diff, side]))
  have c := Congr.eq0 c 0
  rw [vals_u (by decide +kernel), vals_u (by decide +kernel)] at c
  refine ⟨((inRange_u (by decide +kernel) _).1 r).1 (bitRange 9) (by simp [diff, side]), ?_⟩
  simp only [diff, side, List.map, valWith, valWith_limbs, Slp.eval, Slp.runLines, Expr.eval, List.getD_cons_zero, List.getD_cons_succ,
    List.cons_append, List.nil_append, one_mul] at c
  rw [← c]; ring

end NistP.SmallBase.Words.Modulus
