import NistP.SmallBase.Math.PartsNine
import NistP.Formulas.Doubling.AheadSquaresAsReady
/-! # The chain whose addition takes nine pairs of products -/
namespace NistP.SmallBase
open Formulas
variable {K : Type} [Field K] [DecidableEq K] {a b : K} {r : List K}

def Ahead9 (R : Pt a b) (r : List K) : Prop := r.length = 34 ∧ Rep.aheadSq R (r.getD 0 0) (r.getD 1 0) (r.getD 2 0) (r.getD 3 0) (r.getD 4 0)

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
include h2 h3

theorem Ahead9.twice {R : Pt a b} (h : Ahead9 R r) (o : ∀ i, (2 : ℤ) ^ i • R ≠ 0) : ∀ k, Ahead9 ((-2 : ℤ) ^ k • R) ((ringOps K).plays Chain.nine.twice k r)
  | 0 => by simpa [Ops.plays] using h
  | k + 1 => by
    have ih := h.twice o k
    refine played nineTwice (Ahead9 _) (nine_twice ih.1) fun _ ⟨l, _, _, _, _, _, ε, e⟩ => ⟨l, ?_⟩
    simp only [read, List.map, List.cons.injEq] at e
    simp only [e]
    convert dbl_ahead_squares_2m6s.correct h2 h3 ih.2 ε (goes o 2 k) using 1; module

/-- The addition, of a column that is stored twelvefold -/
theorem nine_add {F : K} (c : 2 * F ≠ 0) {R T : Pt (-3 : K) b} {t U n B G z U' n' B' G' z' x y w} (g : Rep.readySq (frame c R) U n B G z) (p : Over F T t) (s : Fine R T) (o : Lasts (R + T))
    (ε : madd_ready_to_ahead_11m7s.prog.eval [U, n, B, G, z, 12 * t.1, 12 * t.2] = [U', n', B', G', z', x, y, w]) : Rep.aheadSq (frame c (R + T)) U' n' B' G' z' :=
  map_add (frame c) R T ▸ (madd_ready_to_ahead_11m7s.correct h2 h3 (mul_inv_cancel₀ h3) g ⟨_, _, p.frame c, by linear_combination 4 * t.1 * mul_inv_cancel₀ h3, by linear_combination 4 * t.2 * mul_inv_cancel₀ h3⟩ ε (s.frame c).1 (s.frame c).2
    (by simpa using o.frame c 1)).1

omit h2 h3 in
/-- On the curve over 2F -/
theorem Chain.nine_sound : Chain.nine.Sound := fun K _ _ b h2 h3 => by
  have f : ((Chain.nine.fx : K) = 12 ∧ (Chain.nine.fn : K) = 12) := ⟨by simp [Chain.nine], by simp [Chain.nine]⟩
  refine ⟨fun F R r => ∀ c : 2 * F ≠ 0, Ahead9 (frame c R) r, fun {F T U t u} _ p _ m c => ?_, fun {F R T r t} _ h o p s m c => ?_, fun {F R T r t} hF h o _ => ?_⟩
  · obtain ⟨p', -, s, m⟩ := m rfl
    refine played nineEnter (Ahead9 (frame c (T + U))) (nine_enter rfl) fun _ ⟨l, _, _, _, _, _, _, _, _, ε, q⟩ => ⟨l, ?_⟩
    simp only [read, List.map, List.cons.injEq] at q
    simp only [opening_getD .nine (by decide) t u (F ^ 2), f] at ε
    simp only [q, add_comm T]
    exact nine_add h2 h3 c ⟨_, _, p'.frame c, h2, by ring, by ring, by ring⟩ p ⟨fun e => s.1 (by rw [← neg_sub, e, neg_zero]), add_comm T U ▸ s.2⟩ (add_comm T U ▸ m) ε
  · show Ahead9 _ ((ringOps K).play Chain.nine.seam (Ops.give ((ringOps K).plays Chain.nine.twice 9 r) _))
    have g := (h c).twice h2 h3 (o.frame c) 9
    generalize (ringOps K).plays _ _ _ = ρ at g ⊢
    obtain ⟨l, x, y, g, z0, e1, e2, e3, e4⟩ := g
    refine played nineSeam (Ahead9 _) (nine_seam ((give_length _).trans l)) fun _ ⟨l', _, _, _, _, _, _, _, _, ε, q⟩ => ⟨l', ?_⟩
    simp only [read, List.map, List.cons.injEq] at q
    simp only [give_getD (show 8 ≤ ρ.length by omega), stored_eq, f, Nat.reduceEqDiff, if_true, if_false] at ε
    simp only [q]
    refine nine_add h2 h3 c ?_ p s (m rfl) ε
    convert ahead_squares_as_ready.correct h2 h3 (U := ρ.getD 0 0) (V := ρ.getD 0 0) (n := ρ.getD 1 0) (G := ρ.getD 3 0) (z := -ρ.getD 4 0) ⟨x, -y, g.neg, neg_ne_zero.2 z0, by linear_combination -e1, e2, by linear_combination e3, by linear_combination e4⟩ rfl using 1
    rw [map_zsmul]; show (2 : ℤ) ^ 10 • _ = _; module
  · have c := mul_ne_zero h2 hF
    refine (if_neg Bool.false_ne_true).mpr (?_ : Ends F ((2 : ℤ) ^ 9 • R) ((ringOps K).play Chain.nine.leave (Ops.give ((ringOps K).plays Chain.nine.twice 8 r) t)))
    have g := (h c).twice h2 h3 (o.frame c) 8
    generalize (ringOps K).plays _ _ _ = ρ at g ⊢
    obtain ⟨l, g⟩ := g
    refine played nineLeave _ (nine_leave ((give_length t).trans l)) fun _ ⟨_, _, _, Z, ε, q⟩ => ?_
    simp only [read, List.map, List.cons.injEq] at q
    simp only [give_getD (show 8 ≤ ρ.length by omega), Nat.reduceEqDiff, if_false] at ε
    obtain ⟨x, y, p, z0, rfl, rfl⟩ := ahead_squares_exit_1m.correct h2 h3 g ε
    refine ⟨_, mul_ne_zero h2 z0, by rw [q.2.2.1, q.2.2.2.1, ← pow_succ], ?_⟩
    convert Over.of_frame (P := (2 : ℤ) ^ 9 • R) (Z := Z) c (by convert p using 1; rw [map_zsmul]; module) using 2
    exacts [q.1, q.2.1]

end NistP.SmallBase
