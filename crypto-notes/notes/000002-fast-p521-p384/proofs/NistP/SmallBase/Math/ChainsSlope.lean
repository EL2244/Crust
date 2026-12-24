import NistP.SmallBase.Math.PartsSlope
/-! # The chain that doubles twice in five products and nine squares -/
namespace NistP.SmallBase
open Formulas
variable {K : Type} [Field K] [DecidableEq K] {a b : K} {r : List K}

def Sloped (R : Pt a b) (r : List K) : Prop := r.length = 26 ∧ Rep.jacSlope R (r.getD 0 0) (r.getD 1 0) (r.getD 2 0) (r.getD 3 0) (r.getD 4 0) (r.getD 5 0)

theorem Sloped.twice (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {R : Pt a b} (h : Sloped R r) (o : ∀ i, (2 : ℤ) ^ i • R ≠ 0) :
    ∀ k, Sloped ((-2 : ℤ) ^ (2 * k) • R) ((ringOps K).plays Chain.slope.twice k r)
  | 0 => by simpa [Ops.plays] using h
  | k + 1 => by
    have ih := h.twice h2 h3 o k
    refine played slopeTwice (Sloped _) (slope_twice ih.1) fun _ ⟨l, _, _, _, _, _, _, ε, e⟩ => ⟨l, ?_⟩
    simp only [read, List.map, List.cons.injEq] at e
    simp only [e]
    convert dbl2_slope_5m9s.correct h2 h3 ih.2 ε (goes o 2 _) using 1; module

/-- On the curve over 2F -/
theorem Chain.slope_sound : Chain.slope.Sound := fun K _ _ b h2 h3 => by
  have f : ((Chain.slope.fx : K) = 4 ∧ (Chain.slope.fn : K) = 4) := ⟨by simp [Chain.slope], by simp [Chain.slope]⟩
  refine ⟨fun F R r => ∀ c : 2 * F ≠ 0, Sloped (frame c R) r, fun {F T U t u} _ p _ _ c => ?_, fun {F R T r t} _ h o p s _ c => ?_, fun {F R T r t} hF h o _ => ?_⟩
  · refine played slopeEnter (Sloped (frame c T)) (slope_enter rfl) fun _ ⟨l, q⟩ => ⟨l, _, _, p.frame c, ?_⟩
    simp only [read, List.map, List.cons.injEq, opening_getD .slope (by decide) t u (F ^ 2), f] at q
    simp only [q]
    refine ⟨h2, ?_, ?_, ?_, ?_, ?_⟩ <;> first | trivial | ring
  · show Sloped _ ((ringOps K).play Chain.slope.seam (Ops.give ((ringOps K).plays Chain.slope.twice 2 r) _))
    have g := (h c).twice h2 h3 (o.frame c) 2
    generalize (ringOps K).plays _ _ _ = ρ at g ⊢
    obtain ⟨l, g⟩ := g
    refine played slopeSeam (Sloped _) (slope_seam ((give_length _).trans l)) fun _ ⟨l', _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ε0, ε1, ε2, q⟩ => ⟨l', ?_⟩
    simp only [read, List.map, List.cons.injEq] at q
    simp only [give_getD (show 8 ≤ ρ.length by omega), stored_eq, f, Nat.reduceEqDiff, if_true, if_false] at ε0 ε2
    have g1 := (dbl_slope_3m4s.correct h2 h3 g ε0 (goes (o.frame c) 1 _)).1
    have g2 := dbl_slope_last_2m1s.correct h2 h3 g1 ε1 (by convert goes (o.frame c) 1 5 using 1; module)
    rw [show (-2 : ℤ) • (-2 : ℤ) • (-2 : ℤ) ^ (2 * 2) • frame c R = frame c ((2 : ℤ) ^ 6 • R) by rw [map_zsmul]; module] at g2
    simp only [q, map_add]
    exact (madd_slope_9m6s.correct h2 h3 g2 ⟨_, _, p.frame c, rfl, rfl⟩ ε2 (s.frame c).1 (s.frame c).2).1
  · have c := mul_ne_zero h2 hF
    refine (if_neg Bool.false_ne_true).mpr (?_ : Ends F ((2 : ℤ) ^ 5 • R) ((ringOps K).play Chain.slope.leave (Ops.give ((ringOps K).plays Chain.slope.twice 2 r) t)))
    have g := (h c).twice h2 h3 (o.frame c) 2
    generalize (ringOps K).plays _ _ _ = ρ at g ⊢
    obtain ⟨l, g⟩ := g
    refine played slopeLeave _ (slope_leave ((give_length t).trans l)) fun _ ⟨_, _, _, Z, ε, q⟩ => ?_
    simp only [read, List.map, List.cons.injEq] at q
    simp only [give_getD (show 8 ≤ ρ.length by omega), Nat.reduceEqDiff, if_false] at ε
    obtain ⟨x, y, p, z0, rfl, rfl⟩ := dbl_slope_last_2m1s.correct h2 h3 g ε (goes (o.frame c) 1 _)
    refine ⟨_, mul_ne_zero h2 z0, by rw [q.2.2.1, q.2.2.2.1, ← pow_succ], ?_⟩
    convert Over.of_frame (P := (2 : ℤ) ^ 5 • R) (Z := Z) c (by convert p.neg using 1; rw [map_zsmul]; module) using 2
    exacts [q.1, by linear_combination q.2.1]

end NistP.SmallBase
