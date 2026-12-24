import NistP.SmallBase.Math.PartsRounds
/-! # The chain that takes a window in thirteen rounds of four products -/
namespace NistP.SmallBase
open Formulas
variable {K : Type} [Field K] [DecidableEq K] {a b : K}

def Rounded (R : Pt a b) (r : List K) : Prop := r.length = 48 ∧ Rep.jacL R (r.getD 0 0) (r.getD 1 0) (r.getD 2 0) (r.getD 3 0)

/-- STATUS: the chain ROUNDS doubles and adds as it should, on the curve over 2F. -/
theorem Chain.rounds_sound : Chain.rounds.Sound := fun K _ _ b h2 h3 => by
  have f : ((Chain.rounds.fx : K) = 4 ∧ (Chain.rounds.fn : K) = 4) := ⟨by simp [Chain.rounds], by simp [Chain.rounds]⟩
  refine ⟨fun F R r => ∀ c : 2 * F ≠ 0, Rounded (frame c R) r, fun {F T U t u} _ p _ _ c => ?_, fun {F R T r t} _ h o p s _ c => ?_, fun {F R T r t} hF h o _ => ?_⟩
  · refine played roundsEnter (Rounded (frame c T)) (rounds_enter rfl) fun _ ⟨l, q⟩ => ⟨l, _, _, p.frame c, ?_⟩
    simp only [read, List.map, List.cons.injEq, opening_getD .rounds (by decide) t u (F ^ 2), f] at q
    simp only [q]
    refine ⟨one_ne_zero, ?_, ?_, ?_⟩ <;> ring
  · obtain ⟨l, g⟩ := h c
    rw [show (2 : ℤ) ^ Chain.rounds.width = 16 by decide] at s ⊢
    show Rounded _ ((ringOps K).play Chain.rounds.seam (Ops.give r _))
    refine played roundsSeam (Rounded _) (rounds_seam ((give_length _).trans l)) fun _ ⟨l', _, _, _, _, ε, q⟩ => ⟨l', ?_⟩
    simp only [read, List.map, List.cons.injEq] at q
    simp only [give_getD (show 8 ≤ r.length by omega), stored_eq, f, Nat.reduceEqDiff, ite_true, ite_false] at ε
    have s := s.frame c
    simp only [q, map_add, map_zsmul] at s ⊢
    exact win16_add_13r4_sq6.correct h2 h3 g ⟨_, _, p.frame c, rfl, rfl⟩ ε (by simpa using o.frame c 4) s.1 s.2
  · have c := mul_ne_zero h2 hF
    obtain ⟨l, g⟩ := h c
    refine (if_neg Bool.false_ne_true).mpr (?_ : Ends F ((2 : ℤ) ^ 3 • R) ((ringOps K).play Chain.rounds.leave (Ops.give ((ringOps K).plays Chain.rounds.twice 0 r) t)))
    rw [Ops.plays]
    refine played roundsLeave _ (rounds_leave ((give_length t).trans l)) fun _ ⟨_, _, _, _, _, _, _, _, _, _, _, Z, _, ε0, ε1, ε2, q⟩ => ?_
    simp only [read, List.map, List.cons.injEq] at q
    simp only [give_getD (show 8 ≤ r.length by omega), Nat.reduceEqDiff, ite_false] at ε0
    have g1 := dbl_tangent_4m4s.correct h2 h3 g ε0 (by simpa using o.frame c 1)
    have g2 := dbl_tangent_4m4s.correct h2 h3 g1 ε1 (by simpa using goes (o.frame c) 1 1)
    obtain ⟨x, y, p, z0, rfl, rfl, -⟩ := dbl_tangent_4m4s.correct h2 h3 g2 ε2 (by convert goes (o.frame c) 1 2 using 1; module)
    refine ⟨_, mul_ne_zero h2 z0, by rw [q.2.2.1, q.2.2.2.1, ← pow_succ], ?_⟩
    convert Over.of_frame (P := (2 : ℤ) ^ 3 • R) (Z := Z) c (by convert p.neg using 1; rw [map_zsmul]; module) using 2
    exacts [q.1, by linear_combination q.2.1]

end NistP.SmallBase
