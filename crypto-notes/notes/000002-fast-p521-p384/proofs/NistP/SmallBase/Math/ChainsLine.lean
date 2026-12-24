import NistP.SmallBase.Math.PartsTripled
import NistP.SmallBase.Math.PartsSplit
/-! # The chains that keep the last line -/
namespace NistP.SmallBase
open Formulas
variable {K : Type} [Field K] [DecidableEq K] {a b F : K} {r : List K}

/-- On the curve over F -/
theorem Over.framed {P : Pt (-3 : K) b} {t} (h : Over F P t) (c : F ≠ 0) : ∃ y, IsAff (NistP.frame c P) t.1 y ∧ t.2 = 2 * y := by
  obtain ⟨x, y, p, rfl⟩ := h
  exact ⟨F ^ 3 * y, by simpa [mul_comm] using (frame_isAff_iff c).2 p, by ring⟩
theorem unframed {P : Pt (-3 : K) b} (c : F ≠ 0) {x y} (h : IsAff (frame c P) x y) : ∃ u v, IsAff P u v ∧ x = u * F ^ 2 ∧ y = v * F ^ 3 :=
  ⟨_, _, isAff_of_scaleEquiv c rfl rfl h, by field_simp, by field_simp⟩

def Tripled (R : Pt a b) (r : List K) : Prop := r.length = 43 ∧ Rep.jacLine3 R (r.getD 0 0) (r.getD 1 0) (r.getD 2 0) (r.getD 3 0) (r.getD 4 0) (r.getD 5 0)
def Lined (R : Pt a b) (r : List K) : Prop := r.length = 43 ∧ Rep.jacLineP R (r.getD 0 0) (r.getD 1 0) (r.getD 2 0) (r.getD 3 0) (r.getD 4 0) (r.getD 5 0)

section
variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {R : Pt a b} (o : ∀ i, (2 : ℤ) ^ i • R ≠ 0)
include h2 h3 o

theorem Tripled.twice (h : Tripled R r) : ∀ k, Tripled ((-2 : ℤ) ^ k • R) ((ringOps K).plays Chain.tripled.twice k r)
  | 0 => by simpa [Ops.plays] using h
  | k + 1 => by
    have ih := h.twice k
    refine played tripledTwice (Tripled _) (tripled_twice ih.1) fun _ ⟨l, _, _, _, _, _, ε, e⟩ => ⟨l, ?_⟩
    simp only [read, List.map, List.cons.injEq] at e
    simp only [e]
    convert dbl_line3_5m3s.correct h2 h3 ih.2 ε (by simpa using goes o 1 k) using 1; module

theorem Lined.twice (h : Lined R r) : ∀ k, Lined ((-2 : ℤ) ^ k • R) ((ringOps K).plays Chain.split.twice k r)
  | 0 => by simpa [Ops.plays] using h
  | k + 1 => by
    have ih := h.twice k
    refine played splitTwice (Lined _) (split_twice ih.1) fun _ ⟨l, _, _, _, _, _, ε, e⟩ => ⟨l, ?_⟩
    simp only [read, List.map, List.cons.injEq] at e
    simp only [e]
    convert dbl_line_neg_5m3s.correct h2 h3 ih.2 ε (by simpa using goes o 1 k) using 1; module
end

theorem Chain.tripled_sound : Chain.tripled.Sound := fun K _ _ b h2 h3 => by
  have f : ((Chain.tripled.fx : K) = 3 ∧ (Chain.tripled.fn : K) = 9) := ⟨by simp [Chain.tripled], by simp [Chain.tripled]⟩
  refine ⟨fun F R r => ∀ c : F ≠ 0, Tripled (frame c R) r, fun {F T U t u} _ p _ _ c => ?_, fun {F R T r t} _ h o p s _ c => ?_, fun {F R T r t} c h o _ => ?_⟩
  · obtain ⟨y, p, e⟩ := p.framed c
    refine played tripledEnter (Tripled (frame c T)) (tripled_enter rfl) fun _ ⟨l, q⟩ => ⟨l, _, _, p, ?_⟩
    simp only [read, List.map, List.cons.injEq, opening_getD .tripled (by decide) t u (F ^ 2), f, e] at q
    simp only [q]
    refine ⟨h3, ?_, ?_, ?_⟩ <;> ring
  · obtain ⟨y, p, e⟩ := p.framed c
    show Tripled _ ((ringOps K).play Chain.tripled.seam (Ops.give ((ringOps K).plays Chain.tripled.twice 9 r) _))
    have g := (h c).twice h2 h3 (o.frame c) 9
    generalize (ringOps K).plays _ _ _ = ρ at g ⊢
    obtain ⟨l, g⟩ := g
    refine played tripledSeam (Tripled _) (tripled_seam ((give_length _).trans l)) fun _ ⟨l', _, _, _, _, _, _, _, _, _, _, _, ε0, ε1, q⟩ => ⟨l', ?_⟩
    simp only [read, List.map, List.cons.injEq] at q
    simp only [give_getD (show 8 ≤ ρ.length by omega), stored_eq, f, Nat.reduceEqDiff, if_true, if_false] at ε0 ε1
    obtain ⟨x1, y1, p1, z1, e1, e2, -⟩ := dbl_line3_5m3s.correct h2 h3 g ε0 (by simpa using goes (o.frame c) 1 9)
    rw [show (-2 : ℤ) • (-2 : ℤ) ^ 9 • frame c R = frame c ((2 : ℤ) ^ 10 • R) by rw [map_zsmul]; module] at p1
    obtain ⟨x2, y2, p2, z2, e3, e4, e5⟩ := madd_line_tripled_8m3s.correct h2 h3 ⟨_, _, p1, z1, e1, e2⟩ ⟨_, _, p, rfl, by rw [e]; ring⟩ ε1 (s.frame c).1 (s.frame c).2
    simp only [q, map_add, show Chain.tripled.width = 10 from rfl]
    exact ⟨x2, -y2, by convert p2.neg using 1; module, neg_ne_zero.2 z2, by linear_combination e3, by linear_combination e4, by linear_combination e5⟩
  · refine (if_neg Bool.false_ne_true).mpr (?_ : Ends F ((2 : ℤ) ^ 9 • R) ((ringOps K).play Chain.tripled.leave (Ops.give ((ringOps K).plays Chain.tripled.twice 9 r) t)))
    have g := (h c).twice h2 h3 (o.frame c) 9
    generalize (ringOps K).plays _ _ _ = ρ at g ⊢
    obtain ⟨l, x, y, p, z0, e1, e2, -⟩ := g
    refine played tripledLeave _ (tripled_leave ((give_length t).trans l)) fun _ ⟨_, q⟩ => ?_
    simp only [read, List.map, List.cons.injEq, give_getD (show 8 ≤ ρ.length by omega), Nat.reduceEqDiff, if_false] at q
    obtain ⟨u, v, w, eu, ev⟩ := unframed (P := (2 : ℤ) ^ 9 • R) c (by convert p.neg using 1; rw [map_zsmul]; module)
    refine ⟨_, mul_ne_zero h3 z0, by rw [q.2.2.1, q.2.2.2.1, ← pow_succ], u, v, w, Prod.ext ?_ ?_⟩
    · simp only [q.1, e1, eu]; ring
    · simp only [q.2.1, e2]; linear_combination 54 * ρ.getD 2 0 ^ 3 * ev

theorem Chain.split_sound : Chain.split.Sound := fun K _ _ b h2 h3 => by
  have f : ((Chain.split.fx : K) = 1 ∧ (Chain.split.fn : K) = 1) := ⟨by simp [Chain.split], by simp [Chain.split]⟩
  refine ⟨fun F R r => ∀ c : F ≠ 0, Lined (frame c R) r, fun {F T U t u} _ p _ _ c => ?_, fun {F R T r t} _ h o p s _ c => ?_, fun {F R T r t} c h o p => ?_⟩
  · obtain ⟨y, p, e⟩ := p.framed c
    refine played splitEnter (Lined (frame c T)) (split_enter rfl) fun _ ⟨l, q⟩ => ⟨l, _, _, p, ?_⟩
    simp only [read, List.map, List.cons.injEq, opening_getD .split (by decide) t u (F ^ 2), f, e] at q
    simp only [q]
    refine ⟨one_ne_zero, ?_, ?_, ?_⟩ <;> ring
  · obtain ⟨y, p, e⟩ := p.framed c
    show Lined _ ((ringOps K).play Chain.split.seam (Ops.give ((ringOps K).plays Chain.split.twice 3 r) _))
    have g := (h c).twice h2 h3 (o.frame c) 3
    generalize (ringOps K).plays _ _ _ = ρ at g ⊢
    obtain ⟨l, g⟩ := g
    refine played splitSeam (Lined _) (split_seam ((give_length _).trans l)) fun _ ⟨l', _, _, _, _, _, _, _, _, _, _, _, ε0, ε1, q⟩ => ⟨l', ?_⟩
    simp only [read, List.map, List.cons.injEq] at q
    simp only [give_getD (show 8 ≤ ρ.length by omega), stored_eq, f, one_mul, Nat.reduceEqDiff, if_true, if_false] at ε0 ε1
    obtain ⟨x1, y1, p1, z1, e1, e2, -⟩ := dbl_line_neg_5m3s.correct h2 h3 g ε0 (by simpa using goes (o.frame c) 1 3)
    rw [show (-2 : ℤ) • (-2 : ℤ) ^ 3 • frame c R = frame c ((2 : ℤ) ^ 4 • R) by rw [map_zsmul]; module] at p1
    obtain ⟨x2, y2, p2, z2, e3, e4, e5⟩ := madd_line_neg_8m3s.correct h2 h3 ⟨_, _, p1, z1, e1, e2⟩ ⟨_, _, p, rfl, e⟩ ε1 (s.frame c).1 (s.frame c).2
    simp only [q, map_add, show Chain.split.width = 4 from rfl]
    exact ⟨x2, -y2, by convert p2.neg using 1; module, neg_ne_zero.2 z2, by linear_combination e3, by linear_combination e4, by linear_combination e5⟩
  · obtain ⟨y, p, e⟩ := p.framed c
    let Q (o : List K) := (Fine ((2 : ℤ) ^ 4 • R) T → Across F ((2 : ℤ) ^ 4 • R + T) (o.getD 12 0, o.getD 13 0)) ∧ Across F ((2 : ℤ) ^ 5 • R) (o.getD 14 0, o.getD 15 0)
    refine (if_pos rfl).mpr (?_ : Q ((ringOps K).play Chain.split.leave (Ops.give ((ringOps K).plays Chain.split.twice 4 r) t)))
    have g := (h c).twice h2 h3 (o.frame c) 4
    generalize (ringOps K).plays _ _ _ = ρ at g ⊢
    obtain ⟨l, g⟩ := g
    refine played splitLeave Q (split_leave ((give_length t).trans l)) fun _ ⟨_, _, _, _, _, _, _, _, _, _, _, _, ε0, ε1, q⟩ => ?_
    simp only [read, List.map, List.cons.injEq] at q
    simp only [give_getD (show 8 ≤ ρ.length by omega), Nat.reduceEqDiff, if_true, if_false] at ε0 ε1
    have back {P : Pt (-3 : K) b} {x y Z X} (p : IsAff (frame c P) x y) (z : Z ≠ 0) (e : X = x * Z ^ 2) : Across F P (X, Z ^ 2) :=
      let ⟨u, v, p, eu, _⟩ := unframed c p; ⟨u, v, Z, p, z, by rw [e, eu, mul_pow, mul_assoc]⟩
    simp only [Q, q]
    refine ⟨fun s => ?_, ?_⟩
    · obtain ⟨x1, y1, p1, z1, e1, e2, -⟩ := g
      rw [show (-2 : ℤ) ^ 4 • frame c R = frame c ((2 : ℤ) ^ 4 • R) by rw [map_zsmul]; module] at p1
      obtain ⟨x2, y2, p2, z2, e3, -⟩ := madd_line_neg_8m3s.correct h2 h3 ⟨_, _, p1, z1, e1, e2⟩ ⟨_, _, p, rfl, e⟩ ε1 (s.frame c).1 (s.frame c).2
      exact back (by convert p2.neg using 1; rw [map_add]; module) z2 e3
    · obtain ⟨x1, y1, p1, z1, e1, -⟩ := dbl_line_neg_5m3s.correct h2 h3 g ε0 (by simpa using goes (o.frame c) 1 4)
      exact back (by convert p1.neg using 1; rw [map_zsmul]; module) z1 e1

end NistP.SmallBase
