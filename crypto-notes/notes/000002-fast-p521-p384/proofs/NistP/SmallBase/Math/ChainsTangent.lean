import NistP.SmallBase.Math.PartsSeven
import NistP.SmallBase.Math.PartsSevenFirst
import NistP.SmallBase.Math.PartsEight
import NistP.SmallBase.Math.PartsPaired
/-! # The chains that keep the tangent as L, or as U·V − F + N² -/
namespace NistP.SmallBase
open Formulas
variable {K : Type} [Field K] [DecidableEq K]

/-- The parts of a chain whose doubling changes the sign, for a state I, on any curve -/
structure Chain.Tangents (h : Chain) (I : {a b : K} → Pt a b → List K → Prop) : Prop where
  form : h.parts = false ∧ h.selected = false ∧ h.last = h.turns ∧ h.width = h.turns + 1 ∧ h.turns % 2 = 1 ∧ h.fx = 1 ∧ h.fn = 1
  point : ∀ {a b} {R : Pt a b} {r}, I R r → 8 ≤ r.length ∧ Rep.jacN R (r.getD 0 0) (r.getD 1 0) (r.getD 2 0)
  enter : ∀ {a b x y u f} {T : Pt a b}, IsAff T x y → a = -3 * f ^ 2 → I T ((ringOps K).opening h (x, 2 * y) u f)
  twice : ∀ {a b r} {R : Pt a b}, I R r → (2 : ℤ) • R ≠ 0 → I ((-2 : ℤ) • R) ((ringOps K).play h.twice r)
  seam : ∀ {a b r t} {R T : Pt a b}, I R r → (2 : ℤ) • R ≠ 0 → Rep.affN T t.1 t.2 → (-2 : ℤ) • R ≠ T ∧ (-2 : ℤ) • R ≠ -T → I ((-2 : ℤ) • R + T) ((ringOps K).play h.seam (Ops.give r t))
  leave : ∀ {a b r t} {R : Pt a b}, I R r → let g := ((Ops.give r t).getD · 0); read ((ringOps K).play h.leave (Ops.give r t)) [12, 13, 14, 15] = [g 0, -g 1, g 2 ^ 2, g 2 ^ 2 * g 2]

/-- On the curve over F -/
theorem Chain.Tangents.follows {h : Chain} {I} (H : h.Tangents (K := K) I) (b : K) : h.Follows b fun F R r => ∀ c : F ≠ 0, I (frame c R) r := by
  obtain ⟨⟨p, s, l, w, o, fx, fn⟩, point, enter, twice, seam, leave⟩ := H
  have od := (Nat.odd_iff.2 o).neg_pow (2 : ℤ)
  have all {F R r} (c : F ≠ 0) (i : I (frame (b := b) c R) r) (L : Lasts R) (k) : I ((-2 : ℤ) ^ k • frame c R) ((ringOps K).plays h.twice k r) := by
    induction k with
    | zero => simpa [Ops.plays] using i
    | succ k ih => rw [pow_succ' (-2 : ℤ), mul_smul]; exact twice ih (by simpa using goes (L.frame c) 1 k)
  refine ⟨fun {F T U t u} _ ⟨x, y, a, e⟩ _ _ c => ?_, fun {F R T r t} _ i L ⟨x, y, a, e⟩ f _ c => ?_, fun {F R T r t} c i L _ => ?_⟩
  · rw [p, if_neg Bool.false_ne_true, show t = (F ^ 2 * x, 2 * (F ^ 3 * y)) by rw [e]; congr 1 <;> ring]
    exact enter ((frame_isAff_iff c).2 a) (by ring)
  · have e' : frame c ((2 : ℤ) ^ h.width • R) = (-2 : ℤ) • (-2 : ℤ) ^ h.turns • frame c R := by rw [map_zsmul, w, od, pow_succ (2 : ℤ)]; module
    rw [map_add, e', Ops.window, stored_eq, fx, fn]
    exact seam (all c (i c) L _) (by simpa using goes (L.frame c) 1 _) ⟨_, _, (frame_isAff_iff c).2 a, by simp only [e]; push_cast; ring, by simp only [e]; push_cast; ring⟩ (e' ▸ f.frame c)
  · have t' := all c (i c) L h.turns
    obtain ⟨l8, x, y, a, z, eX, eN⟩ := point t'
    have q := leave (t := t) t'
    simp only [read, List.map, List.cons.injEq, give_getD l8, Nat.reduceEqDiff, ite_false] at q
    simp only [s, Ops.closing, Ops.fetch, l, w, Nat.add_sub_cancel, Bool.false_eq_true, Nat.reduceEqDiff, ite_false, show (ringOps K).zero = 0 from rfl, q]
    refine ⟨_, z, by rw [← pow_succ], _, _, isAff_of_scaleEquiv c rfl rfl (x := x) (y := -y) (by convert a.neg using 1; rw [od, map_zsmul]; module), ?_⟩
    rw [eX, eN, Prod.mk.injEq]; constructor <;> field_simp

variable {a b : K} {R T : Pt a b} {r : List K} {t : K × K}

def Sixfold (n : ℕ) {a b : K} (R : Pt a b) (r : List K) : Prop := r.length = n ∧ Rep.jacUVF R (r.getD 0 0) (r.getD 1 0) (r.getD 2 0) (r.getD 3 0) (r.getD 4 0) (r.getD 5 0)
def Fourfold {a b : K} (R : Pt a b) (r : List K) : Prop := r.length = 23 ∧ Rep.jacL R (r.getD 0 0) (r.getD 1 0) (r.getD 2 0) (r.getD 3 0)

theorem sixfold {n X N Z U V F} (l : r.length = n) (q : read r [0, 1, 2, 3, 4, 5] = [X, N, Z, U, V, F]) (h : Rep.jacUVF R X N Z U V F) : Sixfold n R r := by
  simp only [read, List.map, List.cons.injEq] at q
  exact ⟨l, by simpa only [q] using h⟩
theorem fourfold {X N Z L} (l : r.length = 23) (q : read r [0, 1, 2, 3] = [X, N, Z, L]) (h : Rep.jacL R X N Z L) : Fourfold R r := by
  simp only [read, List.map, List.cons.injEq] at q
  exact ⟨l, by simpa only [q] using h⟩

theorem seventh_seam (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) {n} (h : Sixfold n R r) (l : 8 ≤ n) (o : (2 : ℤ) • R ≠ 0) (p : Rep.affN T t.1 t.2) (s : (-2 : ℤ) • R ≠ T ∧ (-2 : ℤ) • R ≠ -T)
    {X N Z U V F X' N' Z' U' V' F'} : let g := ((Ops.give r t).getD · 0); dbl_tangent_uvf_4m3s.prog.eval [g 0, g 1, g 2, g 3, g 4, g 5] = [X, N, Z, U, V, F] →
    madd_tangent_neg_7m4s.prog.eval [X, N, Z, g 6, g 7] = [X', N', Z', U', V', F'] → Rep.jacUVF ((-2 : ℤ) • R + T) X' N' (-Z') U' V' F' := fun ε δ => by
  simp only [give_getD (h.1 ▸ l), Nat.reduceEqDiff, ite_true, ite_false] at ε δ
  obtain ⟨x, y, c, z, e, f, -⟩ := dbl_tangent_uvf_4m3s.correct h2 h3 h.2 ε o
  obtain ⟨x, y, c, z, e, f, g⟩ := madd_tangent_neg_7m4s.correct h2 h3 ⟨x, y, c, z, e, f⟩ p δ s.1 s.2
  exact ⟨x, -y, c.neg.congr (by abel), neg_ne_zero.2 z, by linear_combination e, by linear_combination f, by linear_combination g⟩

theorem four_seam (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (h : Fourfold R r) (o : (2 : ℤ) • R ≠ 0) (p : Rep.affN T t.1 t.2) (s : (-2 : ℤ) • R ≠ T ∧ (-2 : ℤ) • R ≠ -T)
    {X N Z L X' N' Z' L'} : let g := ((Ops.give r t).getD · 0); dbl_tangent_4m4s.prog.eval [g 0, g 1, g 2, g 3] = [X, N, Z, L] →
    madd_tangent_10m3s.prog.eval [X, N, Z, g 6, g 7] = [X', N', Z', L'] → Rep.jacL ((-2 : ℤ) • R + T) X' N' Z' L' := fun ε δ => by
  simp only [give_getD (h.1 ▸ by decide : 8 ≤ r.length), Nat.reduceEqDiff, ite_true, ite_false] at ε δ
  obtain ⟨x, y, c, z, e, f, -⟩ := dbl_tangent_4m4s.correct h2 h3 h.2 ε o
  exact madd_tangent_10m3s.correct h2 h3 ⟨x, y, c, z, e, f⟩ p δ s.1 s.2

theorem seven_tangents (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : Chain.seven.Tangents (Sixfold (K := K) 25) where
  form := by decide
  point := fun ⟨l, x, y, p, z, e, f, _⟩ => ⟨by omega, x, y, p, z, e, f⟩
  enter {_ _ x y u f _} p e := played sevenEnter (Sixfold _ _) (seven_enter rfl) fun _ ⟨l, q⟩ => sixfold l q (by
    simp only [opening_getD .seven (by decide) (x, 2 * y) u f, show Chain.seven.fx = 1 ∧ Chain.seven.fn = 1 from ⟨rfl, rfl⟩, Int.cast_one, one_mul]
    exact ⟨_, _, p, one_ne_zero, by ring, by ring, by rw [e]; ring⟩)
  twice h o := played sevenTwice (Sixfold _ _) (seven_twice h.1) fun _ ⟨l, _, _, _, _, _, _, ε, q⟩ => sixfold l q (dbl_tangent_uvf_4m3s.correct h2 h3 h.2 ε o)
  seam h o p s := played sevenSeam (Sixfold _ _) (seven_seam ((give_length _).trans h.1)) fun _ ⟨l, _, _, _, _, _, _, _, _, _, _, _, _, ε, δ, q⟩ => sixfold l q (seventh_seam h2 h3 h (by decide) o p s ε δ)
  leave h := (seven_leave ((give_length _).trans h.1)).2

theorem paired_tangents (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : Chain.paired.Tangents (Sixfold (K := K) 39) where
  form := by decide
  point := fun ⟨l, x, y, p, z, e, f, _⟩ => ⟨by omega, x, y, p, z, e, f⟩
  enter {_ _ x y u f _} p e := played pairedEnter (Sixfold _ _) (paired_enter rfl) fun _ ⟨l, q⟩ => sixfold l q (by
    simp only [opening_getD .paired (by decide) (x, 2 * y) u f, show Chain.paired.fx = 1 ∧ Chain.paired.fn = 1 from ⟨rfl, rfl⟩, Int.cast_one, one_mul]
    exact ⟨_, _, p, one_ne_zero, by ring, by ring, by rw [e]; ring⟩)
  twice h o := played pairedTwice (Sixfold _ _) (paired_twice h.1) fun _ ⟨l, _, _, _, _, _, _, ε, q⟩ => sixfold l q (dbl_tangent_uvf_4m3s.correct h2 h3 h.2 ε o)
  seam h o p s := played pairedSeam (Sixfold _ _) (paired_seam ((give_length _).trans h.1)) fun _ ⟨l, _, _, _, _, _, _, _, _, _, _, _, _, ε, δ, q⟩ => sixfold l q (seventh_seam h2 h3 h (by decide) o p s ε δ)
  leave h := (paired_leave ((give_length _).trans h.1)).2

theorem sevenFirst_tangents (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : Chain.sevenFirst.Tangents (Fourfold (K := K)) where
  form := by decide
  point := fun ⟨l, x, y, p, z, e, f, _⟩ => ⟨by omega, x, y, p, z, e, f⟩
  enter {_ _ x y u f _} p e := played sevenFirstEnter (Fourfold _) (sevenFirst_enter rfl) fun _ ⟨l, q⟩ => fourfold l q (by
    simp only [opening_getD .sevenFirst (by decide) (x, 2 * y) u f, show Chain.sevenFirst.fx = 1 ∧ Chain.sevenFirst.fn = 1 from ⟨rfl, rfl⟩, Int.cast_one, one_mul]
    exact ⟨_, _, p, one_ne_zero, by ring, by ring, by rw [e]; ring⟩)
  twice h o := played sevenFirstTwice (Fourfold _) (sevenFirst_twice h.1) fun _ ⟨l, _, _, _, _, ε, q⟩ => fourfold l q (dbl_tangent_4m3s.correct h2 h3 h.2 ε o)
  seam h o p s := played sevenFirstSeam (Fourfold _) (sevenFirst_seam ((give_length _).trans h.1)) fun _ ⟨l, _, _, _, _, _, _, _, _, ε, δ, q⟩ => fourfold l q (four_seam h2 h3 h o p s ε δ)
  leave h := (sevenFirst_leave ((give_length _).trans h.1)).2

theorem eight_tangents (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) : Chain.eight.Tangents (Fourfold (K := K)) where
  form := by decide
  point := fun ⟨l, x, y, p, z, e, f, _⟩ => ⟨by omega, x, y, p, z, e, f⟩
  enter {_ _ x y u f _} p e := played eightEnter (Fourfold _) (eight_enter rfl) fun _ ⟨l, q⟩ => fourfold l q (by
    simp only [opening_getD .eight (by decide) (x, 2 * y) u f, show Chain.eight.fx = 1 ∧ Chain.eight.fn = 1 from ⟨rfl, rfl⟩, Int.cast_one, one_mul]
    exact ⟨_, _, p, one_ne_zero, by ring, by ring, by rw [e]; ring⟩)
  twice h o := played eightTwice (Fourfold _) (eight_twice h.1) fun _ ⟨l, _, _, _, _, ε, q⟩ => fourfold l q (dbl_tangent_4m4s.correct h2 h3 h.2 ε o)
  seam h o p s := played eightSeam (Fourfold _) (eight_seam ((give_length _).trans h.1)) fun _ ⟨l, _, _, _, _, _, _, _, _, ε, δ, q⟩ => fourfold l q (four_seam h2 h3 h o p s ε δ)
  leave h := (eight_leave ((give_length _).trans h.1)).2

/-- STATUS: the chains SEVEN, SEVEN_FIRST, EIGHT and PAIRED double and add as they should. -/
theorem tangents_sound : Chain.seven.Sound ∧ Chain.sevenFirst.Sound ∧ Chain.eight.Sound ∧ Chain.paired.Sound :=
  ⟨fun _ _ _ b h k => ⟨_, (seven_tangents h k).follows b⟩, fun _ _ _ b h k => ⟨_, (sevenFirst_tangents h k).follows b⟩,
    fun _ _ _ b h k => ⟨_, (eight_tangents h k).follows b⟩, fun _ _ _ b h k => ⟨_, (paired_tangents h k).follows b⟩⟩

end NistP.SmallBase
