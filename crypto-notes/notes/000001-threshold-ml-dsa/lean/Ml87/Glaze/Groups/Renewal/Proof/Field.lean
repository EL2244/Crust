import Ml87.Glaze.Groups.Renewal.Statement.Tie
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.Tactic.NormNum.Prime
/-! # The ring of the test is a field -/
namespace Glaze.Game.Joined.Renewal
open Polynomial

instance primeP : Fact (Nat.Prime 1048573) := ⟨by norm_num⟩

/-! Polynomials as lists of numbers, lowest first. -/
def addL : List ℕ → List ℕ → List ℕ
  | a :: s, b :: t => (a + b) % 1048573 :: addL s t
  | [], t => t
  | s, [] => s
def mulL (a b : List ℕ) : List ℕ := a.foldr (fun c acc => addL (b.map (c * ·)) (0 :: acc)) []
def mulR (a b : List ℕ) : List ℕ := let l := mulL a b; addL (l.take 11) (mulL [1048566, 1048572] (l.drop 11))
def powR : ℕ → List ℕ → ℕ → List ℕ
  | 0, _, _ => [1]
  | f + 1, b, e => if e = 0 then [1] else if e % 2 = 1 then mulR b (powR f (mulR b b) (e / 2)) else powR f (mulR b b) (e / 2)

section
variable {R : Type} [CommRing R] (x : R)
def ev (l : List ℕ) : R := l.foldr (fun a b => a + x * b) 0
@[simp] theorem ev_nil : ev x [] = 0 := rfl
@[simp] theorem ev_cons (a : ℕ) (l : List ℕ) : ev x (a :: l) = a + x * ev x l := rfl
theorem ev_split (n : ℕ) (l : List ℕ) : ev x l = ev x (l.take n) + x ^ n * ev x (l.drop n) := by
  induction n generalizing l with
  | zero => simp
  | succ n ih => cases l with
    | nil => simp
    | cons a l => simp only [List.take_succ_cons, List.drop_succ_cons, ev_cons]; rw [ih l]; ring
theorem ev_map (c : ℕ) (l : List ℕ) : ev x (l.map (c * ·)) = c * ev x l := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, ev_cons, ih]; push_cast; ring
variable {x} (hp : ((1048573 : ℕ) : R) = 0)
include hp
theorem ev_add (a b : List ℕ) : ev x (addL a b) = ev x a + ev x b := by
  fun_induction addL a b with
  | case1 a s b t ih =>
    have : (((a + b) % 1048573 : ℕ) : R) = a + b := by
      conv_rhs => rw [← Nat.cast_add, ← Nat.mod_add_div (a + b) 1048573, Nat.cast_add, Nat.cast_mul, hp, zero_mul, add_zero]
    simp only [ev_cons, ih, this]; ring
  | case2 => simp
  | case3 => simp
theorem ev_mul (a b : List ℕ) : ev x (mulL a b) = ev x a * ev x b := by
  induction a with
  | nil => simp [mulL]
  | cons c a ih => rw [mulL, List.foldr_cons, ev_add hp, ev_map, ← mulL, ev_cons, ih, ev_cons]; push_cast; ring
variable (hx : x ^ 11 + x + 7 = 0)
include hx
theorem ev_mulR (a b : List ℕ) : ev x (mulR a b) = ev x a * ev x b := by
  have e : ev x [1048566, 1048572] = x ^ 11 := by
    simp only [ev_cons, ev_nil]
    push_cast at hp ⊢
    linear_combination (1 + x) * hp - hx
  rw [mulR, ev_add hp, ev_mul hp, e, ← ev_split, ev_mul hp]
theorem ev_pow (f : ℕ) (b : List ℕ) (e : ℕ) (he : e < 2 ^ f) : ev x (powR f b e) = ev x b ^ e := by
  induction f generalizing b e with
  | zero => obtain rfl : e = 0 := by omega
            simp [powR]
  | succ f ih =>
    have h := ih (mulR b b) (e / 2) (by omega)
    rw [ev_mulR hp hx, ← sq, ← pow_mul] at h
    rw [powR]
    split_ifs with z o
    · simp [z]
    · rw [ev_mulR hp hx, h, ← pow_succ']; congr 1; omega
    · rw [h]; congr 1; omega
/-- Each root is fixed by the eleventh power of the Frobenius map, and not by the first. -/
theorem root_pow : x ^ 1048573 ^ 11 = x := by
  have h := ev_pow hp hx 220 [0, 1] (1048573 ^ 11) (by norm_num)
  rw [show powR 220 [0, 1] (1048573 ^ 11) = [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0] by decide +kernel] at h
  simpa using h.symm
theorem root_moves (h : x ^ 1048573 = x) : (1 : R) = 0 := by
  have a := ev_pow hp hx 20 [0, 1] 1048573 (by norm_num)
  have b := ev_mulR hp hx [979680, 327833, 808758, 925367, 768663, 714163, 340510, 484373, 827945, 231627, 223212] (addL (powR 20 [0, 1] 1048573) [0, 1048572])
  rw [show mulR [979680, 327833, 808758, 925367, 768663, 714163, 340510, 484373, 827945, 231627, 223212] (addL (powR 20 [0, 1] 1048573) [0, 1048572]) =
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] by decide +kernel, ev_add hp, a] at b
  have z : ev x [0, 1] ^ 1048573 + ev x [0, 1048572] = 0 := by
    simp only [ev_cons, ev_nil, Nat.cast_zero, Nat.cast_one, mul_zero, add_zero, zero_add, mul_one, h]
    push_cast at hp ⊢
    linear_combination x * hp
  rw [z, mul_zero] at b
  simpa using b
end

theorem monic_modulus : (X ^ 11 + X + 7 : Fp[X]).Monic := by monicity!
theorem degree_modulus : (X ^ 11 + X + 7 : Fp[X]).natDegree = 11 := by compute_degree!

theorem irreducible_modulus : Irreducible (X ^ 11 + X + 7 : Fp[X]) := by
  set f : Fp[X] := X ^ 11 + X + 7 with hf
  have f0 : f ≠ 0 := monic_modulus.ne_zero
  have unit : ¬IsUnit f := fun h => by have := natDegree_eq_zero_of_isUnit h; rw [degree_modulus] at this; omega
  obtain ⟨g, hg, dvd⟩ := WfDvdMonoid.exists_irreducible_factor unit f0
  have hx : AdjoinRoot.root f ^ 11 + AdjoinRoot.root f + 7 = 0 := by
    have := AdjoinRoot.eval₂_root f
    simpa [hf, eval₂_add, eval₂_pow] using this
  have hp : ((1048573 : ℕ) : AdjoinRoot f) = 0 := by rw [← map_natCast (AdjoinRoot.of f), ZMod.natCast_self, map_zero]
  have all : f ∣ X ^ (Nat.card Fp) ^ 11 - X := by
    rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, Nat.card_zmod, root_pow hp hx, sub_self]
  rcases (Nat.dvd_prime (by norm_num)).1 (hg.natDegree_dvd_of_dvd_X_pow_card_pow_sub_X (dvd.trans all)) with one | whole
  · obtain ⟨a, ha⟩ := exists_root_of_degree_eq_one ((degree_eq_iff_natDegree_eq hg.ne_zero).2 one)
    have root : a ^ 11 + a + 7 = 0 := by simpa [hf] using ha.dvd dvd
    exact absurd (root_moves (ZMod.natCast_self _) root (ZMod.pow_card a)) one_ne_zero
  · exact (associated_of_dvd_of_natDegree_le dvd f0 (by rw [degree_modulus, whole])).irreducible hg

instance : Fact (Irreducible (X ^ 11 + X + 7 : Fp[X])) := ⟨irreducible_modulus⟩

theorem card_ext : Nat.card Ext = 1048573 ^ 11 := by
  rw [Nat.card_congr (AdjoinRoot.powerBasis' monic_modulus).basis.equivFun.toEquiv, Nat.card_fun, Nat.card_eq_fintype_card (α := Fin _),
    Fintype.card_fin, Nat.card_zmod]
  exact congrArg _ degree_modulus

theorem extField : ExtField := ⟨Field.toIsField Ext, card_ext⟩

theorem figures : Figures := by
  have key : ∀ (c : ℕ) (a b : ℕ) (r : ℝ), 0 < b → r * b = a → (2 * c) ^ b * 2 ^ a < (1048573 ^ 11) ^ b → (2 * c / 1048573 ^ 11 : ℝ) < 2 ^ (-r) := fun c a b r hb e h => by
    refine lt_of_pow_lt_pow_left₀ b (by positivity) ?_
    rw [← Real.rpow_natCast (2 ^ (-r)), ← Real.rpow_mul (by norm_num), neg_mul, e, Real.rpow_neg (by norm_num), Real.rpow_natCast, div_pow,
      div_lt_iff₀ (by positivity), ← div_eq_inv_mul, lt_div_iff₀ (by positivity)]
    exact_mod_cast h
  exact ⟨key _ 994 5 198.8 (by norm_num) (by norm_num) (by decide +kernel), key _ 389 2 194.5 (by norm_num) (by norm_num) (by decide +kernel)⟩

end Glaze.Game.Joined.Renewal
