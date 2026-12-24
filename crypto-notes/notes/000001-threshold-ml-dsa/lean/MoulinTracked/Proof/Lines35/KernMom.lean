import MoulinTracked.Proof.Lines35.KernMean
import MoulinTracked.Proof.Lines35.KernNum

open Finset
open scoped Classical Nat

namespace MoulinTracked.Proof.Lines35.Kern

open Moulin.Proof.Renyi MoulinTracked.Proof.Signs MoulinTracked.Proof.Signs35 MoulinTracked.Proof.Signs35.Names MoulinTracked.Proof.Lines35.High

def r22 (V W R : ℝ) : ℝ := V * V + 2 * (R * R) - 2 * W
def r31 (V R R4 : ℝ) : ℝ := 3 * V * R - 2 * R4
def r33 (V W R R4 R6 : ℝ) : ℝ := 9 * (V * V) * R + 6 * (R * R * R) - 12 * V * R4 - 18 * R * W + 16 * R6

def cl (c0 c1 c2 c3 c4 c5 c6 c7 u v V W R R4 R6 : ℝ) : ℝ :=
  c0 + c1 * (u * v + R) + c2 * (u ^ 2 * v ^ 2 + V * (u ^ 2 + v ^ 2) + 4 * u * v * R + r22 V W R) + c3 * (u ^ 2 + V) +
    c4 * (v ^ 2 + V) + c5 * (u ^ 3 * v ^ 3 + 3 * V * (u * v ^ 3 + u ^ 3 * v) + 9 * u ^ 2 * v ^ 2 * R + 9 * u * v * r22 V W R +
      3 * (u ^ 2 + v ^ 2) * r31 V R R4 + r33 V W R R4 R6) + c6 * (u ^ 3 * v + 3 * u * v * V + 3 * u ^ 2 * R + r31 V R R4) +
    c7 * (u * v ^ 3 + 3 * u * v * V + 3 * v ^ 2 * R + r31 V R R4)

def ps (j : ℕ) (l : List ℕ) : ℝ := (l.map fun w : ℕ => (w : ℝ) ^ j).sum

section
variable (c0 c1 c2 c3 c4 c5 c6 c7 : ℝ)

lemma cl_in (l : List ℕ) (p : ℝ) (y : ℤ) : sg l (fun q => cl c0 c1 c2 c3 c4 c5 c6 c7 (p + q) (p - q) 0 0 0 0 0) y =
    2 ^ l.length * cl c0 c1 c2 c3 c4 c5 c6 c7 (p + y) (p - y) (ps 2 l) (ps 4 l) (-ps 2 l) (-ps 4 l) (-ps 6 l) := by
  induction l generalizing y with
  | nil => simp [sg, ps]
  | cons w l ih =>
    rw [sg, ih, ih]
    simp only [ps, List.map_cons, List.sum_cons, List.length_cons, cl, r22, r31, r33]
    push_cast
    ring

lemma cl_out (l : List ℕ) (x : ℤ) (y V W R R4 R6 : ℝ) :
    sg l (fun p => cl c0 c1 c2 c3 c4 c5 c6 c7 (p + y) (p - y) V W R R4 R6) x = 2 ^ l.length *
      cl c0 c1 c2 c3 c4 c5 c6 c7 (x + y) (x - y) (V + ps 2 l) (W + ps 4 l) (R + ps 2 l) (R4 + ps 4 l) (R6 + ps 6 l) := by
  induction l generalizing x with
  | nil => simp [sg, ps]
  | cons w l ih =>
    rw [sg, ih, ih]
    simp only [ps, List.map_cons, List.sum_cons, List.length_cons, cl, r22, r31, r33]
    push_cast
    ring

lemma cl_off (l l' : List ℕ) (hV : ps 2 l + ps 2 l' = 5981) :
    ∑ e : Bool × Bool, sg2 l l' (fun p q => cl c0 c1 c2 c3 c4 c5 c6 c7 (p + q) (p - q) 0 0 0 0 0) (off 21 e true) (off 21 e false) =
      2 ^ (l.length + l'.length) * 4 * (c0 + c1 * (ps 2 l - ps 2 l') + c2 * r22 6422 (ps 4 l + ps 4 l') (ps 2 l - ps 2 l') +
        (c3 + c4) * 6422 + c5 * r33 6422 (ps 4 l + ps 4 l') (ps 2 l - ps 2 l') (ps 4 l - ps 4 l') (ps 6 l - ps 6 l') +
        (c6 + c7) * r31 6422 (ps 2 l - ps 2 l') (ps 4 l - ps 4 l')) := by
  have e : ∀ (c : ℝ) (l : List ℕ) (g : ℤ → ℝ) x, sg l (fun y => c * g y) x = c * sg l g x := fun c l g x =>
    sg_map (AddMonoidHom.mulLeft c) l g x
  simp only [sg2, cl_in, e, cl_out]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, off, add_comm (ps 2 l'), hV]
  simp only [cl, r22, r31, r33]
  norm_num
  ring

end

lemma hh (u v : ℝ) : h 1 u * h 1 v = u * v ∧ h 2 u * h 2 v = (u ^ 2 - 1) * (v ^ 2 - 1) / 2 ∧
    h 3 u * h 3 v = (u ^ 3 - 3 * u) * (v ^ 3 - 3 * v) / 6 := by
  have e : ∀ k, h k u * h k v = He k u * He k v / (k ! : ℝ) := fun k => by
    rw [h, h, div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have e0 : ∀ x, He 0 x = 1 := fun x => by simp [He]
  have e1 : ∀ x, He 1 x = x := fun x => by simp [He]
  have e2 : ∀ x, He 2 x = x ^ 2 - 1 := fun x => by rw [He_succ_succ 0, e0, e1]; push_cast; ring
  have e3 : ∀ x, He 3 x = x ^ 3 - 3 * x := fun x => by rw [He_succ_succ 1, e1, e2]; push_cast; ring
  simp only [e, e1, e2, e3, Nat.factorial]
  norm_num

lemma side_len {n : ℕ} (w : Fin n → ℕ) (ζ : Fin n → Bool) : (side w ζ true).length + (side w ζ false).length = n := by
  rw [← List.length_append, (side_perm w ζ).length_eq, List.length_ofFn]

theorem mean_poly (κ1 κ2 κ3 : ℝ) (a : Fin H) (ζl : Fin 4 → Bool) (ζh : Fin 89 → Bool) {R W R4 R6 : ℝ}
    (hV : ps 2 (side (wl a) ζh true) + ps 2 (side (wl a) ζh false) = 5981)
    (hR : R = ps 2 (side (wl a) ζh true) - ps 2 (side (wl a) ζh false))
    (hW : W = ps 4 (side (wl a) ζh true) + ps 4 (side (wl a) ζh false))
    (h4 : R4 = ps 4 (side (wl a) ζh true) - ps 4 (side (wl a) ζh false))
    (h6 : R6 = ps 6 (side (wl a) ζh true) - ps 6 (side (wl a) ζh false)) :
    mean (fun ω ω' => κ1 * (h 1 (zl a ω) * h 1 (zl a ω')) + κ2 * (h 2 (zl a ω) * h 2 (zl a ω')) +
      κ3 * (h 3 (zl a ω) * h 3 (zl a ω'))) (Fin.append ζl ζh) =
      κ1 / 10300888 * (rl (k0 ζl) * R) + κ2 / (2 * 10300888 ^ 2) * (m22 1604 4 (rl (k0 ζl)) * r22 6422 W R - 10300888 ^ 2) +
      κ3 / (6 * 10300888 ^ 3) * (m33 1604 4 (rl (k0 ζl)) (rl (k0 ζl)) (rl (k0 ζl)) * r33 6422 W R R4 R6 -
        6 * 10300888 * m31 1604 (rl (k0 ζl)) (rl (k0 ζl)) * r31 6422 R R4 + 9 * 10300888 ^ 2 * rl (k0 ζl) * R) := by
  have hs := sS_pos.ne'
  have e : ∀ Z Z' X X' : ℝ, κ1 * (h 1 (Z * X / sS) * h 1 (Z' * X' / sS)) + κ2 * (h 2 (Z * X / sS) * h 2 (Z' * X' / sS)) +
      κ3 * (h 3 (Z * X / sS) * h 3 (Z' * X' / sS)) = cl (κ2 / 2) ((κ1 + 3 / 2 * κ3) / 10300888 * (Z * Z'))
      (κ2 / (2 * 10300888 ^ 2) * (Z ^ 2 * Z' ^ 2)) (-κ2 / (2 * 10300888) * Z ^ 2) (-κ2 / (2 * 10300888) * Z' ^ 2)
      (κ3 / (6 * 10300888 ^ 3) * (Z ^ 3 * Z' ^ 3)) (-κ3 / (2 * 10300888 ^ 2) * (Z ^ 3 * Z'))
      (-κ3 / (2 * 10300888 ^ 2) * (Z * Z' ^ 3)) X X' 0 0 0 0 0 := fun Z Z' X X' => by
    obtain ⟨h1, h2, h3⟩ := hh (Z * X / sS) (Z' * X' / sS)
    rw [h1, h2, h3, ← sS_sq]
    simp only [cl, r22, r31, r33]
    field_simp
    ring
  obtain ⟨m1, m2, m3, m4, m5, m6, m7⟩ := low_mom ζl
  have c := fun {x y : ℤ} (h : x = y) => congrArg (Int.cast : ℤ → ℝ) h
  have n1 := c m1; have n2 := c m2; have n3 := c m3; have n4 := c m4; have n5 := c m5; have n6 := c m6; have n7 := c m7
  push_cast at n1 n2 n3 n4 n5 n6 n7
  rw [mean_eq fun u v => κ1 * (h 1 u * h 1 v) + κ2 * (h 2 u * h 2 v) + κ3 * (h 3 u * h 3 v)]
  simp only [e, cl_off _ _ _ _ _ _ _ _ _ _ hV, side_len, ← hR, ← hW, ← h4, ← h6, ← mul_sum, sum_add_distrib, ← sum_mul,
    n1, n2, n3, n4, n5, n6, n7, sum_const, card_univ, nsmul_eq_mul]
  rw [show (Fintype.card Low : ℝ) = 64 by simp]
  ring

end MoulinTracked.Proof.Lines35.Kern
