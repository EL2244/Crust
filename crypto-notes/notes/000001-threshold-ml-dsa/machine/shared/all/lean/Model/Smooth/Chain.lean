import Model.Smooth.GaussReal
set_option linter.unusedSectionVars false
namespace Sm.Gauss
open Lean.Grind Std Sig
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] S lo hi M Zlo Zhi sumTo

section
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def symSum (N : Nat) (f : Int → K) : K := sumTo (2 * N + 1) (fun i => f ((i : Int) - N))
def gw (E : K → K) (t x : K) : K := E (-(x * x / (2 * t)))
def s2 : K := ((17424 : Nat) : K) / ((100 : Nat) : K)

structure Poisson (E G eps : K → K) : Prop where
  Gpos : ∀ t, 0 < t → 0 < G t
  Gmul : ∀ a b c d, 0 < a → 0 < b → 0 < c → 0 < d → a * b = c * d → G a * G b = G c * G d
  eps_nonneg : ∀ t, 0 < t → 0 ≤ eps t
  eps_anti : ∀ s t, 0 < s → s ≤ t → eps t ≤ eps s
  upper : ∀ t c N, 0 < t → symSum N (fun x => gw E t ((x : K) - c)) ≤ G t * (1 + eps t)
  norm : IsTheta E (G s2 * (1 + eps s2))
  eps_le : ∀ t, 1 ≤ t → t ≤ 16 → eps t * (1 - E (-(((197392088 : Nat) : K) / ((10000000 : Nat) : K) * t)))
    ≤ 2 * E (-(((197392088 : Nat) : K) / ((10000000 : Nat) : K) * t))

def D (E G eps : K → K) (t : K) (y : Int) : K := gw E t (y : K) * (G t * (1 + eps t))⁻¹

theorem s2_pos : (0 : K) < s2 := by
  unfold s2; rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos (cast_pos (by omega)) (inv_pos' _ (by omega))

theorem symSum_le {N : Nat} {f g : Int → K} (h : ∀ x, f x ≤ g x) : symSum N f ≤ symSum N g :=
  sumTo_le (fun _ _ => h _)
theorem symSum_mul (N : Nat) (c : K) (f : Int → K) : symSum N (fun x => c * f x) = c * symSum N f :=
  sumTo_mul_left _ _ _

theorem square_poly (s v w a y x js jv jw : K) (h0 : w = v + a * a * s) (hs : s * js = 1) (hv : v * jv = 1)
    (hw : w * jw = 1) :
    x * x * js + (y - a * x) * (y - a * x) * jv
      = y * y * jw + (x - a * y * s * jw) * (x - a * y * s * jw) * (js * jv * w) := by
  have e1 : js * jv * w = js + a * a * jv := by rw [h0]; grind
  have e2 : s * jw * (js * jv * w) = jv := by grind
  have e3 : jv = jw + a * a * s * jw * jv := by
    have : jv = (w * jw) * jv := by grind
    rw [h0] at this; grind
  have e4 : (x - a * y * s * jw) * (x - a * y * s * jw) * (js * jv * w)
      = x * x * (js * jv * w) - 2 * x * a * y * (s * jw * (js * jv * w))
        + a * a * y * y * s * jw * (s * jw * (js * jv * w)) := by grind
  rw [e4, e2, e1]
  grind

theorem square (s v a y x : K) (hs : s ≠ 0) (hv : v ≠ 0) (hw : v + a * a * s ≠ 0) :
    -(x * x / (2 * s)) + -((y - a * x) * (y - a * x) / (2 * v))
      = -(y * y / (2 * (v + a * a * s)))
        + -((x - a * y * s / (v + a * a * s)) * (x - a * y * s / (v + a * a * s)) / (2 * (s * v / (v + a * a * s)))) := by
  have h := square_poly s v (v + a * a * s) a y x s⁻¹ v⁻¹ (v + a * a * s)⁻¹ rfl (Field.mul_inv_cancel hs)
    (Field.mul_inv_cancel hv) (Field.mul_inv_cancel hw)
  simp only [Field.div_eq_mul_inv, Field.inv_mul, Field.inv_inv]
  generalize (v + a * a * s)⁻¹ = jw at *
  generalize v + a * a * s = w at *
  generalize s⁻¹ = js at *
  generalize v⁻¹ = jv at *
  generalize (2 : K)⁻¹ = j2 at *
  grind

variable {E G eps : K → K} (hE : IsExp E) (hP : Poisson E G eps)
include hE hP

theorem norm_pos {t : K} (ht : 0 < t) : 0 < G t * (1 + eps t) :=
  OrderedRing.mul_pos (hP.Gpos t ht) (by have := hP.eps_nonneg t ht; grind)

theorem D_pos {t : K} (ht : 0 < t) (y : Int) : 0 < D E G eps t y :=
  OrderedRing.mul_pos (hE.pos _) (Field.IsOrdered.inv_pos_iff.2 (norm_pos hE hP ht))

theorem step (s v : K) (a y : Int) (N : Nat) (hs : 0 < s) (hv : 0 < v) :
    symSum N (fun x => D E G eps s x * D E G eps v (y - a * x))
      ≤ (1 + eps (s * v / (v + (a : K) * a * s))) * D E G eps (v + (a : K) * a * s) y := by
  have haa : (0 : K) ≤ (a : K) * a * s := OrderedRing.mul_nonneg (by have := OrderedRing.sq_nonneg (a := (a : K)); grind) (by grind)
  have hw : 0 < v + (a : K) * a * s := by grind
  have hτ : 0 < s * v / (v + (a : K) * a * s) := by
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos (OrderedRing.mul_pos hs hv) (Field.IsOrdered.inv_pos_iff.2 hw)
  have ns := norm_pos hE hP hs
  have nv := norm_pos hE hP hv
  have nw := norm_pos hE hP hw
  have e1 : (fun x : Int => D E G eps s x * D E G eps v (y - a * x)) = fun x : Int =>
      (gw E (v + (a : K) * a * s) y * ((G s * (1 + eps s))⁻¹ * (G v * (1 + eps v))⁻¹))
        * gw E (s * v / (v + (a : K) * a * s)) ((x : K) - (a : K) * y * s / (v + (a : K) * a * s)) := by
    funext x
    have h := congrArg E (square s v a y x (by grind) (by grind) (by grind))
    rw [hE.add, hE.add] at h
    unfold D gw
    rw [Ring.intCast_sub, Ring.intCast_mul]
    grind
  rw [e1, symSum_mul]
  have up := hP.upper _ ((a : K) * y * s / (v + (a : K) * a * s)) N hτ
  have gm := hP.Gmul _ _ s v hτ hw hs hv (by grind)
  have ea := hP.eps_anti v _ hv (show v ≤ v + (a : K) * a * s by grind)
  have e0 := hP.eps_nonneg s hs
  have e2 := hP.eps_nonneg v hv
  have e3 := hP.eps_nonneg _ hw
  have e4 := hP.eps_nonneg _ hτ
  have g1 := hP.Gpos s hs
  have g2' := hP.Gpos v hv
  have g3 := hP.Gpos _ hw
  have g4 := hP.Gpos _ hτ
  have w0 : 0 < gw E (v + (a : K) * a * s) y := hE.pos _
  have is := Field.IsOrdered.inv_pos_iff.2 ns
  have iv := Field.IsOrdered.inv_pos_iff.2 nv
  have iw := Field.IsOrdered.inv_pos_iff.2 nw
  have ms := Field.mul_inv_cancel (a := G s * (1 + eps s)) (by grind)
  have mv := Field.mul_inv_cancel (a := G v * (1 + eps v)) (by grind)
  have mw := Field.mul_inv_cancel (a := G (v + (a : K) * a * s) * (1 + eps (v + (a : K) * a * s))) (by grind)
  unfold D
  generalize symSum (K := K) N _ = T at *
  generalize gw E (v + (a : K) * a * s) y = W at *
  generalize (G s * (1 + eps s))⁻¹ = js at *
  generalize (G v * (1 + eps v))⁻¹ = jv at *
  generalize (G (v + (a : K) * a * s) * (1 + eps (v + (a : K) * a * s)))⁻¹ = jw at *
  generalize eps (s * v / (v + (a : K) * a * s)) = et at *
  generalize G (s * v / (v + (a : K) * a * s)) = Gt at *
  generalize eps (v + (a : K) * a * s) = ew at *
  generalize G (v + (a : K) * a * s) = Gw at *
  generalize eps s = es at *
  generalize eps v = ev at *
  generalize G s = Gs at *
  generalize G v = Gv at *
  have k0 : 0 ≤ W * (js * jv) := OrderedRing.mul_nonneg (by grind) (OrderedRing.mul_nonneg (by grind) (by grind))
  have k1 := OrderedRing.mul_le_mul_of_nonneg_left up k0
  have k2 : 1 + ew ≤ (1 + es) * (1 + ev) := by
    have := OrderedRing.mul_nonneg e0 (show (0 : K) ≤ 1 + ev by grind); grind
  have k3 := OrderedRing.mul_le_mul_of_nonneg_left k2
    (c := Gs * Gv * (js * jv) * jw)
    (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) (by grind))
      (OrderedRing.mul_nonneg (by grind) (by grind))) (by grind))
  have k4 : Gs * Gv * (js * jv) * jw * (1 + ew) = Gt * (js * jv) := by
    rw [← gm]; have : Gt * Gw * (js * jv) * jw * (1 + ew) = Gt * (js * jv) * (Gw * (1 + ew) * jw) := by grind
    rw [this, mw]; grind
  have k5 : Gs * Gv * (js * jv) * jw * ((1 + es) * (1 + ev)) = jw := by
    have : Gs * Gv * (js * jv) * jw * ((1 + es) * (1 + ev))
      = (Gs * (1 + es) * js) * (Gv * (1 + ev) * jv) * jw := by grind
    rw [this, ms, mv]; grind
  rw [k4, k5] at k3
  have k6 := OrderedRing.mul_le_mul_of_nonneg_left k3
    (c := W * (1 + et)) (OrderedRing.mul_nonneg (by grind) (by grind))
  have k7 : W * (js * jv) * (Gt * (1 + et)) = W * (1 + et) * (Gt * (js * jv)) := by grind
  have k8 : W * (1 + et) * jw = (1 + et) * (W * jw) := by grind
  rw [k7] at k1; rw [k8] at k6
  exact Std.le_trans k1 k6

end

section
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def law : List Nat → Int → K
  | [], y => p y.natAbs
  | a :: ws, y => symSum 155 (fun g => p g.natAbs * law ws (y - a * g))
/-- The sum of the squared weights, a_1 = 1 included. -/
def sq : List Nat → Nat
  | [] => 1
  | a :: ws => sq ws + a * a
def var (ws : List Nat) : K := s2 * (sq ws : K)
def supp (ws : List Nat) : Nat := 155 * (1 + ws.sum)
def sumLaw (ws : List Nat) : Nat → Int → K
  | 0, y => law ws y
  | n + 1, y => symSum (supp ws) (fun x => law ws x * sumLaw ws n (y - 1 * x))

def Ft : K := ((2 ^ 140 + 66510513544 : Nat) : K) * ((2 ^ 140 : Nat) : K)⁻¹
def fac (eps : K → K) : List Nat → K
  | [] => Ft
  | a :: ws => Ft * fac eps ws * (1 + eps (s2 * var ws / var (a :: ws)))
def facSum (eps : K → K) (ws : List Nat) : Nat → K
  | 0 => fac eps ws
  | n + 1 => fac eps ws * facSum eps ws n
      * (1 + eps (var ws * (((n + 1 : Nat) : K) * var ws) / (((n + 2 : Nat) : K) * var ws)))

theorem M_zero (k : Nat) (h : 155 < k) : M k = 0 := by
  have : Mlist.length = 156 := by decide +kernel
  unfold M; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl

theorem sq_pos (ws : List Nat) : 0 < sq ws := by
  induction ws with
  | nil => decide
  | cons a ws ih => simp only [sq]; omega
theorem var_pos (ws : List Nat) : (0 : K) < var ws := OrderedRing.mul_pos s2_pos (cast_pos (sq_pos ws))
theorem var_cons (a : Nat) (ws : List Nat) :
    (var (a :: ws) : K) = var ws + (((a : Int) : K)) * ((a : Int) : K) * s2 := by
  unfold var; simp only [sq]; rw [cast_add, cast_mul, Ring.intCast_natCast]; grind

theorem law_nonneg (ws : List Nat) (y : Int) : (0 : K) ≤ law ws y := by
  induction ws generalizing y with
  | nil => exact p_nonneg _
  | cons a ws ih => exact sumTo_nonneg (fun _ _ => OrderedRing.mul_nonneg (p_nonneg _) (ih _))

theorem law_support (ws : List Nat) (y : Int) (h : supp ws < y.natAbs) : (law ws y : K) = 0 := by
  induction ws generalizing y with
  | nil =>
    have : M y.natAbs = 0 := M_zero _ (by simpa [supp] using h)
    simp only [law, p]; rw [this, cast_zero]; grind
  | cons a ws ih =>
    apply sumTo_eq_zero
    intro i hi
    have b : ((a : Int) * ((i : Int) - (155 : Nat))).natAbs ≤ a * 155 := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]; exact Nat.mul_le_mul_left _ (by omega)
    show p _ * law ws _ = 0
    rw [ih _ (by simp only [supp, List.sum_cons] at h ⊢; omega)]; grind

variable {E G eps : K → K} (hE : IsExp E) (hP : Poisson E G eps)
include hE hP

theorem p_le (g : Int) : (p g.natAbs : K) ≤ Ft * D E G eps s2 g := by
  have n := norm_pos hE hP (s2_pos (K := K))
  have i1 := inv_pos' (K := K) _ (Nat.two_pow_pos 128)
  have i4 := inv_pos' (K := K) _ (Nat.two_pow_pos 140)
  have iz := Field.IsOrdered.inv_pos_iff.2 n
  rcases Nat.lt_or_ge 155 g.natAbs with h | h
  · have a := D_pos hE hP (s2_pos (K := K)) g
    have b : (0 : K) < Ft := OrderedRing.mul_pos (cast_pos (by omega)) i4
    have c := OrderedRing.mul_pos b a
    unfold p; rw [M_zero _ h, cast_zero]; grind
  · have f := forward hE hP.norm _ h
    have r : rho E g.natAbs = gw E s2 (g : K) := by
      unfold rho gw s2
      have : ((g.natAbs * g.natAbs : Nat) : K) = (g : K) * (g : K) := by
        rw [← Ring.intCast_natCast, Int.natAbs_mul_self, Ring.intCast_mul]
      rw [cast_mul, this, cast_ofNat 25, cast_ofNat 8712, cast_ofNat 17424, cast_ofNat 100]
      congr 1; grind
    have m1 := mul_inv' (K := K) _ (Nat.two_pow_pos 128)
    have m4 := mul_inv' (K := K) _ (Nat.two_pow_pos 140)
    have mz := Field.mul_inv_cancel (a := G s2 * (1 + eps s2)) (by grind)
    rw [r, cast_mul, cast_mul] at f
    have f2 := OrderedRing.mul_le_mul_of_nonneg_right f
      (c := ((2 ^ 128 : Nat) : K)⁻¹ * ((2 ^ 140 : Nat) : K)⁻¹ * (G s2 * (1 + eps s2))⁻¹)
      (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (by grind) (by grind)) (by grind))
    unfold p Ft D
    generalize (G s2 * (1 + eps s2))⁻¹ = jz at *
    generalize G s2 * (1 + eps s2) = z at *
    generalize ((2 ^ 128 : Nat) : K)⁻¹ = j1 at *
    generalize ((2 ^ 140 : Nat) : K)⁻¹ = j4 at *
    generalize ((2 ^ 128 : Nat) : K) = t1 at *
    generalize ((2 ^ 140 : Nat) : K) = t4 at *
    generalize ((2 ^ 140 + 66510513544 : Nat) : K) = F at *
    generalize gw E s2 (g : K) = W at *
    generalize ((M g.natAbs : Nat) : K) = m at *
    have e1 : m * t4 * z * (j1 * j4 * jz) = m * j1 := by grind
    have e2 : F * t1 * W * (j1 * j4 * jz) = F * j4 * (W * jz) := by grind
    rwa [e1, e2] at f2

theorem step_le (A B : Int → K) (FA FB s v : K) (a y : Int) (N : Nat) (hs : 0 < s) (hv : 0 < v)
    (A0 : ∀ x, 0 ≤ A x) (B0 : ∀ x, 0 ≤ B x) (FA0 : 0 ≤ FA) (FB0 : 0 ≤ FB)
    (hA : ∀ x, A x ≤ FA * D E G eps s x) (hB : ∀ x, B x ≤ FB * D E G eps v x) :
    symSum N (fun x => A x * B (y - a * x))
      ≤ FA * FB * (1 + eps (s * v / (v + (a : K) * a * s))) * D E G eps (v + (a : K) * a * s) y := by
  have h1 : symSum N (fun x => A x * B (y - a * x))
      ≤ symSum N (fun x => FA * FB * (D E G eps s x * D E G eps v (y - a * x))) :=
    symSum_le (fun x => by have := mul_le_mul4 (hA x) (hB (y - a * x)) (A0 _) (B0 _); grind)
  rw [symSum_mul] at h1
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left (step hE hP s v a y N hs hv) (OrderedRing.mul_nonneg FA0 FB0)
  grind

theorem Ft_pos : (0 : K) < Ft := OrderedRing.mul_pos (cast_pos (by omega)) (inv_pos' _ (Nat.two_pow_pos 140))

theorem tau_pos {s v w : K} (hs : 0 < s) (hv : 0 < v) (hw : 0 < w) : 0 < s * v / w := by
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos (OrderedRing.mul_pos hs hv) (Field.IsOrdered.inv_pos_iff.2 hw)

theorem fac_pos (ws : List Nat) : 0 < fac eps ws := by
  induction ws with
  | nil => exact Ft_pos hE hP
  | cons a ws ih =>
    have := hP.eps_nonneg _ (tau_pos hE hP s2_pos (var_pos ws) (var_pos (a :: ws)))
    exact OrderedRing.mul_pos (OrderedRing.mul_pos (Ft_pos hE hP) ih) (by grind)

theorem chain_le (ws : List Nat) (y : Int) : law ws y ≤ fac eps ws * D E G eps (var ws) y := by
  induction ws generalizing y with
  | nil =>
    have : (var [] : K) = s2 := by unfold var; simp only [sq]; rw [cast_one]; grind
    rw [this]; exact p_le hE hP y
  | cons a ws ih =>
    have f := Ft_pos hE hP
    have g := fac_pos hE hP ws
    have := step_le hE hP (fun g => p g.natAbs) (law ws) Ft (fac eps ws) s2 (var ws) a y 155 s2_pos (var_pos ws)
      (fun _ => p_nonneg _) (law_nonneg ws) (by grind) (by grind) (p_le hE hP) ih
    simp only [fac]; rw [var_cons]; exact this

theorem nvar_pos (n : Nat) (ws : List Nat) : (0 : K) < ((n + 1 : Nat) : K) * var ws :=
  OrderedRing.mul_pos (cast_pos (by omega)) (var_pos ws)

theorem facSum_pos (ws : List Nat) (n : Nat) : 0 < facSum eps ws n := by
  induction n with
  | zero => exact fac_pos hE hP ws
  | succ n ih =>
    have := hP.eps_nonneg _ (tau_pos hE hP (var_pos ws) (nvar_pos hE hP n ws) (nvar_pos hE hP (n + 1) ws))
    exact OrderedRing.mul_pos (OrderedRing.mul_pos (fac_pos hE hP ws) ih) (by grind)

theorem sum_le (ws : List Nat) (n : Nat) (y : Int) :
    0 ≤ (sumLaw ws n y : K) ∧ sumLaw ws n y ≤ facSum eps ws n * D E G eps (((n + 1 : Nat) : K) * var ws) y := by
  induction n generalizing y with
  | zero =>
    have : (((0 + 1 : Nat) : K) * var ws) = var ws := by rw [Nat.zero_add, cast_one]; grind
    rw [this]; exact ⟨law_nonneg ws y, chain_le hE hP ws y⟩
  | succ n ih =>
    refine ⟨sumTo_nonneg (fun _ _ => OrderedRing.mul_nonneg (law_nonneg _ _) (ih _).1), ?_⟩
    have f := fac_pos hE hP ws
    have g := facSum_pos hE hP ws n
    have := step_le hE hP (law ws) (sumLaw ws n) (fac eps ws) (facSum eps ws n) (var ws)
      (((n + 1 : Nat) : K) * var ws) 1 y (supp ws) (var_pos ws) (nvar_pos hE hP n ws)
      (law_nonneg ws) (fun x => (ih x).1) (by grind) (by grind) (chain_le hE hP ws) (fun x => (ih x).2)
    have e : ((n + 1 : Nat) : K) * var ws + ((1 : Int) : K) * ((1 : Int) : K) * var ws = ((n + 2 : Nat) : K) * var ws := by
      rw [Ring.intCast_one, show n + 2 = (n + 1) + 1 by omega, cast_add (n + 1) 1, cast_one]; grind
    rw [e] at this
    exact this

end
end Sm.Gauss
