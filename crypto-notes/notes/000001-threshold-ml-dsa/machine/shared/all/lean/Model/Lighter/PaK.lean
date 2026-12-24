import Model.Reject.Hidden
/-! The Gaussian kernel of variance b on a grid (Model.Reject.Trunc1 and Trunc2 with b as a variable). -/
set_option linter.unusedSectionVars false
namespace Lighter.K
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo prodTo expPow vecE sumVec sumSub
open Rej.TruncAux (symSum_mul_left tn PP sym_tn PP_eq nsq_tn nsq_hat lim_sq sq_expand)
open Rej.ModelAux (dpos)

noncomputable def cK (b h : ℝ) (K : Nat) : ℝ := Zg h K / th (b / (h * h)) 0
noncomputable def ker (b h : ℝ) (K : Nat) (y x : ℝ) : ℝ := cK b h K * exp (-((y - x) * (y - x) / (2 * b)) + y * y / 2)
noncomputable def ck (b : ℝ) : ℝ := G 1 * G (b / (2 - b)) / (G b * G b)
noncomputable def kk (b x x' : ℝ) : ℝ := ck b * exp (-((x * x + x' * x') / (2 * b)) + (x + x') * (x + x') / (2 * b * (2 - b)))
variable {b : ℝ}

theorem div_pos2 (h0 : 0 < b) {h : ℝ} (hh : 0 < h) : 0 < b / (h * h) := dpos h0 (mul_pos' hh hh)
theorem cK_pos (h0 : 0 < b) {h : ℝ} (hh : 0 < h) (K : Nat) : 0 < cK b h K := dpos (Zg_pos h K) (th_pos (div_pos2 h0 hh) 0)
theorem ker_pos (h0 : 0 < b) {h : ℝ} (hh : 0 < h) (K : Nat) (y x : ℝ) : 0 < ker b h K y x := mul_pos' (cK_pos h0 hh K) (exp_pos _)
theorem weight_ker (h0 : 0 < b) {h : ℝ} (hh : 0 < h) (K : Nat) (a c : Int) :
    rho 1 (h * (a : ℝ)) / Zg h K * ker b h K (h * (a : ℝ)) (h * (c : ℝ)) = DG (b / (h * h)) 0 (a - c) := by
  have z := Field.mul_inv_cancel (a := Zg h K) (by have := Zg_pos h K; grind)
  have e : rho 1 (h * (a : ℝ)) * exp (-((h * (a : ℝ) - h * (c : ℝ)) * (h * (a : ℝ) - h * (c : ℝ)) / (2 * b))
      + h * (a : ℝ) * (h * (a : ℝ)) / 2) = rho (b / (h * h)) (((a - c : Int) : ℝ) - 0) := by
    have hne : h ≠ 0 := by grind
    have bne : b ≠ 0 := by grind
    rw [rho, rho, ← exp_add, Ring.intCast_sub]; congr 1
    grind
  rw [ker, cK, DG, ← e, Field.div_eq_mul_inv, Field.div_eq_mul_inv _ (th _ _), Field.div_eq_mul_inv _ (th _ _)]
  generalize (Zg h K)⁻¹ = zi at *
  generalize Zg h K = Z at *
  generalize (th (b / (h * h)) 0)⁻¹ = t
  generalize exp _ = E
  generalize rho 1 _ = r
  have : r * zi * (Z * t * E) = r * E * t * (Z * zi) := by grind
  rw [this, z]; grind
theorem E1_ker_le (h0 : 0 < b) {h : ℝ} (hh : 0 < h) (K : Nat) (c : Int) :
    E1 h K (fun a => ker b h K (h * (a : ℝ)) (h * (c : ℝ))) ≤ 1 := by
  have ht := div_pos2 h0 hh
  refine Std.le_trans (Std.le_of_eq ?_) ((DG_hasSum ht (0 + (c : ℝ))).ub.symSum_le K)
  rw [E1, symSum, symSum, Field.div_eq_mul_inv, ← sumTo_mul_right]
  apply sumTo_congr; intro i _
  generalize (i : Int) - (K : Int) = a
  have := DG_shift ht 0 (a - c) c
  rw [show a - c + c = a by omega] at this
  rw [this, ← weight_ker h0 hh K a c, Field.div_eq_mul_inv]
  grind
theorem rho_ker (y x : ℝ) : rho 1 y * exp (-((y - x) * (y - x) / (2 * b)) + y * y / 2) = rho b (y - x) := by
  unfold rho; rw [← exp_add]; congr 1; grind
theorem alg2 (y x x' b j k : ℝ) (hj : b * j = 1) (hk : (2 - b) * k = 1) :
    -((y - x) * (y - x) * (j / 2)) + (-((y - x') * (y - x') * (j / 2)) + y * y / 2)
      = -((x * x + x' * x') * (j / 2)) + (x + x') * (x + x') * (j * k / 2)
        + -((y - (x + x') * k) * (y - (x + x') * k) * ((2 - b) * j / 2)) := by grind
theorem rho_ker2 (h0 : 0 < b) (h1 : b < 1) (y x x' : ℝ) : rho b (y - x) * exp (-((y - x') * (y - x') / (2 * b)) + y * y / 2)
    = exp (-((x * x + x' * x') / (2 * b)) + (x + x') * (x + x') / (2 * b * (2 - b))) * rho (b / (2 - b)) (y - (x + x') * (2 - b)⁻¹) := by
  have n1 : b ≠ 0 := by grind
  have n2 : 2 - b ≠ 0 := by grind
  have hj := Field.mul_inv_cancel n1
  have hk := Field.mul_inv_cancel n2
  have e1 : ∀ u : ℝ, u / (2 * b) = u * (b⁻¹ / 2) := fun u => by grind
  have e2 : ∀ u : ℝ, u / (2 * b * (2 - b)) = u * (b⁻¹ * (2 - b)⁻¹ / 2) := fun u => by
    generalize 2 - b = c at *; grind
  have e3 : ∀ u : ℝ, u / (2 * (b / (2 - b))) = u * ((2 - b) * b⁻¹ / 2) := fun u => by
    generalize 2 - b = c at *; grind
  unfold rho; rw [← exp_add, ← exp_add]; congr 1
  rw [e1, e1, e1, e2, e3]
  exact alg2 y x x' b _ _ hj hk
theorem E1_ker (h0 : 0 < b) {h : ℝ} (hh : 0 < h) (K : Nat) (x : ℝ) (f : Int → ℝ) :
    E1 h K (fun a => ker b h K (h * (a : ℝ)) x * f a)
      = h * symSum K (fun a => rho b (h * (a : ℝ) - x) * f a) * (h * th (b / (h * h)) 0)⁻¹ := by
  have e : (fun a : Int => rho 1 (h * (a : ℝ)) * (ker b h K (h * (a : ℝ)) x * f a))
      = fun a : Int => cK b h K * (rho b (h * (a : ℝ) - x) * f a) := by
    funext a; rw [← rho_ker, ker]
    generalize exp _ = E
    grind
  have z := Zg_pos h K
  have t := th_pos (div_pos2 h0 hh) 0
  rw [E1, e, symSum_mul_left, cK]
  generalize symSum K _ = S
  generalize th (b / (h * h)) 0 = T at *
  generalize Zg h K = Z at *
  have : T ≠ 0 := by grind
  have : Z ≠ 0 := by grind
  have : h ≠ 0 := by grind
  grind
theorem v2_pos (h0 : 0 < b) (h1 : b < 1) : 0 < b / (2 - b) := dpos h0 (by grind)
theorem ck_pos (h0 : 0 < b) (h1 : b < 1) : 0 < ck b :=
  dpos (mul_pos' (G_pos (by grind)) (G_pos (v2_pos h0 h1))) (mul_pos' (G_pos h0) (G_pos h0))
theorem ck_sq (h0 : 0 < b) (h1 : b < 1) : ck b * ck b * (1 - (1 - b) * (1 - b)) = 1 := by
  have a := G_sq (t := 1) (by grind)
  have a' := G_sq (v2_pos h0 h1)
  have c := G_sq h0
  have k := kappa_pos
  have n0 : kappa ≠ 0 := by grind
  have n1 : b ≠ 0 := by grind
  have n2 : 2 - b ≠ 0 := by grind
  rw [ck, c]
  have e : ∀ u v w : ℝ, u * v / w * (u * v / w) = (u * u) * (v * v) * (w⁻¹ * w⁻¹) := fun u v w => by
    rw [Field.div_eq_mul_inv]; grind
  rw [e, a, a', show 1 - (1 - b) * (1 - b) = b * (2 - b) by grind]
  generalize 2 - b = c at *
  grind

variable (g : GSeq)
theorem lim_inv_th (h0 : 0 < b) : IsLim (fun N => (g.h N * th (b / (g.h N * g.h N)) 0)⁻¹) (G b)⁻¹ :=
  lim_inv (g.lim_th h0) (by have := G_pos h0; grind)
theorem lim_cK (h0 : 0 < b) : IsLim (fun N => cK b (g.h N) (g.K N)) (G 1 / G b) := by
  rw [Field.div_eq_mul_inv]
  refine lim_congr (Exp.IsLim.mul g.lim_Zg (lim_inv_th g h0)) (ev_of_forall (fun N => ?_))
  have t := th_pos (div_pos2 h0 (g.pos N)) 0
  have p := g.pos N
  show _ = cK _ _ _
  rw [cK]
  generalize th (b / (g.h N * g.h N)) 0 = T at *
  generalize Zg (g.h N) (g.K N) = Z
  generalize g.h N = h at *
  have : T ≠ 0 := by grind
  have : h ≠ 0 := by grind
  grind
theorem lim_ker (h0 : 0 < b) {f : ℝ → ℝ} {x L : ℝ} (h : IsLim (g.S b x f) L) :
    IsLim (fun N => E1 (g.h N) (g.K N) (fun a => ker b (g.h N) (g.K N) (g.h N * (a : ℝ)) x * f (g.h N * (a : ℝ)))) L := by
  have p := G_pos h0
  have a := Exp.IsLim.mul h (Sm.IsLim.smul (G b) (lim_inv_th g h0))
  rw [Field.mul_inv_cancel (by grind), Semiring.mul_one] at a
  refine lim_congr a (ev_of_forall (fun N => ?_))
  show _ = E1 _ _ _
  rw [E1_ker h0 (g.pos N), GSeq.S]
  generalize symSum (g.K N) _ = S
  generalize (g.h N * th (b / (g.h N * g.h N)) 0)⁻¹ = T
  generalize G b = B at *
  have : B ≠ 0 := by grind
  grind
theorem lim_ker_exp (h0 : 0 < b) (x s k : ℝ) : IsLim (fun N => E1 (g.h N) (g.K N) (fun a =>
    ker b (g.h N) (g.K N) (g.h N * (a : ℝ)) x * exp (s * (g.h N * (a : ℝ)) + k))) (exp (s * x + s * s * b / 2 + k)) := by
  refine HidAux.lim_fun (IsLim.smul (exp k) (lim_ker g h0 (g.lim_exp (v := b) h0 x s))) (fun N => ?_) ?_
  · rw [← (mean_E1 _ _).smul]; congr 1; funext a; rw [exp_add]; grind
  · rw [exp_add _ k]; grind
theorem lim_ker_He (h0 : 0 < b) (x : ℝ) (d : Nat) : IsLim (fun N => E1 (g.h N) (g.K N)
    (fun a => ker b (g.h N) (g.K N) (g.h N * (a : ℝ)) x * He 1 d (g.h N * (a : ℝ)))) (He (1 - b) d x) :=
  lim_ker g h0 (g.lim_He h0 x 1 d)
theorem lim_ker_ker (h0 : 0 < b) (h1 : b < 1) (x x' : ℝ) : IsLim (fun N => E1 (g.h N) (g.K N)
    (fun a => ker b (g.h N) (g.K N) (g.h N * (a : ℝ)) x * ker b (g.h N) (g.K N) (g.h N * (a : ℝ)) x')) (kk b x x') := by
  have p := G_pos h0
  have v := v2_pos h0 h1
  have p' := G_pos v
  have r2 := rho_ker2 h0 h1
  have ek : kk b x x' = G 1 * G (b / (2 - b)) / (G b * G b) * _ := rfl
  generalize hQ : exp (-((x * x + x' * x') / (2 * b)) + (x + x') * (x + x') / (2 * b * (2 - b))) = Q at ek
  generalize b / (2 - b) = w at *
  have a := Exp.IsLim.mul (Exp.IsLim.mul (lim_cK g h0) (lim_inv_th g h0))
    (Sm.IsLim.smul (Q * G w) (g.lim_mass v ((x + x') * (2 - b)⁻¹)))
  have e : G 1 / G b * (G b)⁻¹ * (Q * G w * 1) = kk b x x' := by
    rw [ek]
    generalize G b = B at *
    have : B ≠ 0 := by grind
    grind
  rw [e] at a
  refine lim_congr a (ev_of_forall (fun N => ?_))
  show _ = E1 _ _ _
  have e2 : (fun a : Int => rho b (g.h N * (a : ℝ) - x) * ker b (g.h N) (g.K N) (g.h N * (a : ℝ)) x')
      = fun a : Int => cK b (g.h N) (g.K N) * Q * (rho w (g.h N * (a : ℝ) - (x + x') * (2 - b)⁻¹) * 1) := by
    funext a
    have r := r2 (g.h N * (a : ℝ)) x x'
    rw [hQ] at r
    rw [ker, Semiring.mul_one, Semiring.mul_assoc _ Q, ← r]
    generalize exp _ = E
    grind
  rw [E1_ker h0 (g.pos N), e2, symSum_mul_left, GSeq.S]
  generalize symSum (g.K N) _ = S
  generalize (g.h N * th (b / (g.h N * g.h N)) 0)⁻¹ = T
  generalize G w = B at *
  have : B ≠ 0 := by grind
  grind
theorem ker_bound (h0 : 0 < b) (h1 : b < 1) (X : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ Ev fun N => ∀ y x, ab x ≤ X → ker b (g.h N) (g.K N) y x ≤ C := by
  have p : 0 < G 1 / G b := dpos (G_pos (by grind)) (G_pos h0)
  have n1 : b ≠ 0 := by grind
  have n2 : 1 - b ≠ 0 := by grind
  have hj := Field.mul_inv_cancel n1
  have hk := Field.mul_inv_cancel n2
  have j0 := Noise.inv_pos' h0
  have k0 := Noise.inv_pos' (show 0 < 1 - b by grind)
  refine ⟨(G 1 / G b + 1) * exp (X * X * (1 - b)⁻¹ / 2), mul_nonneg' (by grind) (Std.le_of_lt (exp_pos _)),
    (lim_ev_le (lim_cK g h0) (show G 1 / G b < G 1 / G b + 1 by grind)).mono (fun N hN y x hx => ?_)⟩
  refine Noise.mul_le_mul4 (Std.le_of_lt (cK_pos h0 (g.pos N) _)) hN (Std.le_of_lt (exp_pos _)) (exp_le_exp ?_)
  have e1 : (y - x) * (y - x) / (2 * b) = (y - x) * (y - x) * (b⁻¹ / 2) := by grind
  rw [e1]
  have xx : x * x ≤ X * X := by
    have := Noise.mul_le_mul4 (ab_nonneg x) hx (ab_nonneg x) hx
    rwa [ab_sq] at this
  generalize b⁻¹ = j at *
  generalize (1 - b)⁻¹ = k at *
  have s := mul_nonneg' (mul_nonneg' (Std.le_of_lt j0) (Std.le_of_lt k0)) (sq_nn ((1 - b) * y - x))
  have t := mul_le_right (Std.le_of_lt k0) xx
  have u : x * x * k / 2 - (-((y - x) * (y - x) * (j / 2)) + y * y / 2) = j * k * (((1 - b) * y - x) * ((1 - b) * y - x)) / 2 := by grind
  grind
theorem lim_ker_poly (h0 : 0 < b) (n m : Nat) (φ : List Nat → ℝ) (x : Nat → ℝ) :
    IsLim (fun N => g.E n N (fun y => prodTo n (fun i => ker b (g.h N) (g.K N) (y i) (x i)) * poly 1 n m φ y))
      (poly (1 - b) n m φ x) := by
  have a := lim_sumVec n m (x := fun N w => φ w * prodTo n (fun i => E1 (g.h N) (g.K N)
      (fun a => ker b (g.h N) (g.K N) (g.h N * (a : ℝ)) (x i) * He 1 (w.count i) (g.h N * (a : ℝ)))))
    (y := fun w => φ w * W (1 - b) n w x)
    (fun w _ _ => Sm.IsLim.smul (φ w) (lim_prodTo n (fun i _ => lim_ker_He g h0 (x i) (w.count i))))
  refine lim_congr a (ev_of_forall (fun N => ?_))
  have L := (g.mean_E n N).toLinExp
  have e : (fun y : Nat → ℝ => prodTo n (fun i => ker b (g.h N) (g.K N) (y i) (x i)) * poly 1 n m φ y)
      = fun y => sumVec n m (fun w => φ w * prodTo n (fun i => ker b (g.h N) (g.K N) (y i) (x i) * He 1 (w.count i) (y i))) := by
    funext y
    rw [poly, ← sumVec_mul_left]
    exact sumVec_congr (fun w _ _ => by rw [prodTo_mul, W]; grind)
  show _ = g.E n N _
  rw [e, lin_sumVec L]
  refine sumVec_congr (fun w _ _ => ?_)
  rw [L.smul, g.E_prod n N (fun i y => ker b (g.h N) (g.K N) y (x i) * He 1 (w.count i) y)]
theorem lim_ker_sum (h0 : 0 < b) (n T : Nat) (ψ : List Nat → ℝ) (x : Nat → ℝ) :
    IsLim (fun N => g.E n N (fun y => prodTo n (fun i => ker b (g.h N) (g.K N) (y i) (x i)) * sumTo T (fun m => poly 1 n m ψ y)))
      (sumTo T (fun m => poly (1 - b) n m ψ x)) := by
  refine lim_congr (lim_sumTo T (fun m _ => lim_ker_poly g h0 n m ψ x)) (ev_of_forall (fun N => ?_))
  have L := (g.mean_E n N).toLinExp
  show _ = g.E n N _
  rw [← lin_sumTo L]
  congr 1; funext y; exact sumTo_mul_left _ _ _
theorem lim_KK (h0 : 0 < b) (h1 : b < 1) (n : Nat) (x x' : Nat → ℝ) :
    IsLim (fun N => g.E n N (fun y => prodTo n (fun i => ker b (g.h N) (g.K N) (y i) (x i))
      * prodTo n (fun i => ker b (g.h N) (g.K N) (y i) (x' i)))) (prodTo n (fun i => kk b (x i) (x' i))) := by
  refine lim_congr (lim_prodTo n (fun i _ => lim_ker_ker g h0 h1 (x i) (x' i))) (ev_of_forall (fun N => ?_))
  show _ = g.E n N _
  rw [← g.E_prod n N (fun i y => ker b (g.h N) (g.K N) y (x i) * ker b (g.h N) (g.K N) y (x' i))]
  congr 1; funext y; exact prodTo_mul _ _ _
theorem kk_diag (h0 : 0 < b) (h1 : b < 1) (x : ℝ) : kk b x x = ck b * exp ((2 - b)⁻¹ * (x * x)) := by
  have n1 : b ≠ 0 := by grind
  have n2 : 2 - b ≠ 0 := by grind
  have hj := Field.mul_inv_cancel n1
  have hk := Field.mul_inv_cancel n2
  have e1 : ∀ u : ℝ, u / (2 * b) = u * (b⁻¹ / 2) := fun u => by grind
  have e2 : ∀ u : ℝ, u / (2 * b * (2 - b)) = u * (b⁻¹ * (2 - b)⁻¹ / 2) := fun u => by
    generalize 2 - b = c at *; grind
  unfold kk; congr 2; rw [e1, e2]
  generalize b⁻¹ = j at *
  generalize (2 - b)⁻¹ = k at *
  grind
theorem prod_kk (h0 : 0 < b) (h1 : b < 1) (n : Nat) (x : Nat → ℝ) :
    prodTo n (fun i => kk b (x i) (x i)) = ck b ^ n * exp ((2 - b)⁻¹ * sumTo n (fun i => x i * x i)) := by
  rw [prodTo_congr (fun i _ => kk_diag h0 h1 (x i)), prodTo_mul, prodTo_const, prodTo_exp, sumTo_mul_left]
noncomputable def hk (b : ℝ) (M : Nat) (ξ : Nat → ℝ) (j d : Nat) : ℝ := if d ≤ M then He (1 - b) d (ξ j) else 0
theorem hk_cut (M : Nat) (ξ : Nat → ℝ) (j d : Nat) (h : M < d) : hk b M ξ j d = 0 := if_neg (by omega)
theorem lim_dist (h0 : 0 < b) (hb : b < 1) {n : Nat} {A : Nat → Nat → ℝ} (hA : Orth n n A) (M : Nat) {x ξ : Nat → ℝ}
    (h1 : ∀ j, j < n → tmul n A x j = ξ j) (h2 : sumTo n (fun i => x i * x i) = sumTo n (fun j => ξ j * ξ j)) :
    IsLim (fun N => g.E n N (fun y =>
        (prodTo n (fun i => ker b (g.h N) (g.K N) (y i) (x i)) - PP 1 (hk b M ξ) M n (tmul n A y))
        * (prodTo n (fun i => ker b (g.h N) (g.K N) (y i) (x i)) - PP 1 (hk b M ξ) M n (tmul n A y))))
      (prodTo n (fun j => kk b (ξ j) (ξ j)) - prodTo n (fun j => mehS (1 - b) (ξ j) M)) := by
  have sy := sym_tn (hk b M ξ) n
  have e : ∀ y, PP 1 (hk b M ξ) M n (tmul n A y) = sumTo (n * M + 1) (fun m => poly 1 n m (hat n A (tn (hk b M ξ) n)) y) := fun y => by
    rw [PP_eq 1 (hk_cut M ξ)]; exact sumTo_congr (fun m _ => poly_rot 1 hA m sy y)
  have meh : ∀ j, sumTo (M + 1) (fun d => hk b M ξ j d * hk b M ξ j d / (fact d : ℝ)) = mehS (1 - b) (ξ j) M := fun j =>
    sumTo_congr (fun d hd => by rw [hk, if_pos (by omega)])
  have a1 := lim_KK g h0 hb n x x
  rw [prod_kk h0 hb, h2, ← prod_kk h0 hb] at a1
  have a2 := lim_ker_sum g h0 n (n * M + 1) (hat n A (tn (hk b M ξ) n)) x
  have e2 : sumTo (n * M + 1) (fun m => poly (1 - b) n m (hat n A (tn (hk b M ξ) n)) x) = prodTo n (fun j => mehS (1 - b) (ξ j) M) := by
    rw [sumTo_congr (fun m _ => (poly_rot (1 - b) hA m sy x).symm), ← PP_eq (1 - b) (hk_cut M ξ), PP]
    exact prodTo_congr (fun j hj => sumTo_congr (fun d hd => by rw [h1 j hj, hk, if_pos (by omega)]))
  rw [e2] at a2
  have a3 := lim_sq g n (n * M + 1) (sy.hat n A)
  rw [sumTo_congr (fun m _ => by rw [nsq_hat hA]), nsq_tn (hk_cut M ξ), prodTo_congr (fun j _ => meh j)] at a3
  have a := Sm.IsLim.add (lim_sub a1 (Sm.IsLim.smul 2 a2)) a3
  generalize prodTo n (fun j => mehS (1 - b) (ξ j) M) = S at *
  generalize prodTo n (fun j => kk b (ξ j) (ξ j)) = K at *
  rw [show K - 2 * S + S = K - S by grind] at a
  refine lim_congr a (ev_of_forall (fun N => ?_))
  simp only [e]
  exact (sq_expand (g.mean_E n N).toLinExp _ _).symm
omit g in
/-- Bessel's inequality on the diagonal. -/
theorem mehS_le (h0 : 0 < b) (h1 : b < 1) (x : ℝ) (M : Nat) : mehS (1 - b) x M ≤ ck b * exp ((2 - b)⁻¹ * (x * x)) := by
  have hA : Orth 1 1 (fun _ _ => (1 : ℝ)) := fun j j' hj hj' => by
    rw [sumTo_succ, sumTo_zero, iv_true (by omega)]; grind
  have a := lim_dist GSeq.std h0 h1 hA M (x := fun _ => x) (ξ := fun _ => x)
    (fun j _ => by unfold tmul; rw [sumTo_succ, sumTo_zero]; grind) rfl
  have p := lim_ge_of_ev a (c := 0) (ev_of_forall fun N => (Pos.of_mean (GSeq.std.mean_E 1 N)).nonneg fun y => sq_nn _)
  rw [TruncAux.prodTo_one', TruncAux.prodTo_one', kk_diag h0 h1] at p
  grind
omit g in
theorem dist_small (h0 : 0 < b) (h1 : b < 1) (n : Nat) {X ε : ℝ} (hε : 0 < ε) : ∃ M0, ∀ M, M0 ≤ M → ∀ ξ : Nat → ℝ, (∀ j, j < n → ξ j * ξ j ≤ X) →
    prodTo n (fun j => kk b (ξ j) (ξ j)) - prodTo n (fun j => mehS (1 - b) (ξ j) M) ≤ ε := by
  have c0 := ck_pos h0 h1
  have cs := ck_sq h0 h1
  have kd := kk_diag h0 h1
  have k0' := Noise.inv_pos' (show 0 < 2 - b by grind)
  have q' : ∀ u : ℝ, 2 * u / (1 + (1 - b)) = (2 - b)⁻¹ * u + (2 - b)⁻¹ * u := fun u => by
    rw [show 1 + (1 - b) = 2 - b by grind, Field.div_eq_mul_inv]; generalize (2 - b)⁻¹ = k; grind
  generalize (2 - b)⁻¹ = k at *
  generalize ck b = c at *
  have C0 : 0 < (c * exp (k * X)) ^ n := Noise.pow_pos' (mul_pos' c0 (exp_pos _)) n
  have n0 := MehAux.cast_nn n
  generalize hC : (c * exp (k * X)) ^ n = C at *
  have nC := mul_nonneg' n0 (Std.le_of_lt C0)
  have Wp : 0 < (n : ℝ) * C + ε := by grind
  have Wi := Noise.inv_pos' Wp
  have Wm := Field.mul_inv_cancel (a := (n : ℝ) * C + ε) (by grind)
  generalize ((n : ℝ) * C + ε)⁻¹ = w at *
  have e0 : 0 < ε * w := mul_pos' hε Wi
  have nCw := mul_nonneg' nC (Std.le_of_lt Wi)
  have e1 : ε * w ≤ 1 := by grind
  have e2 : (n : ℝ) * (ε * w) * C ≤ ε := by
    have := mul_le_left (Std.le_of_lt hε) (show (n : ℝ) * C * w ≤ 1 by grind); grind
  generalize ε * w = δ at *
  obtain ⟨M0, hM0⟩ := mehler (t := 1 - b) (X := X) (by grind) (by grind) e0
  refine ⟨M0, fun M hM ξ hξ => ?_⟩
  have k0 : ∀ j, 0 < kk b (ξ j) (ξ j) := fun j => by rw [kd]; exact mul_pos' c0 (exp_pos _)
  have low : ∀ j, j < n → (1 - δ) * kk b (ξ j) (ξ j) ≤ mehS (1 - b) (ξ j) M := fun j hj => by
    have a := hM0 M hM (ξ j) (hξ j hj)
    have s := one_le_mehS (1 - b) (ξ j) M
    have b' := mul_le_left (sq_nn c) a
    rw [← Semiring.mul_assoc (c * c) (1 - (1 - b) * (1 - b)), cs, Semiring.one_mul, q', exp_add] at b'
    rw [kd]
    apply Sig.RealForm.le_of_sq_le (by grind)
    have t := mul_nonneg' (mul_nonneg' (show 0 ≤ 1 - δ by grind) (Std.le_of_lt e0)) (sq_nn (c * exp (k * (ξ j * ξ j))))
    generalize exp (k * (ξ j * ξ j)) = E at *
    generalize mehS (1 - b) (ξ j) M = S at *
    grind
  have p1 := prodTo_le (n := n) (fun j _ => mul_nonneg' (show 0 ≤ 1 - δ by grind) (Std.le_of_lt (k0 j))) low
  rw [prodTo_mul, prodTo_const] at p1
  have p2 : prodTo n (fun j => kk b (ξ j) (ξ j)) ≤ C := by
    rw [← hC, ← prodTo_const]
    exact prodTo_le (fun j _ => Std.le_of_lt (k0 j)) (fun j hj => by
      rw [kd]
      exact mul_le_left (Std.le_of_lt c0) (exp_le_exp (mul_le_left (Std.le_of_lt k0') (hξ j hj))))
  have p0 : 0 ≤ prodTo n (fun j => kk b (ξ j) (ξ j)) := prodTo_nonneg (fun j _ => Std.le_of_lt (k0 j))
  have p3 := mul_le_right p0 (one_sub_pow_ge (Std.le_of_lt e0) e1 n)
  have p4 := mul_le_left (mul_nonneg' n0 (Std.le_of_lt e0)) p2
  generalize prodTo n (fun j => kk b (ξ j) (ξ j)) = K at *
  generalize prodTo n (fun j => mehS (1 - b) (ξ j) M) = S at *
  generalize (1 - δ) ^ n = Y at *
  grind
end Lighter.K
