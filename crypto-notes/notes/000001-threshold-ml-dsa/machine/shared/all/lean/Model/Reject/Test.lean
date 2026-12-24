import Model.Reject.Test2
import Model.Iface
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 500
namespace Rej
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo
attribute [local irreducible] prodTo expPow vecE sumVec sumSub blockR

def nuV (s : Nat → NP Int) (c : Nat → NP Int) : Nat → Int := fun i =>
  if i < 𝐧 then (nu (part 5 20) (c (i / 2816)) s (i % 2816 / 256)).coeff (i % 256) else 0
def nTh (s : Nat → NP Int) (c : Nat → NP Int) (j : Nat) (x : Nat → Int) : Int :=
  sixSigmaTheta (part 5 20) (c j) (E2E.polys (fun n => x (2816 * j + n))) s
noncomputable def accA (s : Nat → NP Int) (c : Nat → NP Int) (j v : Nat) (x : Nat → Int) : ℝ :=
  ofRat (Noise.accP small (nTh s c j x) v)
noncomputable def pv (v : Nat) : ℝ := ofRat (Noise.accP small 0 v)
def okT (s : Nat → NP Int) (c : Nat → NP Int) (j : Nat) (x : Nat → Int) : Prop := -3118063272192 ≤ nTh s c j x

namespace TestAux
variable {s : Nat → NP Int} {c : Nat → NP Int}

theorem sum2816 (f : Nat → ℝ) : sumTo 2816 f = sumTo 11 (fun i => sumTo 256 (fun n => f (256 * i + n))) := by
  rw [show 2816 = 11 * 256 from rfl, sumTo_mul_index]
  exact sumTo_congr (fun i _ => sumTo_congr (fun n _ => by rw [Nat.mul_comm]))

theorem nuV_at {j i n : Nat} (hj : j < 4) (hi : i < 11) (hn : n < 256) :
    nuV s c (2816 * j + (256 * i + n)) = (nu (part 5 20) (c j) s i).coeff n := by
  rw [nuV, if_pos (by omega), show (2816 * j + (256 * i + n)) / 2816 = j by omega,
    show (2816 * j + (256 * i + n)) % 2816 / 256 = i by omega, show (2816 * j + (256 * i + n)) % 256 = n by omega]

def nn (s : Nat → NP Int) (c : Nat → NP Int) (j : Nat) : Int := ipv (nu (part 5 20) (c j) s) (nu (part 5 20) (c j) s)

theorem sum_nu {j : Nat} (hj : j < 4) :
    sumTo 2816 (fun t => ((nuV s c (2816 * j + t) : Int) : ℝ) * ((nuV s c (2816 * j + t) : Int) : ℝ)) = (nn s c j : ℝ) := by
  rw [sum2816, nn, cast_ipv]
  exact sumTo_congr (fun i hi => sumTo_congr (fun n hn => by rw [nuV_at hj hi hn]))

theorem sum_xnu {j : Nat} (hj : j < 4) (x : Nat → Int) :
    sumTo 2816 (fun t => ((x (2816 * j + t) : Int) : ℝ) * ((nuV s c (2816 * j + t) : Int) : ℝ))
      = ((ipv (E2E.polys (fun n => x (2816 * j + n))) (nu (part 5 20) (c j) s) : Int) : ℝ) := by
  rw [sum2816, cast_ipv]
  exact sumTo_congr (fun i hi => sumTo_congr (fun n hn => by
    rw [nuV_at hj hi hn, E2E.polys, NP.coeff_ofCoeffs _ hn]))

theorem div_sv (a b : ℝ) : a / sv * (b / (sv * r2)) = a * b / 472433829120 ∧
    a / (sv * r2) * (b / (sv * r2)) = a * b * (92 / (91 * 472433829120)) := by
  have p := sv_pos
  have q := sv_sq
  have i := Field.mul_inv_cancel (a := sv) (by grind)
  have e : sv⁻¹ * sv⁻¹ = 91 / (472433829120 * 92) := by
    have : sv⁻¹ * sv⁻¹ * (sv * sv) = 1 := by grind
    rw [q] at this; grind
  unfold r2
  rw [Field.div_eq_mul_inv a sv, Field.div_eq_mul_inv b, Field.div_eq_mul_inv a (sv * _), Field.inv_mul]
  generalize sv⁻¹ = u at *
  constructor
  · rw [show a * u * (b * (u * (91 / 92 : ℝ)⁻¹)) = a * b * (u * u) * (91 / 92 : ℝ)⁻¹ by grind, e]; grind
  · rw [show a * (u * (91 / 92 : ℝ)⁻¹) * (b * (u * (91 / 92 : ℝ)⁻¹)) = a * b * (u * u) * ((91 / 92 : ℝ)⁻¹ * (91 / 92 : ℝ)⁻¹) by grind, e]
    grind

theorem ipb_dd {j : Nat} (hj : j < 4) : ipb j (dh (nuV s c)) (dh (nuV s c))
    = (16476570255361 / 16476570255360) * (16476570255361 / 16476570255360) * (92 / (91 * 472433829120)) * (nn s c j : ℝ) := by
  rw [ipb, ← sum_nu hj, ← sumTo_mul_left]
  exact sumTo_congr (fun t _ => by rw [dh, (div_sv _ _).2]; grind)

theorem ipb_xd {j : Nat} (hj : j < 4) (x : Nat → Int) : ipb j (xh x) (dh (nuV s c))
    = (16476570255361 / 16476570255360) / 472433829120
      * ((ipv (E2E.polys (fun n => x (2816 * j + n))) (nu (part 5 20) (c j) s) : Int) : ℝ) := by
  rw [ipb, ← sum_xnu hj, ← sumTo_mul_left]
  exact sumTo_congr (fun t _ => by rw [dh, xh, (div_sv _ _).1]; grind)

theorem tht_eq {j : Nat} (hj : j < 4) (x : Nat → Int) : tht (nuV s c) j x
    = 16476570255361 / 16476570255360 * th (nTh s c j x)
      - 16476570255361 / 16476570255360 / 16476570255360 * ((nn s c j : ℝ) / (2 * 472433829120)) := by
  rw [tht, ipb_dd hj, ipb_xd hj, th, nTh, sixSigmaTheta, Ring.intCast_mul, Ring.intCast_add, Ring.intCast_mul,
    Ring.intCast_neg, castN, castN, r2, nn]
  grind

theorem theta_eq_th (j : Nat) (x : Nat → Int) : Nonce.θ (part 5 20) c s x j = th (nTh s c j x) := by
  rw [Nonce.θ, RealForm.theta_eq, th, nTh]
  congr 3; funext i; unfold xA E2E.polys; congr 1; funext n; rw [Nat.add_assoc]

theorem nn_range (hk : KeyTest small 16 s) (hc : ∀ j, j < 4 → E2E.Passing (c j)) {j : Nat} (hj : j < 4) :
    (0 : ℝ) ≤ (nn s c j : ℝ) ∧ (nn s c j : ℝ) ≤ 1290406800 := by
  obtain ⟨⟨n, h1, h2⟩, h3⟩ := hc j hj
  have a := (shift_bound small (Or.inl rfl) s (c j) n hk h2 h1 h3).1
  have b : vartheta * vartheta * (boundB small * boundB small) * 472433829120 ≤ ((1290406800 : Int) : Rat) := by
    decide +kernel
  have d : nn s c j ≤ 1290406800 := Rat.intCast_le_intCast.1 (Rat.le_trans a b)
  have e := icast_le _ _ d
  rw [castN] at e
  exact ⟨OrderedRing.nonneg_intCast_of_nonneg _ (sumTo_nonneg (fun _ _ => ip_self_nonneg _)), e⟩

theorem near (hk : KeyTest small 16 s) (hc : ∀ j, j < 4 → E2E.Passing (c j)) {j : Nat} (hj : j < 4) (x : Nat → Int) :
    Near (nTh s c j x) (tht (nuV s c) j x) := by
  have := nn_range hk hc hj
  exact ⟨_, by grind, by grind, tht_eq hj x⟩

theorem mgf_tht (t : Nat → ℝ) : blockR (fun x => exp (sumTo 4 (fun j => t j * tht (nuV s c) j x)))
    ≤ exp (sumTo 4 (fun j => (κ * (t j * t j) - t j) * (16476570255361 / 16476570255360 * (16476570255361 / 16476570255360)
      * ((nn s c j : ℝ) / (2 * 472433829120))))) := by
  have a := theta_mgf_le (part 5 20) c s mgfFacts (fun j => t j * (16476570255361 / 16476570255360))
  have b := mul_le_left (Std.le_of_lt (exp_pos (sumTo 4 (fun j => -(t j * (16476570255361 / 16476570255360 / 16476570255360
    * ((nn s c j : ℝ) / (2 * 472433829120)))))))) a
  rw [← mean_block.smul, ← exp_add, ← sumTo_add] at b
  refine Std.le_trans (Std.le_of_eq ?_) (Std.le_trans b (Std.le_of_eq ?_))
  · congr 1; funext x
    rw [← exp_add, ← sumTo_add]; congr 1
    exact sumTo_congr (fun j hj => by rw [tht_eq hj, theta_eq_th]; grind)
  · congr 1
    exact sumTo_congr (fun j _ => by rw [Nonce.β, nn]; grind)

theorem sum_upd (n m : Nat) (hm : m < n) (F : Nat → ℝ → ℝ) (t : Nat → ℝ) (a : ℝ) :
    sumTo n (fun j => F j (upd t m a j)) = sumTo n (fun j => F j (t j)) + (F m a - F m (t m)) := by
  rw [← sumTo_single n m (fun j => if j = m then F m a - F m (t m) else 0) hm (fun i _ h => if_neg h) |>.trans (if_pos rfl),
    ← sumTo_add]
  exact sumTo_congr (fun j _ => by
    unfold upd
    by_cases e : j = m
    · rw [if_pos e, if_pos e, e]; grind
    · rw [if_neg e, if_neg e]; grind)

theorem prod_mean {α : Type} {E : (α → ℝ) → ℝ} (h : Mean E) (n : Nat) (T : Nat → α → ℝ) (ψ : Nat → ℝ → ℝ)
    (hψ : ∀ t : Nat → ℝ, E (fun x => exp (sumTo n (fun j => t j * T j x))) ≤ exp (sumTo n (fun j => ψ j (t j))))
    (h0 : ∀ j, ψ j 0 = 0) {a b c1 c2 q : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : ∀ j, j < n → 1 + a * exp (ψ j c1) + b * exp (ψ j c2) ≤ q) (m : Nat) (hm : m ≤ n) :
    ∀ t : Nat → ℝ, (∀ j, j < m → t j = 0) →
      E (fun x => prodTo m (fun j => 1 + a * exp (c1 * T j x) + b * exp (c2 * T j x)) * exp (sumTo n (fun j => t j * T j x)))
        ≤ q ^ m * exp (sumTo n (fun j => ψ j (t j))) := by
  induction m with
  | zero =>
    intro t _
    simp only [prodTo_zero, Semiring.one_mul, Semiring.pow_zero]
    exact hψ t
  | succ m ih =>
    intro t ht
    have tm := ht m (by omega)
    have u : ∀ d : ℝ, ∀ j, j < m → upd t m d j = 0 := fun d j hj => by
      unfold upd; rw [if_neg (by omega)]; exact ht j (by omega)
    have i0 := ih (by omega) t (fun j hj => ht j (by omega))
    have i1 := mul_le_left ha (ih (by omega) (upd t m c1) (u c1))
    have i2 := mul_le_left hb (ih (by omega) (upd t m c2) (u c2))
    rw [sum_upd n m (by omega) ψ, tm, h0, exp_add, ← h.smul] at i1 i2
    have e : (fun x => prodTo (m + 1) (fun j => 1 + a * exp (c1 * T j x) + b * exp (c2 * T j x)) * exp (sumTo n (fun j => t j * T j x)))
        = fun x => (prodTo m (fun j => 1 + a * exp (c1 * T j x) + b * exp (c2 * T j x)) * exp (sumTo n (fun j => t j * T j x))
          + a * (prodTo m (fun j => 1 + a * exp (c1 * T j x) + b * exp (c2 * T j x)) * exp (sumTo n (fun j => upd t m c1 j * T j x))))
          + b * (prodTo m (fun j => 1 + a * exp (c1 * T j x) + b * exp (c2 * T j x)) * exp (sumTo n (fun j => upd t m c2 j * T j x))) := by
      funext x
      rw [prodTo_succ, sum_upd n m (by omega) (fun j d => d * T j x), sum_upd n m (by omega) (fun j d => d * T j x), tm,
        exp_add, exp_add, show c1 * T m x - 0 * T m x = c1 * T m x by grind, show c2 * T m x - 0 * T m x = c2 * T m x by grind]
      grind
    have k := hq m (by omega)
    have p1 := mul_nonneg' ha (Std.le_of_lt (exp_pos (ψ m c1)))
    have p2 := mul_nonneg' hb (Std.le_of_lt (exp_pos (ψ m c2)))
    have w := mul_nonneg' (pow_nonneg' (a := q) (by grind) m) (Std.le_of_lt (exp_pos (sumTo n (fun j => ψ j (t j)))))
    have k2 := mul_le_left w k
    rw [e, h.add, h.add, Semiring.pow_succ]
    rw [show ψ m c1 - 0 = ψ m c1 by grind] at i1
    rw [show ψ m c2 - 0 = ψ m c2 by grind] at i2
    grind

theorem mass (hk : KeyTest small 16 s) (hc : ∀ j, j < 4 → E2E.Passing (c j)) :
    blockR (fun x => prodTo 4 (fun j => 1 + Cwb * exp (173 * tht (nuV s c) j x) + Cl * exp (-152 * tht (nuV s c) j x)))
      ≤ 1 + epsW := by
  have h := prod_mean mean_block 4 (fun j x => tht (nuV s c) j x)
    (fun j t => (κ * (t * t) - t) * (16476570255361 / 16476570255360 * (16476570255361 / 16476570255360)
      * ((nn s c j : ℝ) / (2 * 472433829120)))) (fun t => mgf_tht t) (fun j => by grind)
    (a := Cwb) (b := Cl) (c1 := 173) (c2 := -152) (q := 1 + 54 / 10 ^ 23) (by unfold Cwb; grind) (by unfold Cl; grind)
    (fun j hj => by
      have r := nn_range hk hc hj
      have a := exp_le_exp (show (κ * (173 * 173) - 173) * (16476570255361 / 16476570255360 * (16476570255361 / 16476570255360)
        * ((nn s c j : ℝ) / (2 * 472433829120))) ≤ 4064 / 100 by unfold κ; grind)
      have b := exp_le_exp (show (κ * (-152 * -152) - -152) * (16476570255361 / 16476570255360 * (16476570255361 / 16476570255360)
        * ((nn s c j : ℝ) / (2 * 472433829120))) ≤ 32 by unfold κ; grind)
      have := num_m1; have := num_m2
      unfold Cwb Cl; grind) 4 (Nat.le_refl 4) (fun _ => 0) (fun _ _ => rfl)
  rw [sumTo_eq_zero (fun j _ => by grind), exp_zero] at h
  refine Std.le_trans (Std.le_of_eq ?_) (Std.le_trans h (by unfold epsW; grind))
  congr 1; funext x
  rw [sumTo_eq_zero (fun j _ => by grind), exp_zero, Semiring.mul_one]

open Classical in
theorem okmass (hk : KeyTest small 16 s) (hc : ∀ j, j < 4 → E2E.Passing (c j)) {j : Nat} (hj : j < 4) :
    blockR (fun x => 1 - iv (okT s c j x)) ≤ 1 / 2 ^ 300 := by
  have a := theta_mgf_le (part 5 20) c s mgfFacts (fun i => if i = j then -400 else 0)
  rw [sumTo_single 4 j _ hj (fun i _ h => by rw [if_neg h]; grind), if_pos rfl] at a
  have b := mean_block.mono (fun x => 1 - iv (okT s c j x))
    (fun x => exp (-440) * exp (sumTo 4 (fun i => (if i = j then -400 else 0) * Nonce.θ (part 5 20) c s x i))) (fun x => by
      rw [sumTo_single 4 j _ hj (fun i _ h => by rw [if_neg h]; grind), if_pos rfl, theta_eq_th, ← exp_add]
      by_cases e : okT s c j x
      · have := exp_pos (-440 + -400 * th (nTh s c j x))
        rw [iv_true e]; grind
      · have t := th_le (show nTh s c j x ≤ -3118063272192 by unfold okT at e; omega)
        rw [Ring.intCast_neg, castN] at t
        have := add_one_le_exp (-440 + -400 * th (nTh s c j x))
        rw [iv_false e]; grind)
  rw [mean_block.smul] at b
  have d := mul_le_left (Std.le_of_lt (exp_pos (-440))) a
  rw [← exp_add] at d
  have r := nn_range hk hc hj
  have e := exp_le_two_pow (y := -440 + (κ * (-400 * -400) - -400) * Nonce.β (part 5 20) c s j) 300 (by
    rw [Noise.cast_lit 300, Nonce.β]; unfold κ; unfold nn at r; grind)
  exact Std.le_trans b (Std.le_trans d e)

end TestAux

variable {s : Nat → NP Int} {c : Nat → NP Int}
open TestAux

theorem adm_nuV (hk : KeyTest small 16 s) (hc : ∀ j, j < 4 → E2E.Passing (c j)) : Adm (nuV s c) := by
  refine ⟨⟨fun i hi => by rw [nuV, if_neg (by omega)], fun i => ?_⟩, fun j hj => ?_⟩
  · by_cases hi : i < 11264
    · have r := (nn_range hk hc (j := i / 2816) (by omega)).2
      have t := term_le_sum 2816 (fun t => ((nuV s c (2816 * (i / 2816) + t) : Int) : ℝ) * ((nuV s c (2816 * (i / 2816) + t) : Int) : ℝ))
        (fun _ _ => sq_nonneg' _) (k := i % 2816) (by omega)
      rw [sum_nu (by omega), show 2816 * (i / 2816) + i % 2816 = i by omega, ← Ring.intCast_mul] at t
      have u : nuV s c i * nuV s c i ≤ 1290406800 :=
        OrderedRing.le_of_intCast_le_intCast (R := ℝ) _ _ (by rw [castN]; exact Std.le_trans t r)
      generalize nuV s c i = a at *
      apply Nat.le_of_not_lt; intro h
      have := Nat.mul_le_mul (Nat.le_of_lt h) (Nat.le_of_lt h)
      have := Int.natAbs_mul_self (a := a)
      omega
    · rw [nuV, if_neg hi]; decide
  · have r := nn_range hk hc hj
    rw [ipb_dd hj, Bh2]; grind

theorem testSide (hk : KeyTest small 16 s) (hc : ∀ j, j < 4 → E2E.Passing (c j)) :
    ∃ Cw, TestSide (nuV s c) pv (accA s c) (okT s c) Cw := by
  classical
  refine ⟨fun v => CwF v, ?_, ?_, ?_, ?_, ?_, fun v => CwF_nonneg v, CwF_avg, mass hk hc, fun j hj => okmass hk hc hj⟩
  · intro v _; rw [pv, RealForm.ofRat_accP, pmax]; exact p_range v
  · intro j v x; rw [accA, RealForm.ofRat_accP]; exact Noise.accP_bounds _ _ _
  · intro j v x hj _ h; rw [accA, pv, RealForm.ofRat_accP, RealForm.ofRat_accP]; exact up1 v (near hk hc hj x) h
  · intro j v x hj _; rw [accA, pv, RealForm.ofRat_accP, RealForm.ofRat_accP]
    exact lowW1 v (near hk hc hj x) (Noise.iv_nonneg _) (fun h => iv_true h)
  · intro j v x hj _; rw [accA, pv, RealForm.ofRat_accP, RealForm.ofRat_accP]
    exact lowH1 v (near hk hc hj x) (Noise.iv_nonneg _) (fun h => iv_true h)

end Rej
