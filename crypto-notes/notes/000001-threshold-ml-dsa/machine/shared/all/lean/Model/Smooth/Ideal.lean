import Model.Smooth.GS
import Model.Smooth.ThetaNum
import Model.Sign.Stock
import Model.Smooth.Ideal1
set_option linter.unusedSectionVars false
namespace Sm
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo tsum th G exp ones

open Sig.Assemble (Rq ofInts toq)

def IsSub (T : Nat → Nat) : Prop := Supp 256 T ∧ ∀ i, i < 256 → T i < 2
def ev (k : Nat) (y : Nat → Int) : Fq := NP.slot Stock.ζ k (ofInts y)
def InI (T : Nat → Nat) (y : Nat → Int) : Prop := ∀ k, k < 256 → T k = 1 → ev k y = 0
noncomputable def pI (T : Nat → Nat) (t : ℝ) : ℝ := mass 256 (fun _ => t) (fun _ => 0) (InI T)

variable {T : Nat → Nat} {t t' : ℝ}

theorem ones_le (hT : IsSub T) : ones 256 T ≤ 256 := ones_le' hT.2
theorem ev_congr (k : Nat) {y z : Nat → Int} (h : ∀ i, i < 256 → y i = z i) : ev k y = ev k z := by
  unfold ev; rw [Assemble.ofInts_congr (fun j hj => by rw [h j hj])]
theorem ev_add (k : Nat) (y z : Nat → Int) : ev k (fun i => y i + z i) = ev k y + ev k z := by
  have e : ofInts (fun i => y i + z i) = ofInts y + ofInts z := NP.ext_coeff (fun j hj => by
    show _ = (ofInts y).coeff j + (ofInts z).coeff j
    unfold ofInts
    rw [NP.coeff_ofCoeffs _ hj, NP.coeff_ofCoeffs _ hj, NP.coeff_ofCoeffs _ hj, Ring.intCast_add])
  unfold ev; rw [e, (NP.isHom_slot Stock.ζ_pow_256 k).map_add]
theorem ev_sub (k : Nat) (y z : Nat → Int) : ev k (fun i => y i - z i) = ev k y - ev k z := by
  have e := ev_add k (fun i => y i - z i) z
  rw [ev_congr k (y := fun i => y i - z i + z i) (z := y) (fun i _ => by omega)] at e
  rw [e]; grind
theorem ofInts_coeff (x : NP Int) : ofInts x.coeff = toq x := NP.ext_coeff (fun j hj => by
  unfold ofInts; rw [NP.coeff_ofCoeffs _ hj]; rfl)
theorem ev_mul (k : Nat) (x z : NP Int) : ev k (x * z).coeff = ev k x.coeff * ev k z.coeff := by
  unfold ev
  rw [ofInts_coeff, ofInts_coeff, ofInts_coeff,
    show toq (x * z) = toq x * toq z from (NP.isHom_map NP.isHom_intCast).map_mul x z,
    (NP.isHom_slot Stock.ζ_pow_256 k).map_mul]

theorem ev_eq_pe (k m : Nat) (hm : m ≤ 256) {y : Nat → Int} (hy : Supp m y) :
    ev k y = pe m (fun i => (y i : Fq)) (Stock.ζ ^ (2 * k + 1)) := by
  have e : ev k y = sumTo (m + (256 - m)) (fun i => (y i : Fq) * (Stock.ζ ^ (2 * k + 1)) ^ i) := by
    rw [show m + (256 - m) = 256 by omega]
    unfold ev NP.slot NP.eval ofInts
    exact sumTo_congr (fun i hi => by rw [NP.coeff_ofCoeffs _ hi])
  rw [e, sumTo_split, sumTo_eq_zero (n := 256 - m) (fun i _ => by
    rw [hy (m + i) (by omega), Ring.intCast_zero, Semiring.zero_mul]), Semiring.add_zero]
  rfl

theorem vandermonde (hT : IsSub T) {y : Nat → Int} (hy : Supp (ones 256 T) y) (h : InI T y) :
    ∀ i, y i % 𝐪 = 0 := by
  have z := zero_of_roots (fun k => Stock.ζ ^ (2 * k + 1)) 256 roots_ne T hT.2 (fun i => (y i : Fq))
    (fun k hk tk => by rw [← ev_eq_pe k _ (ones_le hT) hy]; exact h k hk tk)
  intro i
  rcases Nat.lt_or_ge i (ones 256 T) with hi | hi
  · exact (ZP.intCast_eq_zero_iff (p := 𝐪ₙ) (y i)).1 (z i hi)
  · rw [hy i hi]; rfl

local notation "ρ[" t "]" => rhoV 256 (fun _ => t) (fun _ => (0 : ℝ))

theorem pI_hasSum (ht : 0 < t) (T : Nat → Nat) : HasSum (fun y => Supp 256 y ∧ InI T y) ρ[t] (pI T t) :=
  mass_hasSum (fun _ _ => ht) _ _

theorem all_hasSum (ht : 0 < t) : HasSum (Supp 256) ρ[t] (th t 0 ^ 256) := by
  have h := total_hasSum (d := 256) (t := fun _ => t) (fun _ _ => ht) (fun _ => 0)
  rwa [prodTo_const] at h

theorem rho_nn (t : ℝ) (y : Nat → Int) : 0 ≤ ρ[t] y := Std.le_of_lt (rhoV_pos _ _ _ _)

theorem rhoV_congr (t : ℝ) {y z : Nat → Int} (h : ∀ i, i < 256 → y i = z i) : ρ[t] y = ρ[t] z :=
  prodTo_congr (fun i hi => by rw [h i hi])

theorem pI_mono (ht : 0 < t) (h : t ≤ t') : pI T t ≤ pI T t' :=
  (pI_hasSum ht T).le (pI_hasSum (by grind) T).ub (fun _ h => h) (fun _ _ =>
    prodTo_le (fun _ _ => Std.le_of_lt (rho_pos _ _)) (fun _ _ => rho_mono ht h _))

def diffP (y z : Nat → Int) : NP Int := NP.ofCoeffs (fun i => y i - z i)

theorem diffP_coeff (y z : Nat → Int) {i : Nat} (hi : i < 256) : (diffP y z).coeff i = y i - z i :=
  NP.coeff_ofCoeffs _ hi

theorem diffP_zero {y z : Nat → Int} (h : diffP y z = 0) (i : Nat) (hi : i < 256) : y i = z i := by
  have := diffP_coeff y z hi
  rw [h, show (0 : NP Int).coeff i = 0 from NP.zero_f _] at this
  omega

theorem diffP_ev (k : Nat) (y z : Nat → Int) : ev k (diffP y z).coeff = ev k y - ev k z := by
  rw [ev_congr k (fun i hi => diffP_coeff y z hi), ev_sub]

theorem diffP_ip {y z : Nat → Int} {B : Int} (h : ∀ i, i < 256 → -B ≤ y i - z i ∧ y i - z i ≤ B) :
    NP.ip (diffP y z) (diffP y z) ≤ 256 * (B * B) := by
  have := sumTo_le (n := 256) (f := fun i => (diffP y z).coeff i * (diffP y z).coeff i) (g := fun _ => B * B)
    (fun i hi => by
      have := h i hi
      rw [diffP_coeff y z hi]
      rcases Int.le_total 0 (y i - z i) with l | l
      · exact sq_le_sq_int (Or.inl ⟨l, this.2⟩)
      · have := sq_le_sq_int (a := y i - z i) (y := -B) (Or.inr ⟨this.1, l⟩)
        rwa [Int.neg_mul_neg] at this)
  rwa [sumTo_const] at this

theorem exists_short (hT : IsSub T) (B : Nat) (h : 𝐪ₙ ^ ones 256 T < (B + 1) ^ 256) :
    ∃ x : NP Int, x ≠ 0 ∧ InI T x.coeff ∧ NP.ip x x ≤ 256 * ((B : Int) * B) := by
  apply Classical.byContradiction; intro no
  let e : (Nat → Nat) → Nat → Fq := fun u k => if k < 256 ∧ T k = 1 then ev k (fun i => (u i : Int)) else 0
  have inj := (count_on T hT.2).ub.inj (T := fun u : Nat → Nat => Supp 256 u ∧ ∀ i, i < 256 → u i < B + 1) e
    (fun u _ => ⟨fun k hk => if_neg (by omega), fun k hk => by
      by_cases c : T k = 1
      · exact Or.inl c
      · exact Or.inr (if_neg (fun x => c x.2))⟩)
    (fun u u' hu hu' he => by
      apply Classical.byContradiction; intro ne
      refine no ⟨diffP (fun i => (u i : Int)) (fun i => (u' i : Int)), fun z => ne ?_, fun k hk tk => ?_, ?_⟩
      · exact hu.1.ext hu'.1 (fun i hi => by have := diffP_zero z i hi; omega)
      · have := congrFun he k
        simp only [e, hk, tk, and_self, if_true] at this
        rw [diffP_ev, this]; grind
      · exact diffP_ip (fun i hi => by have := hu.2 i hi; have := hu'.2 i hi; omega))
  have le := (count_box (B + 1) 256).least _ inj
  rw [← Semiring.natCast_pow, ← Semiring.natCast_pow] at le
  have := OrderedRing.le_of_natCast_le_natCast _ _ le
  omega

theorem addMul_lt (x : NP Int) (v z : Nat → Int) {i : Nat} (hi : i < 256) :
    addMul x v z i = v i + (x * NP.ofCoeffs z).coeff i := cut_lt _ hi

theorem addMul_mem {x : NP Int} (hI : InI T x.coeff) {v : Nat → Int} (hv : InI T v) (z : Nat → Int) :
    Supp 256 (addMul x v z) ∧ InI T (addMul x v z) :=
  ⟨supp_cut _ _, fun k hk tk => by
    rw [ev_congr k (fun i hi => addMul_lt x v z hi), ev_add, ev_mul, hv k hk tk, hI k hk tk]; grind⟩

theorem mul_neg_coeff (x : NP Int) (z : Nat → Int) (i : Nat) :
    (x * NP.ofCoeffs (fun j => - z j)).coeff i = - (x * NP.ofCoeffs z).coeff i := by
  have e : NP.ofCoeffs (fun j => - z j) = - NP.ofCoeffs z := NP.ext_coeff (fun j hj => by
    show _ = - (NP.ofCoeffs z).coeff j
    rw [NP.coeff_ofCoeffs _ hj, NP.coeff_ofCoeffs _ hj])
  rw [e, Ring.mul_neg]; rfl

noncomputable def cosetMass (T : Nat → Nat) (t : ℝ) (r : Nat → Int) : ℝ :=
  tsum (fun v => Supp 256 v ∧ InI T v) (fun v => ρ[t] (fun i => v i + r i))

theorem coset_hasSum (ht : 0 < t) {r : Nat → Int} (hr : Supp 256 r) :
    HasSum (fun v => Supp 256 v ∧ InI T v) (fun v => ρ[t] (fun i => v i + r i)) (cosetMass T t r) :=
  ((all_hasSum ht).ub.inj (T := fun v => Supp 256 v ∧ InI T v) (fun v i => v i + r i)
    (fun v hv i hi => by show v i + r i = 0; rw [hv.1 i hi, hr i hi]; rfl)
    (fun v v' _ _ e => funext fun i => by have := congrFun e i; omega)).hasSum (fun _ _ => rho_nn _ _)

theorem coset_ge (ht : 0 < t) {x : NP Int} (hI : InI T x.coeff) {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : 0 ≤ hi)
    (h : ∀ v : Nat → Int, ∃ s, HasSum (Supp 256) (fun z => ρ[t] (addMul x v z)) s ∧ lo ≤ s ∧ s ≤ hi)
    {r : Nat → Int} (hr : Supp 256 r) : pI T t * lo ≤ cosetMass T t r * hi := by
  obtain ⟨s, hs⟩ := Classical.axiomOfChoice h
  have b1 : SumLe (fun p : (Nat → Int) × (Nat → Int) => (Supp 256 p.1 ∧ InI T p.1) ∧ Supp 256 p.2)
      (fun p => ρ[t] (fun i => p.1 i + r i) * ρ[t] (addMul x p.1 p.2)) (cosetMass T t r * hi) :=
    SumLe.sigma (S := fun v => Supp 256 v ∧ InI T v) (T := fun _ => Supp 256)
      (F := fun v z => ρ[t] (fun i => v i + r i) * ρ[t] (addMul x v z))
      (g := fun v => ρ[t] (fun i => v i + r i) * hi)
      (fun v _ => ((hs v).1.ub.trans (hs v).2.2).mul_left (rho_nn _ _)) ((coset_hasSum ht hr).mul_right hhi).ub
  have b2 := b1.inj (T := fun p : (Nat → Int) × (Nat → Int) => (Supp 256 p.1 ∧ InI T p.1) ∧ Supp 256 p.2)
    (fun p => (addMul x p.1 p.2, fun j => - p.2 j))
    (fun p hp => ⟨addMul_mem hI hp.1.2 _, fun j hj => by show - p.2 j = 0; rw [hp.2 j hj]; rfl⟩)
    (fun p p' hp hp' e => by
      have e2 : p.2 = p'.2 := funext fun j => by have := congrFun (congrArg Prod.snd e) j; simp only at this; omega
      have e1 : p.1 = p'.1 := hp.1.1.ext hp'.1.1 (fun i hi => by
        have := congrFun (congrArg Prod.fst e) i
        simp only at this
        rw [addMul_lt _ _ _ hi, addMul_lt _ _ _ hi, e2] at this
        omega)
      exact Prod.ext e1 e2)
  have b3 : SumLe (fun p : (Nat → Int) × (Nat → Int) => (Supp 256 p.1 ∧ InI T p.1) ∧ Supp 256 p.2)
      (fun p => ρ[t] p.1 * ρ[t] (addMul x (fun i => p.1 i + r i) p.2)) (cosetMass T t r * hi) :=
    b2.mono (fun _ h => h) (fun p _ => by
      show _ ≤ ρ[t] (fun i => addMul x p.1 p.2 i + r i) * ρ[t] (addMul x (addMul x p.1 p.2) (fun j => - p.2 j))
      rw [rhoV_congr t (y := addMul x (addMul x p.1 p.2) (fun j => - p.2 j)) (z := p.1) (fun i hi => by
          rw [addMul_lt _ _ _ hi, addMul_lt _ _ _ hi, mul_neg_coeff]; omega),
        rhoV_congr t (y := fun i => addMul x p.1 p.2 i + r i) (z := addMul x (fun i => p.1 i + r i) p.2) (fun i hi => by
          show addMul x p.1 p.2 i + r i = _
          rw [addMul_lt _ _ _ hi, addMul_lt _ _ _ hi]; omega), CommSemiring.mul_comm]
      exact Std.le_refl _)
  have b4 := (hasSum_sigma (S := fun u => Supp 256 u ∧ InI T u) (T := fun _ => Supp 256)
    (F := fun u z => ρ[t] u * ρ[t] (addMul x (fun i => u i + r i) z))
    (fun u _ => (hs (fun i => u i + r i)).1.mul_left (rho_nn t u))).1
    (b3.hasSum (fun _ _ => Noise.mul_nonneg' (rho_nn _ _) (rho_nn _ _)))
  exact Std.le_trans (((pI_hasSum ht T).mul_right hlo).le b4.ub (fun _ h => h)
    (fun u _ => Noise.mul_le_left (rho_nn t u) (hs _).2.1)) b3.tsum_le

theorem cosets_le (hT : IsSub T) (ht : 0 < t) :
    SumLe (fun u : Nat → Nat => Supp (ones 256 T) u ∧ ∀ i, i < ones 256 T → u i < 𝐪ₙ)
      (fun u => cosetMass T t (fun i => (u i : Int))) (th t 0 ^ 256) := by
  have m := ones_le hT
  have sup : ∀ u : Nat → Nat, Supp (ones 256 T) u → Supp 256 (fun i => (u i : Int)) := fun u hu i hi => by
    show (u i : Int) = 0; rw [hu i (by omega)]; rfl
  have b := (all_hasSum ht).ub.inj
    (T := fun p : (Nat → Nat) × (Nat → Int) =>
      (Supp (ones 256 T) p.1 ∧ ∀ i, i < ones 256 T → p.1 i < 𝐪ₙ) ∧ (Supp 256 p.2 ∧ InI T p.2))
    (fun p i => p.2 i + (p.1 i : Int))
    (fun p hp i hi => by show p.2 i + (p.1 i : Int) = 0; rw [hp.2.1 i hi, hp.1.1 i (by omega)]; rfl)
    (fun p p' hp hp' e => by
      have ei : ∀ i, p.2 i + (p.1 i : Int) = p'.2 i + (p'.1 i : Int) := fun i => congrFun e i
      have v := vandermonde hT (y := fun i => (p.1 i : Int) - (p'.1 i : Int))
        (fun i hi => by show (p.1 i : Int) - (p'.1 i : Int) = 0; rw [hp.1.1 i hi, hp'.1.1 i hi]; rfl)
        (fun k hk tk => by
          rw [ev_congr k (z := fun i => p'.2 i - p.2 i) (fun i _ => by have := ei i; omega), ev_sub,
            hp.2.2 k hk tk, hp'.2.2 k hk tk]; grind)
      have e1 : p.1 = p'.1 := hp.1.1.ext hp'.1.1 (fun i hi => by
        have := v i; have := hp.1.2 i hi; have := hp'.1.2 i hi; omega)
      exact Prod.ext e1 (funext fun i => by have := ei i; rw [e1] at this; omega))
  have c := (hasSum_sigma (S := fun u : Nat → Nat => Supp (ones 256 T) u ∧ ∀ i, i < ones 256 T → u i < 𝐪ₙ)
    (T := fun _ v => Supp 256 v ∧ InI T v) (F := fun u v => ρ[t] (fun i => v i + (u i : Int)))
    (fun u hu => coset_hasSum ht (sup u hu.1))).1 (b.hasSum (fun _ _ => rho_nn _ _))
  exact c.ub.trans b.tsum_le

theorem lt_of_lt_of_le' {a b c : ℝ} (h1 : a < b) (h2 : b ≤ c) : a < c := by grind

theorem cancel_D {Q p D a b θ : ℝ} (Dp : 0 < D) (k : Q * (p * (D * a)) ≤ D * b * θ) : Q * p * a ≤ θ * b := by
  apply Noise.le_of_mul_le Dp; grind

theorem pI_smooth (hT : IsSub T) (ht : 0 < t) (x : NP Int) (hx : x ≠ 0) (hI : InI T x.coeff) {M e : ℝ}
    (hM : ((NP.ip x x : Int) : ℝ) ≤ M) (he : eps (t / M) ≤ e) (he1 : e ≤ 1) :
    (𝐪ₙ : ℝ) ^ ones 256 T * pI T t * (1 - e) ^ 256 ≤ th t 0 ^ 256 * (1 + e) ^ 256 := by
  have m := ones_le hT
  have hM0 : 0 < M := lt_of_lt_of_le' (OrderedRing.pos_intCast_of_pos (R := ℝ) _ (ip_pos x hx)) hM
  have tM := div_pos' ht hM0
  have e0 := eps_nonneg tM
  have small : ∀ {ε e : ℝ}, 0 ≤ ε → ε ≤ e → e ≤ 1 →
      0 ≤ 1 - e ∧ 0 ≤ 1 + e ∧ 1 - e ≤ 1 - ε ∧ 0 ≤ 1 + ε ∧ 1 + ε ≤ 1 + e := fun _ _ _ => by grind
  obtain ⟨f1, f2, f3, f4, f5⟩ := small e0 he he1
  obtain ⟨D, hD, h⟩ := mul_flat x hx ht hM (Std.le_trans he he1)
  have Dp : 0 < D := lt_of_lt_of_le' (Noise.pow_pos' (G_pos tM) 256) hD
  have l1 := Noise.mul_le_left (Std.le_of_lt Dp) (pow_le_pow_left' f1 f3 256)
  have u1 := Noise.mul_le_left (Std.le_of_lt Dp) (pow_le_pow_left' f4 f5 256)
  have hlo := Noise.mul_nonneg' (Std.le_of_lt Dp) (pow_nonneg' f1 256)
  have hhi := Noise.mul_nonneg' (Std.le_of_lt Dp) (pow_nonneg' f2 256)
  have p0 := (pI_hasSum ht T).nonneg
  exact cancel_D Dp (((count_box 𝐪ₙ (ones 256 T)).mul_right (Noise.mul_nonneg' p0 hlo)).le
    ((cosets_le hT ht).mul_left hhi) (fun _ h => h) (fun u hu => by
      have := coset_ge ht hI hlo hhi (fun v => by
        obtain ⟨s, a, b, c⟩ := h v
        exact ⟨s, a, Std.le_trans l1 b, Std.le_trans c u1⟩) (r := fun i => (u i : Int))
        (fun i hi => by show (u i : Int) = 0; rw [hu.1 i (by omega)]; rfl)
      rw [Semiring.one_mul, CommSemiring.mul_comm (D * (1 + e) ^ 256)]; exact this))

theorem pow_facts {e : ℝ} (h0 : 0 ≤ e) (h : e * 134217728 ≤ 1) :
    e ≤ 1 ∧ 0 ≤ 1 - e ∧ 0 ≤ 1 + e ∧ 3 / 4 ≤ ((1 - e) ^ 256) ^ 4 ∧ ((1 + e) ^ 256) ^ 4 ≤ 3 / 2 := by
  have c : ((256 * 4 : Nat) : ℝ) = 1024 := Noise.cast_lit 1024
  have h1 : e ≤ 1 := by grind
  have h2 : 2 * (((256 * 4 : Nat) : ℝ) * e) ≤ 1 := by rw [c]; grind
  have h3 : 0 ≤ 1 - e ∧ 0 ≤ 1 + e := by grind
  have a := one_sub_pow_ge h0 h1 (256 * 4)
  have b := one_add_pow_le h0 (256 * 4) h2
  rw [Noise.pow_mul', c] at a b
  refine ⟨h1, h3.1, h3.2, ?_⟩
  generalize ((1 - e) ^ 256) ^ 4 = A at *
  generalize ((1 + e) ^ 256) ^ 4 = B at *
  grind

theorem square_out {Q g a w b κ N : ℝ} (Q0 : 0 ≤ Q) (g0 : 0 ≤ g) (a0 : 0 ≤ a) (kp : 0 < κ) (N0 : 0 ≤ N)
    (s1 : g * g = κ) (s2 : w * w = κ * N) (a1 : 3 / 4 ≤ a ^ 4) (b1 : b ^ 4 ≤ 3 / 2)
    (c3 : Q * (g * a) * a ≤ w * b * b) : Q ^ 2 ≤ 2 * N := by
  have n0 := Noise.mul_nonneg' (Noise.mul_nonneg' Q0 (Noise.mul_nonneg' g0 a0)) a0
  have c4 := Noise.mul_le_mul4 n0 c3 n0 c3
  have c5 := Noise.mul_le_left (Noise.mul_nonneg' (Std.le_of_lt kp) (Noise.mul_nonneg' Q0 Q0)) a1
  have c6 := Noise.mul_le_left (Noise.mul_nonneg' (Std.le_of_lt kp) N0) b1
  have f1 : Q * (g * a) * a * (Q * (g * a) * a) = κ * (Q * Q) * a ^ 4 := by rw [← s1]; grind
  have f2 : w * b * b * (w * b * b) = κ * N * b ^ 4 := by rw [← s2]; grind
  rw [f1, f2] at c4
  have c7 := Std.le_trans c5 (Std.le_trans c4 c6)
  apply Noise.le_of_mul_le kp
  clear f1 f2 s1 s2 c3 c4 c5 c6 n0 a1 b1
  grind

theorem zero_mem (T : Nat → Nat) : InI T (fun _ => 0) := fun k _ _ => by
  have := ev_sub k (fun _ => 0) (fun _ => 0)
  rw [ev_congr k (y := fun _ => (0 : Int) - 0) (z := fun _ => 0) (fun _ _ => rfl)] at this
  grind

theorem addMul_inj {x : NP Int} (hx : x ≠ 0) (v : Nat → Int) {z z' : Nat → Int} (hz : Supp 256 z) (hz' : Supp 256 z')
    (e : addMul x v z = addMul x v z') : z = z' := by
  have b : diffP z z' = NP.ofCoeffs z - NP.ofCoeffs z' := NP.ext_coeff (fun j hj => by
    show _ = (NP.ofCoeffs z).coeff j - (NP.ofCoeffs z').coeff j
    rw [diffP_coeff _ _ hj, NP.coeff_ofCoeffs _ hj, NP.coeff_ofCoeffs _ hj])
  have d : x * diffP z z' = 0 := NP.ext_coeff (fun i hi => by
    have a : addMul x v z i = addMul x v z' i := congrFun e i
    rw [addMul_lt _ _ _ hi, addMul_lt _ _ _ hi] at a
    rw [b, show x * (NP.ofCoeffs z - NP.ofCoeffs z') = x * NP.ofCoeffs z - x * NP.ofCoeffs z' by grind,
      show (0 : NP Int).coeff i = 0 from NP.zero_f _]
    show (x * NP.ofCoeffs z).coeff i - (x * NP.ofCoeffs z').coeff i = 0
    omega)
  exact hz.ext hz' (diffP_zero ((NP_domain _ _ d).resolve_left hx))

theorem short_lower (hT : IsSub T) (x : NP Int) (hx : x ≠ 0) (hI : InI T x.coeff) :
    𝐪 ^ (2 * ones 256 T) ≤ 2 * NP.ip x x ^ 256 := by
  have ip := ip_pos x hx
  have M1 : (1 : ℝ) ≤ ((NP.ip x x : Int) : ℝ) := by
    have := OrderedRing.nonneg_intCast_of_nonneg (R := ℝ) (NP.ip x x - 1) (by omega)
    rw [Ring.intCast_sub, Ring.intCast_one] at this
    exact OrderedAdd.sub_nonneg_iff.1 this
  have one : (0 : ℝ) < 1 := OrderedRing.zero_lt_one
  have e0 := eps_nonneg one
  have e1 := eps_le_pow (t := 1) 1 (by omega) (by rw [Noise.cast_one]; exact Std.le_refl _)
  rw [show ((2 ^ (27 * 1) : Nat) : ℝ) = 134217728 from Noise.cast_lit 134217728] at e1
  obtain ⟨p1, p2, p3, a1, b1⟩ := pow_facts e0 e1
  apply OrderedRing.le_of_intCast_le_intCast (R := ℝ)
  rw [Ring.intCast_mul, Ring.intCast_pow, Ring.intCast_pow, show ((2 : Int) : ℝ) = 2 from Ring.intCast_ofNat 2,
    show ((𝐪 : Int) : ℝ) = (𝐪ₙ : ℝ) from Ring.intCast_natCast 𝐪ₙ, Nat.mul_comm, Noise.pow_mul']
  generalize hM : ((NP.ip x x : Int) : ℝ) = M at *
  have Mp : 0 < M := lt_of_lt_of_le' one M1
  have MM : M / M = 1 := by
    rw [Field.div_eq_mul_inv]; exact Field.mul_inv_cancel (fun z => by rw [z] at Mp; exact Std.lt_irrefl Mp)
  have e2 := eps_anti one M1
  have sm := pI_smooth hT Mp x hx hI (M := M) (e := eps 1) (by rw [hM]; exact Std.le_refl _)
    (by rw [MM]; exact Std.le_refl _) p1
  obtain ⟨D, hD, h⟩ := mul_flat x hx (M := M) Mp (by rw [hM]; exact Std.le_refl _) (by rw [MM]; exact p1)
  obtain ⟨s, hs, lo, -⟩ := h (fun _ => 0)
  rw [MM] at hD lo
  have le := hs.least _ ((pI_hasSum Mp T).ub.inj (T := Supp 256) (fun z => addMul x (fun _ => 0) z)
    (fun z _ => addMul_mem hI (zero_mem T) z) (fun z z' hz hz' e => addMul_inj hx _ hz hz' e))
  have g1 := G_pos one
  have gM := G_pos Mp
  have a0 := pow_nonneg' p2 256
  have b0 := pow_nonneg' p3 256
  have Q0 := pow_nonneg' (Noise.cast_nonneg (K := ℝ) 𝐪ₙ) (ones 256 T)
  have t1 : th M 0 ^ 256 ≤ G M ^ 256 * (1 + eps 1) ^ 256 := by
    rw [← CommSemiring.mul_pow]
    apply pow_le_pow_left' (Std.le_of_lt (th_pos Mp 0))
    rw [th_zero Mp]; exact Noise.mul_le_left (Std.le_of_lt gM) (OrderedAdd.add_le_right 1 e2)
  have s1 : G 1 ^ 256 * G 1 ^ 256 = kappa ^ 256 := by rw [← CommSemiring.mul_pow, G_sq one, Semiring.mul_one]
  have s2 : G M ^ 256 * G M ^ 256 = kappa ^ 256 * M ^ 256 := by
    rw [← CommSemiring.mul_pow, G_sq Mp, CommSemiring.mul_pow]
  have c1 := Std.le_trans (Noise.mul_le_right a0 hD) (Std.le_trans lo le)
  have c2 := Noise.mul_le_right a0 (Noise.mul_le_left Q0 c1)
  exact square_out Q0 (pow_nonneg' (Std.le_of_lt g1) 256) a0 (Noise.pow_pos' kappa_pos 256)
    (pow_nonneg' (Std.le_of_lt Mp) 256) s1 s2 a1 b1 (Std.le_trans c2 (Std.le_trans sm (Noise.mul_le_right b0 t1)))

theorem pI_box (hT : IsSub T) (ht : 0 < t) (b : Nat) (hb : 0 < b)
    (h : 2 * (256 * ((b - 1) * (b - 1))) ^ 256 < 𝐪ₙ ^ (2 * ones 256 T)) :
    pI T t ≤ (1 + th (t / ((b : ℝ) * (b : ℝ))) (1 / 2)) ^ 256 := by
  have bp := Noise.cast_pos (K := ℝ) hb
  have sp := div_pos' ht (Noise.mul_pos' bp bp)
  have a := sumLe_prodTo (α := Int) 256 (S := fun _ => All) (f := fun _ => boxW (t / ((b : ℝ) * (b : ℝ))))
    (s := fun _ => 1 + th (t / ((b : ℝ) * (b : ℝ))) (1 / 2)) (fun _ _ _ _ => boxW_nonneg _ _) (fun _ _ => boxW_sum sp)
  rw [prodTo_const] at a
  have c := a.inj (T := fun y : Nat → Int => Supp 256 y ∧ InI T y) (fun y => cut 256 (fun i => boxOf b (y i)))
    (fun y _ => ⟨supp_cut _ _, fun _ _ => trivial⟩) (fun y y' hy hy' e => by
      apply Classical.byContradiction; intro ne
      have nz : diffP y y' ≠ 0 := fun z => ne (hy.1.ext hy'.1 (diffP_zero z))
      have l := short_lower hT _ nz (fun k hk tk => by rw [diffP_ev, hy.2 k hk tk, hy'.2 k hk tk]; grind)
      have u := diffP_ip (y := y) (z := y') (B := ((b - 1 : Nat) : Int)) (fun i hi => by
        have e1 : cut 256 (fun i => boxOf b (y i)) i = cut 256 (fun i => boxOf b (y' i)) i := congrFun e i
        rw [cut_lt _ hi, cut_lt _ hi] at e1
        have s1 := boxOf_spec hb (y i)
        have s2 := boxOf_spec hb (y' i)
        rw [e1] at s1
        omega)
      have p := (int_pow_le (Int.le_of_lt (ip_pos _ nz)) u 256).2
      have h' : ((2 * (256 * ((b - 1) * (b - 1))) ^ 256 : Nat) : Int) < ((𝐪ₙ ^ (2 * ones 256 T) : Nat) : Int) :=
        Int.ofNat_lt.2 h
      rw [Int.natCast_mul, Int.natCast_pow, Int.natCast_pow, Int.natCast_mul, Int.natCast_mul] at h'
      have l2 : ((𝐪ₙ : Nat) : Int) ^ (2 * ones 256 T) ≤ 2 * NP.ip (diffP y y') (diffP y y') ^ 256 := l
      have p2 : NP.ip (diffP y y') (diffP y y') ^ 256
          ≤ (((256 : Nat) : Int) * (((b - 1 : Nat) : Int) * ((b - 1 : Nat) : Int))) ^ 256 := p
      generalize ((𝐪ₙ : Nat) : Int) ^ (2 * ones 256 T) = A at *
      generalize NP.ip (diffP y y') (diffP y y') ^ 256 = B at *
      generalize (((256 : Nat) : Int) * (((b - 1 : Nat) : Int) * ((b - 1 : Nat) : Int))) ^ 256 = C at *
      omega)
  exact (pI_hasSum ht T).le c (fun _ h => h) (fun y _ =>
    prodTo_le (fun _ _ => Std.le_of_lt (rho_pos _ _)) (fun i hi => by rw [cut_lt _ hi]; exact rho_le_boxW ht hb _))

end Sm
