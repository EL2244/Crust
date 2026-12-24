import Model.Sign.Noise
import Model.Sign.Accept
set_option linter.unusedSectionVars false
namespace Sig.Noise
open Lean.Grind Sig.Accept

attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

section
variable {K : Type _} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

def p0 (p : ParamSet) (lam : K) (v : Int) : K := cE lam * sumTo 𝐏ₙ (fun t => iv (InV p v t) * lam ^ t)

def accP (p : ParamSet) (n v : Int) : K := expE (fun e => iv (InV p v ((n + e) % 𝐏)))

theorem expE_mul_right (c : K) (G : Nat → K) : expE (fun e => G e * c) = expE G * c := by
  unfold expE
  rw [avgVec_congr 12 (fun U _ => avgVec_mul_right c 4 (fun V => G (noiseE U V))), avgVec_mul_right]

attribute [local irreducible] expE

theorem accP_bounds (p : ParamSet) (n v : Int) : (0 : K) ≤ accP p n v ∧ accP p n v ≤ (1 : K) := by
  have a := expE_le (G := fun _ => (0 : K)) (H := fun e => iv (InV p v ((n + e) % 𝐏))) (fun e => iv_nonneg _)
  have b := expE_le (H := fun _ => (1 : K)) (G := fun e => iv (InV p v ((n + e) % 𝐏)))
    (fun e => by unfold iv; split <;> grind)
  rw [expE_const] at a b
  exact ⟨a, b⟩

theorem reindex (B M : Nat) (n : Int) (g : Int → K) (hg : ∀ t : Int, ¬ (0 ≤ t ∧ t < M) → g t = 0) :
    sumTo B (fun j => g (n + j)) = sumTo M (fun t => g t * iv (n ≤ t ∧ (t : Int) < n + B)) := by
  have h1 : sumTo B (fun j => g (n + j)) = sumTo B (fun j => sumTo M (fun t => g t * iv ((t : Int) = n + j))) := by
    apply sumTo_congr; intro j _
    by_cases c : 0 ≤ n + j ∧ n + j < M
    · have e : (((n + j).toNat : Nat) : Int) = n + j := by omega
      rw [sumTo_single M (n + j).toNat _ (by omega)
        (fun i _ hne => by unfold iv; rw [if_neg (by omega), Semiring.mul_zero])]
      unfold iv; rw [if_pos e, e, Semiring.mul_one]
    · rw [hg _ c, sumTo_eq_zero (fun i hi => by unfold iv; rw [if_neg (by omega), Semiring.mul_zero])]
  rw [h1, sumTo_comm]
  apply sumTo_congr; intro t _
  rw [sumTo_mul_left]; congr 1
  by_cases c : n ≤ t ∧ (t : Int) < n + B
  · rw [sumTo_single B ((t : Int) - n).toNat _ (by omega) (fun i _ hne => by unfold iv; exact if_neg (by omega))]
    unfold iv; rw [if_pos c, if_pos (by omega)]
  · rw [sumTo_eq_zero (fun i hi => by unfold iv; exact if_neg (by omega))]
    exact (if_neg c).symm

theorem zpow_neg_nat {a : K} (h : a ≠ 0) (k : Nat) : a ^ (-(k : Int)) = a⁻¹ ^ k := by
  rw [Field.zpow_neg, Field.zpow_natCast]
  have := pow_mul_inv_pow h k
  rw [CommSemiring.mul_comm] at this
  exact (Field.eq_inv_of_mul_eq_one this).symm

theorem zpow_pos' {a : K} (h : 0 < a) (n : Int) : 0 < a ^ n := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [Field.zpow_natCast]; exact pow_pos' h m
  · rw [zpow_neg_nat (by grind)]; exact pow_pos' (inv_pos' h) m

theorem zpow_neg_mono {lam : K} (h : IsExpUnit lam) {a b : Int} (hab : a ≤ b) : lam ^ (-a) ≤ lam ^ (-b) := by
  have e : -b = -a + -(((b - a).toNat : Nat) : Int) := by omega
  rw [e, Field.zpow_add h.ne, zpow_neg_nat h.ne]
  have := mul_le_left (Std.le_of_lt (zpow_pos' h.pos (-a))) (one_le_pow' h.one_le_inv (b - a).toNat)
  rwa [Semiring.mul_one] at this

def wV (p : ParamSet) (lam : K) (v t : Int) : K := iv (InV p v t) * lam ^ t.toNat

theorem wV_nonneg {lam : K} (h : IsExpUnit lam) (p : ParamSet) (v t : Int) : 0 ≤ wV p lam v t :=
  mul_nonneg' (iv_nonneg _) (Std.le_of_lt (pow_pos' h.pos _))

theorem wV_zero (lam : K) (p : ParamSet) (v t : Int) (h : ¬ (0 ≤ t ∧ t < (𝐏ₙ : Nat))) : wV p lam v t = 0 := by
  unfold wV iv
  rw [if_neg (fun c => h ⟨c.1, by have := c.2.1; omega⟩), Semiring.zero_mul]

theorem no_wrap (p : ParamSet) (v : Int) {n : Int} (h1 : p.whi - 𝐏 ≤ n) (h2 : n ≤ p.wlo + 𝐏 - (𝛀 + 4 * 𝐉 : Nat))
    {j : Nat} (hj : j < 𝛀 + 4 * 𝐉) : InV p v ((n + j) % 𝐏) ↔ InV p v (n + j) := by
  constructor
  · intro h
    have w := inV_window p v _ h
    unfold InWindow at w
    have e : (n + j) % 𝐏 = n + j := by omega
    rwa [e] at h
  · intro h
    have a := h.1
    have b := h.2.1
    have e : (n + j) % 𝐏 = n + j := by omega
    rwa [e]

theorem term_eq {lam : K} (h : IsExpUnit lam) (p : ParamSet) (v n : Int) (j : Nat) :
    lam ^ j * iv (InV p v (n + j)) = lam ^ (-n) * wV p lam v (n + j) := by
  unfold wV iv
  split
  · next c =>
    have a := c.1
    have e : (j : Int) = -n + (((n + j).toNat : Nat) : Int) := by omega
    rw [← Field.zpow_natCast lam j, e, Field.zpow_add h.ne, Field.zpow_natCast, ← e]; grind
  · grind

theorem p0_eq (p : ParamSet) (lam : K) (v : Int) : p0 p lam v = cE lam * sumTo 𝐏ₙ (fun t => wV p lam v t) := rfl

theorem accept_upper_gen {lam : K} (h : IsExpUnit lam) (p : ParamSet) (v : Int) {n : Int} {c : K} (hc : 0 ≤ c)
    (hm : ∀ j : Nat, massE j ≤ c * lam ^ j)
    (h1 : p.whi - 𝐏 ≤ n) (h2 : n ≤ p.wlo + 𝐏 - (𝛀 + 4 * 𝐉 : Nat)) :
    accP p n v ≤ c * sumTo 𝐏ₙ (fun t => wV p lam v t) * lam ^ (-n) := by
  unfold accP
  rw [expE_sum]
  have a : sumTo (𝛀 + 4 * 𝐉) (fun j => (massE j : K) * iv (InV p v ((n + j) % 𝐏))) ≤
      sumTo (𝛀 + 4 * 𝐉) (fun j => c * lam ^ (-n) * wV p lam v (n + j)) := by
    apply sumTo_le; intro j hj
    have e : (iv (InV p v ((n + j) % 𝐏)) : K) = iv (InV p v (n + j)) := by
      unfold iv; simp only [no_wrap p v h1 h2 hj]
    have := mul_le_right (iv_nonneg (InV p v (n + j))) (hm j)
    rw [Semiring.mul_assoc, term_eq h, ← Semiring.mul_assoc] at this
    rw [e]; exact this
  rw [sumTo_mul_left, reindex _ 𝐏ₙ n _ (wV_zero lam p v)] at a
  have b : sumTo 𝐏ₙ (fun t => wV p lam v t * iv (n ≤ t ∧ (t : Int) < n + (𝛀 + 4 * 𝐉 : Nat))) ≤
      sumTo 𝐏ₙ (fun t => wV p lam v t) := by
    apply sumTo_le; intro t _
    have := wV_nonneg h p v t
    unfold iv; split <;> grind
  have d := mul_le_left (mul_nonneg' hc (Std.le_of_lt (zpow_pos' h.pos (-n)))) b
  have := Std.le_trans a d
  grind

theorem geom_window (lam : K) {a b M : Nat} (hab : a ≤ b) (hb : b ≤ M) :
    (1 - lam) * sumTo M (fun t => iv (a ≤ t ∧ t < b) * lam ^ t) = lam ^ a - lam ^ b := by
  obtain ⟨k, rfl⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  obtain ⟨l, rfl⟩ : ∃ l, M = a + k + l := ⟨M - (a + k), by omega⟩
  rw [sumTo_split, sumTo_split,
    sumTo_eq_zero (n := a) (fun i hi => by unfold iv; rw [if_neg (by omega), Semiring.zero_mul]),
    sumTo_eq_zero (n := l) (fun i hi => by unfold iv; rw [if_neg (by omega), Semiring.zero_mul]),
    sumTo_congr (n := k) (g := fun i => lam ^ a * lam ^ i)
      (fun i hi => by unfold iv; rw [if_pos (by omega), Semiring.one_mul, Semiring.pow_add]),
    sumTo_mul_left, Semiring.pow_add]
  have := geom_sum lam k
  grind

def kap (lam : K) : K := cE lam * (1 - lam)⁻¹
def kapIv : Iv := scEIv.mul ((Iv.one.sub lamIv).inv.mul (Iv.ratio 1 sixσ²))

theorem one_sub_pos {lam : K} (h : IsExpUnit lam) : 0 < 1 - lam :=
  Iv.mem_pos (Iv.sub_mem Iv.one_mem (lam_mem h) (by decide +kernel)) (by decide +kernel)

theorem kap_mem {lam : K} (h : IsExpUnit lam) : kapIv.mem (kap lam) := by
  have a := Iv.sub_mem Iv.one_mem (lam_mem h) (by decide +kernel)
  have b := Iv.mul_mem (scE_mem h) (Iv.mul_mem (Iv.inv_mem a (by decide +kernel)) (Iv.ratio_mem 1 (b := sixσ²) (by decide)))
  have e : kap lam = 2834602974720 * cE lam * ((1 - lam)⁻¹ * (((1 : Nat) : K) / ((sixσ² : Nat) : K))) := by
    unfold kap; rw [cast_one, cast_lit sixσ²]
    generalize (1 - lam)⁻¹ = u
    grind
  rw [e]; exact b

theorem cE_window {lam : K} (h : IsExpUnit lam) {a b M : Nat} (hab : a ≤ b) (hb : b ≤ M) :
    cE lam * sumTo M (fun t => iv (a ≤ t ∧ t < b) * lam ^ t) = kap lam * (lam ^ a - lam ^ b) := by
  have c := Field.mul_inv_cancel (a := 1 - lam) (by have := one_sub_pos h; grind)
  rw [← geom_window lam hab hb]; unfold kap
  generalize sumTo M _ = S
  generalize 1 - lam = u at *
  grind

theorem p0_between {lam : K} (h : IsExpUnit lam) {p : ParamSet} (hp : WindowOK p) (v : Int) :
    kap lam * (lam ^ (p.wlo.toNat + 2 ^ 37 - 1) - lam ^ (p.whi.toNat - 2 ^ 37 + 1)) ≤ p0 p lam v ∧
    p0 p lam v ≤ kap lam * (lam ^ p.wlo.toNat - lam ^ p.whi.toNat) := by
  have ⟨w1, w2, w3⟩ := hp
  have cp := Std.le_of_lt (cE_pos h)
  rw [← cE_window h (M := 𝐏ₙ) (by omega) (by omega), ← cE_window h (M := 𝐏ₙ) (by omega) (by omega)]
  unfold p0
  constructor
  · apply mul_le_left cp
    apply sumTo_le; intro t _
    apply mul_le_right (Std.le_of_lt (pow_pos' h.pos t))
    by_cases c : p.wlo.toNat + 2 ^ 37 - 1 ≤ t ∧ t < p.whi.toNat - 2 ^ 37 + 1
    · unfold iv; rw [if_pos c, if_pos (inner_window_inV p hp v t (by omega) (by omega))]; exact Std.le_refl _
    · have z : (iv (p.wlo.toNat + 2 ^ 37 - 1 ≤ t ∧ t < p.whi.toNat - 2 ^ 37 + 1) : K) = 0 := if_neg c
      rw [z]; exact iv_nonneg _
  · apply mul_le_left cp
    apply sumTo_le; intro t _
    apply mul_le_right (Std.le_of_lt (pow_pos' h.pos t))
    by_cases c : InV p v t
    · have w := inV_window p v t c
      unfold InWindow at w
      unfold iv; rw [if_pos c, if_pos (by omega)]; exact Std.le_refl _
    · have z : (iv (InV p v t) : K) = 0 := if_neg c
      rw [z]; exact iv_nonneg _

def innerIv (p : ParamSet) : Iv :=
  kapIv.mul ((lamIv.pow (p.wlo.toNat + 2 ^ 37 - 1)).sub (lamIv.pow (p.whi.toNat - 2 ^ 37 + 1)))
def outerIv (p : ParamSet) : Iv := kapIv.mul ((lamIv.pow p.wlo.toNat).sub (lamIv.pow p.whi.toNat))

def Checks (p : ParamSet) (lo hi : Nat) : Prop :=
  (lamIv.pow (p.whi.toNat - 2 ^ 37 + 1)).hi ≤ (lamIv.pow (p.wlo.toNat + 2 ^ 37 - 1)).lo ∧
  (lamIv.pow p.whi.toNat).hi ≤ (lamIv.pow p.wlo.toNat).lo ∧
  lo * SC ≤ (innerIv p).lo * 10000 ∧ (outerIv p).hi * 10000 ≤ hi * SC ∧
  ((outerIv p).mul (muIv.pow (p.wlo.toNat - 4 * 𝐉 + 10 ^ 6))).hi * 1000 ≤ 979 * SC ∧
  (kapIv.mul (lamIv.pow p.wlo.toNat)).hi * 1000 ≤ 686 * SC ∧ 4 * 𝐉 ≤ p.wlo.toNat

instance (p : ParamSet) (lo hi : Nat) : Decidable (Checks p lo hi) := by unfold Checks; infer_instance

theorem checks_small : Checks small 5754 6065 := by decide +kernel
theorem checks_large : Checks large 5169 5455 := by decide +kernel
theorem checks_lop32 : Checks lop32 6321 6657 := by decide +kernel
theorem checks_lop128 : Checks lop128 5368 5662 := by decide +kernel

theorem of_checks {lam : K} (h : IsExpUnit lam) {p : ParamSet} (hp : WindowOK p) {lo hi : Nat}
    (c : Checks p lo hi) (v : Int) :
    ((lo : K) ≤ 10000 * p0 p lam v ∧ 10000 * p0 p lam v ≤ (hi : K)) ∧
    (∀ n : Int, n ≤ p.wlo - (4 * 𝐉 : Nat) + 10 ^ 6 → p0 p lam v * lam ^ (-n) ≤ 979 / 1000) ∧
    kap lam * lam ^ p.wlo.toNat ≤ 686 / 1000 := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := c
  have ⟨b1, b2⟩ := p0_between h hp v
  have mi := Iv.mul_mem (kap_mem h) (Iv.sub_mem (Iv.pow_mem (lam_mem h) _) (Iv.pow_mem (lam_mem h) _) c1)
  have mo := Iv.mul_mem (kap_mem h) (Iv.sub_mem (Iv.pow_mem (lam_mem h) _) (Iv.pow_mem (lam_mem h) _) c2)
  have d3 := Iv.ratio_le mi c3
  have d4 := Iv.le_ratio mo c4
  have d5 := Iv.le_ratio (Iv.mul_mem mo (Iv.pow_mem (mu_mem h) _)) c5
  have d6 := Iv.le_ratio (Iv.mul_mem (kap_mem h) (Iv.pow_mem (lam_mem h) _)) c6
  have p0n : 0 ≤ p0 p lam v := Std.le_trans (Iv.mem_nonneg mi) b1
  rw [cast_lit 10000] at d3 d4
  rw [cast_lit 1000, cast_lit 979] at d5
  rw [cast_lit 1000, cast_lit 686] at d6
  refine ⟨⟨by grind, by grind⟩, fun n hn => ?_, by grind⟩
  have m := zpow_neg_mono h (a := n) (b := ((p.wlo.toNat - 4 * 𝐉 + 10 ^ 6 : Nat) : Int)) (by omega)
  rw [zpow_neg_nat h.ne] at m
  have := mul_le_mul4 p0n b2 (Std.le_of_lt (zpow_pos' h.pos (-n))) m
  grind

theorem p0_range {lam : K} (h : IsExpUnit lam) (v : Int) :
    (5754 / 10000 ≤ p0 small lam v ∧ p0 small lam v ≤ 6065 / 10000) ∧
    (5169 / 10000 ≤ p0 large lam v ∧ p0 large lam v ≤ 5455 / 10000) ∧
    (6321 / 10000 ≤ p0 lop32 lam v ∧ p0 lop32 lam v ≤ 6657 / 10000) ∧
    (5368 / 10000 ≤ p0 lop128 lam v ∧ p0 lop128 lam v ≤ 5662 / 10000) := by
  have a := (of_checks h (windowOK_of_listed (Or.inl rfl)) checks_small v).1
  have b := (of_checks h (windowOK_of_listed (Or.inr (Or.inl rfl))) checks_large v).1
  have c := (of_checks h (windowOK_of_listed (Or.inr (Or.inr (Or.inl rfl)))) checks_lop32 v).1
  have d := (of_checks h (windowOK_of_listed (Or.inr (Or.inr (Or.inr rfl)))) checks_lop128 v).1
  rw [cast_lit, cast_lit] at a b c d
  grind

theorem IsExp.unit_zpow {E : K → K} (h : IsExp E) (n : Int) :
    E (-xU) ^ (-n) = E ((n : K) / (6 * 472433829120)) := by
  have ne := h.unit.ne
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · have a := h.mul_neg (((m : Int) : K) / (6 * 472433829120))
    have b := h.unit_pow m
    rw [Field.zpow_neg, Field.zpow_natCast, b]
    rw [show -(((m : Int) : K) / (6 * 472433829120)) = -(m : K) / 2834602974720 by
      rw [Ring.intCast_natCast]; grind] at a
    exact (Field.eq_inv_of_mul_eq_one a).symm
  · rw [Int.neg_neg, Field.zpow_natCast, h.unit_pow m, Ring.intCast_neg, Ring.intCast_natCast]
    congr 1; grind

end

end Sig.Noise
