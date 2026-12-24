import Model.Sign.Avg
set_option linter.unusedSectionVars false
namespace Sig.Noise
open Lean.Grind

attribute [local instance] Semiring.natCast Ring.intCast

/-- specs/moulin-signing.md, section 5.1: th_0..12. -/
def th (i : Nat) : Nat :=
  [35171044321101, 35157716557195, 35131061056156, 35077750268263, 34971130405929,
   34757904388039, 34331561979729, 33479753327689, 31783118078596, 28444844837152,
   22182373592940, 14379542418763, 2514429550063].getD i 0

scoped notation "𝐍" => (70368744177664 : Nat)
/-- specs/moulin-signing.md, section 5.1: E = ∑_{i=0}^{10} 2^{31+i} [U_i < th_i] + 2^42 ([U_11 < th_11] + [U_11 < th_12]) + ∑_{j=0}^{3} V_j. -/
def noiseE (U V : Nat → Nat) : Nat :=
  sumTo 11 (fun i => 2 ^ (31 + i) * iv (U i < th i)) +
    2 ^ 42 * (iv (U 11 < th 11) + iv (U 11 < th 12)) + sumTo 4 V

def digits : List Nat → (Nat → Nat) → Nat
  | [], U => iv (U 0 < th 11) + iv (U 0 < th 12)
  | t :: ts, U => iv (U 0 < t) + 2 * digits ts (fun i => U (i + 1))

def lowTh : List Nat := [th 0, th 1, th 2, th 3, th 4, th 5, th 6, th 7, th 8, th 9, th 10]

def sumV : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | m + 1, V => V 0 + sumV m (fun i => V (i + 1))

theorem noiseE_eq (U V : Nat → Nat) : noiseE U V = 𝐉 * digits lowTh U + sumV 4 V := by
  simp only [noiseE, sumTo, digits, lowTh, sumV, Nat.zero_add, Nat.reduceAdd, Nat.reducePow]
  omega

theorem iv_le_one (p : Prop) [Decidable p] : (iv p : Nat) ≤ 1 := by unfold iv; split <;> omega

theorem digits_lt : ∀ (ts : List Nat) (U : Nat → Nat), digits ts U < 3 * 2 ^ ts.length := by
  intro ts
  induction ts with
  | nil =>
    intro U
    have := iv_le_one (U 0 < th 11); have := iv_le_one (U 0 < th 12)
    simp only [digits, List.length_nil]; omega
  | cons t ts ih =>
    intro U
    have := iv_le_one (U 0 < t); have := ih (fun i => U (i + 1))
    simp only [digits, List.length_cons, Nat.pow_succ]; omega

theorem sumV_le {V : Nat → Nat} (h : InRange 𝐉 4 V) : sumV 4 V ≤ 4 * 𝐉 - 4 := by
  have := h 0 (by omega); have := h 1 (by omega); have := h 2 (by omega); have := h 3 (by omega)
  simp only [sumV, Nat.zero_add, Nat.reduceAdd]; omega

theorem noiseE_le (U : Nat → Nat) {V : Nat → Nat} (h : InRange 𝐉 4 V) : noiseE U V ≤ 𝛀 + 3 * 𝐉 - 4 := by
  have h1 : digits lowTh U < 6144 := digits_lt lowTh U
  have h2 := sumV_le h
  rw [noiseE_eq]; omega

attribute [local irreducible] sumTo

section
variable {K : Type _} [Field K] [LE K] [LT K] [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [OrderedRing K]

/-- The mean of G(E) over twelve numbers U_0, …, U_11 of 46 bits and four numbers V_0, …, V_3 of 31 bits,
all from fresh bits (specs/moulin-signing.md, section 5.1), that is, independent and uniform. -/
def expE (G : Nat → K) : K := avgVec 𝐍 12 (fun U => avgVec 𝐉 4 (fun V => G (noiseE U V)))

/-- The mass of E at j. -/
def massE (j : Nat) : K := expE (fun e => iv (e = j))

/-- The exact law of the digits: a product of the chances th/2^46. -/
def pD : List Nat → Nat → K
  | [], d => if d = 0 then ((𝐍 - th 11 : Nat) : K) / (𝐍 : Nat) else if d = 1 then ((th 11 - th 12 : Nat) : K) / (𝐍 : Nat)
      else if d = 2 then (th 12 : K) / (𝐍 : Nat) else 0
  | t :: ts, d => (if d % 2 = 1 then (t : K) / (𝐍 : Nat) else ((𝐍 - t : Nat) : K) / (𝐍 : Nat)) * pD ts (d / 2)

theorem top_law {N a b : Nat} (h1 : b ≤ a) (h2 : a ≤ N) (G : Nat → K) :
    avg N (fun u => G (iv (u < a) + iv (u < b))) =
      ((N - a : Nat) : K) / N * G 0 + ((a - b : Nat) : K) / N * G 1 + (b : K) / N * G 2 := by
  have e : avg N (fun u => G (iv (u < a) + iv (u < b))) =
      avg N (fun u => (if u < b then G 2 - G 1 else 0) + (if u < a then G 1 else G 0)) := by
    apply avg_congr; intro u _
    unfold iv
    by_cases c1 : u < b
    · have c2 : u < a := by omega
      simp only [c1, c2, if_true]; grind
    · by_cases c2 : u < a
      · simp only [c1, c2, if_true, if_false]; grind
      · simp only [c1, c2, if_false]; grind
  rw [e, avg_add, avg_threshold (show b ≤ N by omega), avg_threshold h2, cast_sub h1]
  simp only [Field.div_eq_mul_inv]; grind

theorem digits_law : ∀ (ts : List Nat), (∀ t ∈ ts, t ≤ 𝐍) → ∀ G : Nat → K,
    avgVec 𝐍 (ts.length + 1) (fun U => G (digits ts U)) = sumTo (3 * 2 ^ ts.length) (fun d => pD ts d * G d) := by
  intro ts
  induction ts with
  | nil =>
    intro _ G
    show avg 𝐍 (fun u => G (iv (u < th 11) + iv (u < th 12))) = sumTo (0 + 1 + 1 + 1) _
    rw [top_law (by decide) (by decide), sumTo_succ, sumTo_succ, sumTo_succ, sumTo_zero]
    simp only [pD, if_true, Nat.reduceEqDiff, if_false]
    grind
  | cons t ts ih =>
    intro h G
    have ht : t ≤ 𝐍 := h t (by simp)
    have ih' := ih (fun t' h' => h t' (by simp [h']))
    show avg 𝐍 (fun u => avgVec 𝐍 (ts.length + 1) (fun U => G (iv (u < t) + 2 * digits ts U))) = _
    have e1 : avg 𝐍 (fun u => avgVec 𝐍 (ts.length + 1) (fun U => G (iv (u < t) + 2 * digits ts U))) =
        avg 𝐍 (fun u => if u < t then sumTo (3 * 2 ^ ts.length) (fun d => pD ts d * G (1 + 2 * d))
          else sumTo (3 * 2 ^ ts.length) (fun d => pD ts d * G (0 + 2 * d))) := by
      apply avg_congr; intro u _
      rw [ih' (fun d => G (iv (u < t) + 2 * d))]
      unfold iv; split <;> rfl
    rw [e1, avg_threshold ht, ← sumTo_mul_left, ← sumTo_mul_left, ← sumTo_add,
      show 3 * 2 ^ (t :: ts).length = 3 * 2 ^ ts.length * 2 by rw [List.length_cons, Nat.pow_succ]; omega,
      sumTo_mul_index (3 * 2 ^ ts.length) 2]
    apply sumTo_congr; intro d _
    rw [show (2 : Nat) = 0 + 1 + 1 from rfl, sumTo_succ, sumTo_succ, sumTo_zero]
    have a1 : (d * (0 + 1 + 1) + 0) % 2 = 0 := by omega
    have a2 : (d * (0 + 1 + 1) + 0) / 2 = d := by omega
    have a3 : (d * (0 + 1 + 1) + (0 + 1)) % 2 = 1 := by omega
    have a4 : (d * (0 + 1 + 1) + (0 + 1)) / 2 = d := by omega
    have a5 : d * (0 + 1 + 1) + 0 = 0 + (0 + 1 + 1) * d := by omega
    have a6 : d * (0 + 1 + 1) + (0 + 1) = 1 + (0 + 1 + 1) * d := by omega
    simp only [pD, a1, a2, a3, a4, if_true, Nat.zero_ne_one, if_false]
    rw [a5, a6]; grind

theorem lowTh_lt : ∀ t ∈ lowTh, t < 𝐍 := by decide

theorem expE_eq (G : Nat → K) :
    expE G = sumTo 6144 (fun d => pD lowTh d * avgVec 𝐉 4 (fun V => G (𝐉 * d + sumV 4 V))) := by
  have h := digits_law (K := K) lowTh (fun t ht => Nat.le_of_lt (lowTh_lt t ht))
    (fun d => avgVec 𝐉 4 (fun V => G (𝐉 * d + sumV 4 V)))
  unfold expE
  simp only [noiseE_eq]
  exact h

theorem expE_congr {G H : Nat → K} (h : ∀ e, e ≤ 𝛀 + 3 * 𝐉 - 4 → G e = H e) : expE G = expE H :=
  avgVec_congr 12 (fun U _ => avgVec_congr 4 (fun _ hV => h _ (noiseE_le U hV)))

theorem expE_const (c : K) : expE (fun _ => c) = c := by
  unfold expE
  rw [avgVec_const (by decide), avgVec_const (by decide)]

theorem expE_le {G H : Nat → K} (h : ∀ e, G e ≤ H e) : expE G ≤ expE H :=
  avgVec_le 12 (fun _ _ => avgVec_le 4 (fun _ _ => h _))

theorem massE_zero {j : Nat} (h : 𝛀 + 3 * 𝐉 - 4 < j) : (massE j : K) = 0 := by
  unfold massE
  rw [expE_congr (H := fun _ => 0), expE_const]
  intro e he
  unfold iv; rw [if_neg (by omega)]

theorem expE_sum (G : Nat → K) : expE G = sumTo (𝛀 + 4 * 𝐉) (fun j => massE j * G j) := by
  have h1 : expE G = expE (fun e => sumTo (𝛀 + 4 * 𝐉) (fun j => iv (e = j) * G j)) := by
    apply expE_congr; intro e he
    rw [sumTo_single _ e _ (by omega)]
    · unfold iv; rw [if_pos rfl]; grind
    · intro i _ hne; unfold iv; rw [if_neg (fun h => hne h.symm)]; grind
  rw [h1]
  unfold expE
  rw [avgVec_congr 12 (fun U _ => avgVec_sumTo _ 4 (fun j V => iv (noiseE U V = j) * G j)), avgVec_sumTo]
  apply sumTo_congr; intro j _
  unfold massE expE
  rw [← avgVec_mul_right]
  exact avgVec_congr 12 (fun U _ => avgVec_mul_right _ 4 _)

/-- x = 1/6σ². -/
def xU : K := 1 / 2834602974720

/-- λ lies between the Taylor polynomials of degree 3 and 2 of e^(-x) at x = 1/6σ².  In the reals
λ = e^(-1/6σ²) does (alternating series; IsExp.unit below derives it from e^(x+y) = e^x e^y and 1 + x ≤ e^x). -/
structure IsExpUnit (lam : K) : Prop where
  lower : 1 - xU + xU ^ 2 / 2 - xU ^ 3 / 6 ≤ lam
  upper : lam ≤ 1 - xU + xU ^ 2 / 2

def lamIv : Iv :=
  ⟨(Iv.ratio (6 * sixσ² ^ 3 + 3 * sixσ² - 6 * sixσ² ^ 2 - 1) (6 * sixσ² ^ 3)).lo,
   (Iv.ratio (2 * sixσ² ^ 2 + 1 - 2 * sixσ²) (2 * sixσ² ^ 2)).hi⟩

theorem lam_mem {lam : K} (h : IsExpUnit lam) : lamIv.mem lam := by
  have a := (Iv.ratio_mem (K := K) (6 * sixσ² ^ 3 + 3 * sixσ² - 6 * sixσ² ^ 2 - 1) (b := 6 * sixσ² ^ 3)
    (by decide)).1
  have b := (Iv.ratio_mem (K := K) (2 * sixσ² ^ 2 + 1 - 2 * sixσ²) (b := 2 * sixσ² ^ 2) (by decide)).2
  have e1 : ((6 * sixσ² ^ 3 + 3 * sixσ² - 6 * sixσ² ^ 2 - 1 : Nat) : K) / ((6 * sixσ² ^ 3 : Nat) : K) =
      1 - xU + xU ^ 2 / 2 - xU ^ 3 / 6 := by
    simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, cast_lit, xU]; grind
  have e2 : ((2 * sixσ² ^ 2 + 1 - 2 * sixσ² : Nat) : K) / ((2 * sixσ² ^ 2 : Nat) : K) =
      1 - xU + xU ^ 2 / 2 := by
    simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, cast_lit, xU]; grind
  rw [e1] at a; rw [e2] at b
  exact ⟨Std.le_trans a (mul_le_left (cast_nonneg _) h.lower),
    Std.le_trans (mul_le_left (cast_nonneg _) h.upper) b⟩

theorem IsExpUnit.pos {lam : K} (h : IsExpUnit lam) : 0 < lam := Iv.mem_pos (lam_mem h) (by decide +kernel)
theorem IsExpUnit.ne {lam : K} (h : IsExpUnit lam) : lam ≠ 0 := by have := h.pos; grind

def muIv : Iv := lamIv.inv
theorem mu_mem {lam : K} (h : IsExpUnit lam) : muIv.mem lam⁻¹ := Iv.inv_mem (lam_mem h) (by decide +kernel)

theorem IsExpUnit.one_le_inv {lam : K} (h : IsExpUnit lam) : 1 ≤ lam⁻¹ := by
  have := Iv.ratio_le (mu_mem h) (a := 1) (b := 1) (by decide +kernel)
  rw [cast_one] at this; grind

def muJIv : Iv := muIv.pow 𝐉
theorem muJ_mem {lam : K} (h : IsExpUnit lam) : muJIv.mem (lam⁻¹ ^ 𝐉) := Iv.pow_mem (mu_mem h) _

def rD : List Nat → Nat → K
  | [], d => if d = 0 then 1 else if d = 1 then ((th 11 - th 12 : Nat) : K) / ((𝐍 - th 11 : Nat) : K)
      else (th 12 : K) / ((𝐍 - th 11 : Nat) : K)
  | t :: ts, d => (if d % 2 = 1 then (t : K) / ((𝐍 - t : Nat) : K) else 1) * rD ts (d / 2)

theorem div_mul_div {a b c : K} (hb : b ≠ 0) : a / c = b / c * (a / b) := by
  have := Field.mul_inv_cancel hb
  simp only [Field.div_eq_mul_inv]; grind

theorem pD_eq : ∀ (ts : List Nat), (∀ t ∈ ts, t < 𝐍) → ∀ d, d < 3 * 2 ^ ts.length →
    (pD ts d : K) = pD ts 0 * rD ts d := by
  intro ts
  induction ts with
  | nil =>
    intro _ d hd
    have hb := cast_ne (K := K) (a := 𝐍 - th 11) (by decide)
    have : d = 0 ∨ d = 1 ∨ d = 2 := by simp at hd; omega
    rcases this with rfl | rfl | rfl
    · simp only [pD, rD, if_true]; grind
    · simp only [pD, rD, if_true, Nat.reduceEqDiff, if_false]; exact div_mul_div hb
    · simp only [pD, rD, if_true, Nat.reduceEqDiff, if_false]; exact div_mul_div hb
  | cons t ts ih =>
    intro h d hd
    have ht : t < 𝐍 := h t (by simp)
    have hb := cast_ne (K := K) (a := 𝐍 - t) (by omega)
    have ih' := ih (fun t' h' => h t' (by simp [h'])) (d / 2)
      (by rw [List.length_cons, Nat.pow_succ] at hd; omega)
    have e := div_mul_div (a := (t : K)) (c := ((𝐍 : Nat) : K)) hb
    simp only [pD, rD, Nat.zero_mod, Nat.zero_div, Nat.zero_ne_one, if_false]
    rw [ih']
    split
    · rw [e]; grind
    · grind

theorem pD_zero_pos : ∀ (ts : List Nat), (∀ t ∈ ts, t < 𝐍) → (0 : K) < pD ts 0 := by
  intro ts
  have hN := inv_pos' (cast_pos (K := K) (a := 𝐍) (by decide))
  induction ts with
  | nil =>
    intro _
    simp only [pD, if_true, Field.div_eq_mul_inv]
    exact mul_pos' (cast_pos (by decide)) hN
  | cons t ts ih =>
    intro h
    have ht : t < 𝐍 := h t (by simp)
    simp only [pD, Nat.zero_mod, Nat.zero_div, Nat.zero_ne_one, if_false, Field.div_eq_mul_inv]
    exact mul_pos' (mul_pos' (cast_pos (by omega)) hN) (ih (fun t' h' => h t' (by simp [h'])))

def ratioIv : List Nat → Iv → Iv
  | [], M => (Iv.one.hull ((Iv.ratio (th 11 - th 12) (𝐍 - th 11)).mul M)).hull
      ((Iv.ratio (th 12) (𝐍 - th 11)).mul (M.mul M))
  | t :: ts, M => (Iv.one.hull ((Iv.ratio t (𝐍 - t)).mul M)).mul (ratioIv ts (M.mul M))

theorem ratio_mem : ∀ (ts : List Nat), (∀ t ∈ ts, t < 𝐍) → ∀ (M : Iv) (x : K), M.mem x →
    ∀ d, d < 3 * 2 ^ ts.length → (ratioIv ts M).mem (rD ts d * x ^ d) := by
  intro ts
  induction ts with
  | nil =>
    intro _ M x hx d hd
    have : d = 0 ∨ d = 1 ∨ d = 2 := by simp at hd; omega
    rcases this with rfl | rfl | rfl
    · simp only [rD, if_true, Semiring.pow_zero, Semiring.mul_one]
      exact Iv.hull_left (Iv.hull_left Iv.one_mem)
    · simp only [rD, if_true, Nat.reduceEqDiff, if_false, Semiring.pow_one]
      exact Iv.hull_left (Iv.hull_right (Iv.mul_mem (Iv.ratio_mem _ (by decide)) hx))
    · simp only [rD, Nat.reduceEqDiff, if_false, Semiring.pow_two]
      exact Iv.hull_right (Iv.mul_mem (Iv.ratio_mem _ (by decide)) (Iv.mul_mem hx hx))
  | cons t ts ih =>
    intro h M x hx d hd
    have ht : t < 𝐍 := h t (by simp)
    have ih' := ih (fun t' h' => h t' (by simp [h'])) (M.mul M) (x * x) (Iv.mul_mem hx hx) (d / 2)
      (by rw [List.length_cons, Nat.pow_succ] at hd; omega)
    have e2 : (x * x) ^ (d / 2) = x ^ (2 * (d / 2)) := by rw [pow_mul', Semiring.pow_two]
    simp only [rD, ratioIv]
    split
    · next hodd =>
      have e3 : x ^ d = x * (x * x) ^ (d / 2) := by
        rw [e2]; conv => lhs; rw [show d = 2 * (d / 2) + 1 by omega, Semiring.pow_succ]
        grind
      have := Iv.mul_mem (Iv.hull_right (I := Iv.one) (Iv.mul_mem (Iv.ratio_mem t (b := 𝐍 - t) (by omega)) hx)) ih'
      have e4 : (t : K) / ((𝐍 - t : Nat) : K) * rD ts (d / 2) * x ^ d =
          (t : K) / ((𝐍 - t : Nat) : K) * x * (rD ts (d / 2) * (x * x) ^ (d / 2)) := by rw [e3]; grind
      rw [e4]; exact this
    · next hev =>
      have e3 : x ^ d = (x * x) ^ (d / 2) := by rw [e2, show 2 * (d / 2) = d by omega]
      have := Iv.mul_mem (Iv.hull_left (J := (Iv.ratio t (𝐍 - t)).mul M) Iv.one_mem) ih'
      rw [e3, Semiring.mul_assoc]; exact this

theorem rD_bounds {lam : K} (h : IsExpUnit lam) {d : Nat} (hd : d < 6144) :
    (1 - 15365 / 10 ^ 17) * lam ^ (𝐉 * d) ≤ rD lowTh d ∧ rD lowTh d ≤ (1 + 14399 / 10 ^ 17) * lam ^ (𝐉 * d) := by
  have hm := ratio_mem lowTh lowTh_lt muJIv _ (muJ_mem h) d hd
  have lo := Iv.ratio_le hm (a := 99999999999984635) (b := 100000000000000000) (by decide +kernel)
  have hi := Iv.le_ratio hm (a := 100000000000014399) (b := 100000000000000000) (by decide +kernel)
  rw [cast_lit, cast_lit, ← pow_mul'] at lo hi
  have e := pow_mul_inv_pow h.ne (𝐉 * d)
  have p := pow_pos' h.pos (𝐉 * d)
  generalize lam ^ (𝐉 * d) = L at *
  generalize lam⁻¹ ^ (𝐉 * d) = M at *
  generalize (rD lowTh d : K) = r at *
  have lo' := mul_le_left (c := L) (by grind) lo
  have hi' := mul_le_left (c := L) (by grind) hi
  have e' : L * (100000000000000000 * (r * M)) = 100000000000000000 * r := by grind
  rw [e'] at lo' hi'
  constructor <;> grind

/-- The mean of λ^(-v) over v in [0, J). -/
def meanV (lam : K) : K := avg 𝐉 (fun v => lam⁻¹ ^ v)

def meanIv : Iv := ((muJIv.sub Iv.one).mul (muIv.sub Iv.one).inv).mul (Iv.ratio 1 𝐉)

theorem mean_mem {lam : K} (h : IsExpUnit lam) : meanIv.mem (meanV lam) := by
  have h1 := Iv.sub_mem (mu_mem h) Iv.one_mem (by decide +kernel)
  have h2 := Iv.sub_mem (muJ_mem h) Iv.one_mem (by decide +kernel)
  have h3 := Iv.mul_mem (Iv.mul_mem h2 (Iv.inv_mem h1 (by decide +kernel))) (Iv.ratio_mem 1 (b := 𝐉) (by decide))
  have g := geom_sum lam⁻¹ 𝐉
  have ne : lam⁻¹ - 1 ≠ 0 := by have := Iv.mem_pos h1 (by decide +kernel); grind
  have c := Field.mul_inv_cancel ne
  have e : meanV lam = (lam⁻¹ ^ 𝐉 - 1) * (lam⁻¹ - 1)⁻¹ * (((1 : Nat) : K) / ((𝐉 : Nat) : K)) := by
    unfold meanV
    rw [avg_eq, ← g, Field.div_eq_mul_inv, cast_one]
    generalize sumTo 𝐉 (fun i => lam⁻¹ ^ i) = S
    generalize ((𝐉 : Nat) : K)⁻¹ = j
    generalize lam⁻¹ - 1 = u at *
    grind
  rw [e]; exact h3

theorem meanV_dev {lam : K} (h : IsExpUnit lam) {u : Nat} (hu : u < 𝐉) :
    meanV lam - 38 / 100000 ≤ lam⁻¹ ^ u ∧ lam⁻¹ ^ u ≤ meanV lam + 38 / 100000 := by
  have a := Iv.le_ratio (mean_mem h) (a := 100038) (b := 100000) (by decide +kernel)
  have b := Iv.le_ratio (Iv.sub_mem (muJ_mem h) (mean_mem h) (by decide +kernel)) (a := 38) (b := 100000)
    (by decide +kernel)
  rw [cast_lit, cast_lit] at a b
  have c := one_le_pow' h.one_le_inv u
  have d := pow_le_pow_exp h.one_le_inv (Nat.le_of_lt hu)
  generalize lam⁻¹ ^ u = y at *
  generalize lam⁻¹ ^ 𝐉 = M at *
  generalize meanV lam = m at *
  constructor <;> grind

theorem one_le_meanV {lam : K} (h : IsExpUnit lam) : 1 ≤ meanV lam := by
  have := Iv.ratio_le (mean_mem h) (a := 1) (b := 1) (by decide +kernel)
  rw [cast_one] at this; grind

def Phi (mu : K) (m : Nat) (ρ : Int) : K :=
  (𝐉 : Nat) * avgVec 𝐉 m (fun V => mu ^ sumV m V * iv (((sumV m V : Nat) - ρ) % 2147483648 = 0))

theorem Phi_succ (mu : K) (m : Nat) (ρ : Int) :
    Phi mu (m + 1) ρ = avg 𝐉 (fun u => mu ^ u * Phi mu m (ρ - u)) := by
  unfold Phi
  show _ * avg 𝐉 (fun u => avgVec 𝐉 m (fun V => mu ^ (u + sumV m V) *
    iv (((u + sumV m V : Nat) - ρ) % 2147483648 = 0))) = _
  rw [← avg_mul_left]
  apply avg_congr; intro u _
  have e : avgVec 𝐉 m (fun V => mu ^ (u + sumV m V) * iv (((u + sumV m V : Nat) - ρ) % 2147483648 = 0)) =
      avgVec 𝐉 m (fun V => mu ^ u * (mu ^ sumV m V * iv (((sumV m V : Nat) - (ρ - u)) % 2147483648 = 0))) := by
    apply avgVec_congr; intro V _
    rw [Semiring.pow_add, Semiring.mul_assoc, show ((u + sumV m V : Nat) : Int) - ρ = (sumV m V : Nat) - (ρ - u) by omega]
  rw [e, avgVec_mul_left]; grind

theorem Phi_one (mu : K) (ρ : Int) : Phi mu 1 ρ = mu ^ (ρ % 2147483648).toNat := by
  rw [Phi_succ, avg_eq, sumTo_single _ (ρ % 2147483648).toNat _ (by omega)]
  · have c := Field.mul_inv_cancel (cast_ne (K := K) (a := 𝐉) (by decide))
    show mu ^ _ * (_ * (mu ^ 0 * iv (_ = _))) * _ = _
    unfold iv
    rw [if_pos (by simp only [sumV]; omega), Semiring.pow_zero]
    generalize ((𝐉 : Nat) : K) = j at *
    grind
  · intro i hi hne
    show mu ^ _ * (_ * (mu ^ 0 * iv (_ = _))) = _
    unfold iv
    rw [if_neg (by simp only [sumV]; omega)]; grind

theorem Phi_flat {lam : K} (h : IsExpUnit lam) :
    Flat 𝐉 (Phi lam⁻¹ 4) (meanV lam ^ 4) ((38 / 100000) ^ 4) := by
  have f1 : Flat 𝐉 (Phi lam⁻¹ 1) (meanV lam) (38 / 100000) := by
    refine ⟨fun i => ?_, ?_, fun i => ?_⟩
    · rw [Phi_one, Phi_one]; congr 2; omega
    · exact avg_congr (fun i hi => by rw [Phi_one]; congr 1; omega)
    · rw [Phi_one]; exact meanV_dev h (by omega)
  have step : ∀ {m : Nat} {c b : K}, Flat 𝐉 (Phi lam⁻¹ m) c b →
      Flat 𝐉 (Phi lam⁻¹ (m + 1)) (meanV lam * c) (38 / 100000 * b) := by
    intro m c b hf
    have := Flat.conv (by decide) (ψ := fun u => lam⁻¹ ^ u) rfl (fun u hu => meanV_dev h hu) hf
    have e : Phi lam⁻¹ (m + 1) = fun ρ => avg 𝐉 (fun u => lam⁻¹ ^ u * Phi lam⁻¹ m (ρ - u)) :=
      funext (Phi_succ _ _)
    rw [e]; exact this
  have f4 := step (step (step f1))
  have e1 : meanV lam ^ 4 = meanV lam * (meanV lam * (meanV lam * meanV lam)) := by grind
  have e2 : ((38 : K) / 100000) ^ 4 = 38 / 100000 * (38 / 100000 * (38 / 100000 * (38 / 100000))) := by grind
  rw [e1, e2]; exact f4

/-- An explicit c_E: the chance that all digits are 0, times the fourth power of the mean of λ^(-v), over J.
The specification fixes c_E only by 6σ²_x c_E ≈ 1.0108. -/
def cE (lam : K) : K := pD lowTh 0 * meanV lam ^ 4 / (𝐉 : Nat)

theorem massE_eq (j : Nat) :
    (massE j : K) = pD lowTh 0 * avgVec 𝐉 4 (fun V => sumTo 6144 (fun d => rD lowTh d * iv (𝐉 * d + sumV 4 V = j))) := by
  unfold massE
  rw [expE_eq, avgVec_sumTo, ← sumTo_mul_left]
  apply sumTo_congr; intro d hd
  rw [pD_eq lowTh lowTh_lt d hd, avgVec_mul_left, Semiring.mul_assoc]

theorem shift_pow {lam : K} (h : lam ≠ 0) {a S j : Nat} (e : a + S = j) : lam ^ j * lam⁻¹ ^ S = lam ^ a := by
  have := pow_mul_inv_pow h S
  rw [← e, Semiring.pow_add, Semiring.mul_assoc, this, Semiring.mul_one]

theorem point_upper {lam : K} (h : IsExpUnit lam) (S j : Nat) :
    sumTo 6144 (fun d => rD lowTh d * iv (𝐉 * d + S = j)) ≤
      (1 + 14399 / 10 ^ 17) * lam ^ j * (lam⁻¹ ^ S * iv (((S : Nat) - (j : Int)) % 2147483648 = 0)) := by
  by_cases c : ∃ d, d < 6144 ∧ 𝐉 * d + S = j
  · obtain ⟨d, hd, e⟩ := c
    rw [sumTo_single _ d _ hd (fun i _ hne => by unfold iv; rw [if_neg (by omega)]; grind)]
    have := (rD_bounds h hd).2
    rw [← shift_pow h.ne e] at this
    unfold iv
    rw [if_pos e, if_pos (by omega)]; grind
  · rw [sumTo_eq_zero (fun i hi => by unfold iv; rw [if_neg (fun e => c ⟨i, hi, e⟩)]; grind)]
    have a := pow_pos' h.pos j
    have b := pow_pos' (inv_pos' h.pos) S
    exact mul_nonneg' (mul_nonneg' (by grind) (by grind)) (mul_nonneg' (by grind) (iv_nonneg _))

theorem rD_nonneg {lam : K} (h : IsExpUnit lam) {d : Nat} (hd : d < 6144) : (0 : K) ≤ rD lowTh d := by
  have a := (rD_bounds h hd).1
  have b := pow_pos' h.pos (𝐉 * d)
  have := mul_nonneg' (a := (1 - 15365 / 10 ^ 17 : K)) (b := lam ^ (𝐉 * d)) (by grind) (by grind)
  exact Std.le_trans this a

theorem point_lower {lam : K} (h : IsExpUnit lam) {S j : Nat} (h1 : S ≤ j) (h2 : j < 𝛀) :
    (1 - 15365 / 10 ^ 17) * lam ^ j * (lam⁻¹ ^ S * iv (((S : Nat) - (j : Int)) % 2147483648 = 0)) ≤
      sumTo 6144 (fun d => rD lowTh d * iv (𝐉 * d + S = j)) := by
  by_cases c : ((S : Nat) - (j : Int)) % 2147483648 = 0
  · have hd : (j - S) / 𝐉 < 6144 := by omega
    have e : 𝐉 * ((j - S) / 𝐉) + S = j := by omega
    generalize (j - S) / 𝐉 = d at *
    rw [sumTo_single _ d _ hd (fun i _ hne => by unfold iv; rw [if_neg (by omega)]; grind)]
    have := (rD_bounds h hd).1
    rw [← shift_pow h.ne e] at this
    unfold iv
    rw [if_pos e, if_pos c]; grind
  · have : (0 : K) ≤ sumTo 6144 (fun d => rD lowTh d * iv (𝐉 * d + S = j)) :=
      sumTo_nonneg (fun d hd => mul_nonneg' (rD_nonneg h hd) (iv_nonneg _))
    have z : (iv (((S : Nat) - (j : Int)) % 2147483648 = 0) : K) = 0 := if_neg c
    rw [z]; grind

theorem avg_Phi (mu : K) (j : Nat) :
    avgVec 𝐉 4 (fun V => mu ^ sumV 4 V * iv (((sumV 4 V : Nat) - (j : Int)) % 2147483648 = 0)) =
      Phi mu 4 j * ((𝐉 : Nat) : K)⁻¹ := by
  have c := Field.mul_inv_cancel (cast_ne (K := K) (a := 𝐉) (by decide))
  unfold Phi
  generalize ((𝐉 : Nat) : K) = x at *
  grind

theorem cE_pos {lam : K} (h : IsExpUnit lam) : 0 < cE lam := by
  unfold cE; rw [Field.div_eq_mul_inv]
  have := one_le_meanV h
  exact mul_pos' (mul_pos' (pD_zero_pos lowTh lowTh_lt) (pow_pos' (by grind) 4)) (inv_pos' (cast_pos (by decide)))

theorem massE_upper_tight {lam : K} (h : IsExpUnit lam) (j : Nat) :
    massE j ≤ (1 + 165 / 10 ^ 15) * (cE lam * lam ^ j) := by
  have a := avgVec_le (N := 𝐉) 4 (fun V _ => point_upper h (sumV 4 V) j)
  rw [avgVec_mul_left, avg_Phi] at a
  have f := ((Phi_flat h).dev j).2
  have m1 := one_le_pow' (one_le_meanV h) 4
  have p0 := pD_zero_pos (K := K) lowTh lowTh_lt
  have pj := pow_pos' h.pos j
  have ji := inv_pos' (cast_pos (K := K) (a := 𝐉) (by decide))
  rw [massE_eq]; unfold cE; rw [Field.div_eq_mul_inv]
  have b := mul_le_left (Std.le_of_lt p0) a
  refine Std.le_trans b ?_
  generalize meanV lam ^ 4 = m at *
  generalize Phi lam⁻¹ 4 j = φ at *
  have g : (1 + 14399 / 10 ^ 17) * φ ≤ (1 + 165 / 10 ^ 15) * m := by grind
  have w := mul_pos' (mul_pos' p0 pj) ji
  have := mul_le_left (Std.le_of_lt w) g
  grind

theorem massE_lower_tight {lam : K} (h : IsExpUnit lam) {j : Nat} (h1 : 4 * 𝐉 - 4 ≤ j) (h2 : j < 𝛀) :
    (1 - 1746 / 10 ^ 16) * (cE lam * lam ^ j) ≤ massE j := by
  have a := avgVec_le (N := 𝐉) 4 (fun V hV => point_lower h (Nat.le_trans (sumV_le hV) h1) h2)
  rw [avgVec_mul_left, avg_Phi] at a
  have f := ((Phi_flat h).dev j).1
  have m1 := one_le_pow' (one_le_meanV h) 4
  have p0 := pD_zero_pos (K := K) lowTh lowTh_lt
  have pj := pow_pos' h.pos j
  have ji := inv_pos' (cast_pos (K := K) (a := 𝐉) (by decide))
  rw [massE_eq]; unfold cE; rw [Field.div_eq_mul_inv]
  have b := mul_le_left (Std.le_of_lt p0) a
  refine Std.le_trans ?_ b
  generalize meanV lam ^ 4 = m at *
  generalize Phi lam⁻¹ 4 j = φ at *
  have g : (1 - 1746 / 10 ^ 16) * m ≤ (1 - 15365 / 10 ^ 17) * φ := by grind
  have w := mul_pos' (mul_pos' p0 pj) ji
  have := mul_le_left (Std.le_of_lt w) g
  grind

def pD0Iv : List Nat → Iv
  | [] => Iv.ratio (𝐍 - th 11) 𝐍
  | t :: ts => (Iv.ratio (𝐍 - t) 𝐍).mul (pD0Iv ts)

theorem pD0_mem : ∀ ts : List Nat, (pD0Iv ts).mem (pD ts 0 : K) := by
  intro ts
  induction ts with
  | nil => simp only [pD, if_true]; exact Iv.ratio_mem _ (by decide)
  | cons t ts ih =>
    simp only [pD, Nat.zero_mod, Nat.zero_div, Nat.zero_ne_one, if_false]
    exact Iv.mul_mem (Iv.ratio_mem _ (by decide)) ih

def scEIv : Iv := ((pD0Iv lowTh).mul (meanIv.pow 4)).mul (Iv.ratio sixσ² 𝐉)

theorem scE_mem {lam : K} (h : IsExpUnit lam) : scEIv.mem (2834602974720 * cE lam) := by
  have := Iv.mul_mem (Iv.mul_mem (pD0_mem (K := K) lowTh) (Iv.pow_mem (mean_mem h) 4))
    (Iv.ratio_mem sixσ² (b := 𝐉) (by decide))
  have e : 2834602974720 * cE lam = pD lowTh 0 * meanV lam ^ 4 * (((sixσ² : Nat) : K) / ((𝐉 : Nat) : K)) := by
    unfold cE; rw [cast_lit sixσ²]; simp only [Field.div_eq_mul_inv]; grind
  rw [e]; exact this

/-- specs/moulin-signing.md, section 5.1: on [4J, Ω) the mass of E at j is c_E e^{−j/6σ²_x} up to a factor 1 ± 2·10^{−13}, with
6σ²_x c_E ≈ 1.0108. It is at most that elsewhere, and zero outside [0, Ω + 4J).  E is the formula of that section on independent
uniform U_i and V_j, at the printed thresholds, and j ranges over the naturals since E ≥ 0.  The bound elsewhere is read
with the factor 1 + 2·10^{−13}.  Left out: that the shared bits are fresh and that Less computes the
comparisons (Circuits). -/
theorem massE_law {lam : K} (h : IsExpUnit lam) :
    (∀ j : Nat, 4 * 𝐉 ≤ j → j < 𝛀 →
      (1 - 2 / 10 ^ 13) * (cE lam * lam ^ j) ≤ massE j ∧ massE j ≤ (1 + 2 / 10 ^ 13) * (cE lam * lam ^ j)) ∧
    (∀ j : Nat, massE j ≤ (1 + 2 / 10 ^ 13) * (cE lam * lam ^ j)) ∧
    (∀ j : Nat, 𝛀 + 4 * 𝐉 ≤ j → (massE j : K) = 0) ∧
    (101075 / 100000 ≤ 2834602974720 * cE lam ∧ 2834602974720 * cE lam ≤ 101076 / 100000) := by
  have up : ∀ j : Nat, massE j ≤ (1 + 2 / 10 ^ 13) * (cE lam * lam ^ j) := by
    intro j
    have a := massE_upper_tight h j
    have b := mul_pos' (cE_pos h) (pow_pos' h.pos j)
    generalize cE lam * lam ^ j = y at *
    grind
  refine ⟨fun j h1 h2 => ⟨?_, up j⟩, up, fun j hj => massE_zero (by omega), ?_⟩
  · have a := massE_lower_tight h (j := j) (by omega) h2
    have b := mul_pos' (cE_pos h) (pow_pos' h.pos j)
    generalize cE lam * lam ^ j = y at *
    grind
  · have a := Iv.ratio_le (scE_mem h) (a := 101075) (b := 100000) (by decide +kernel)
    have b := Iv.le_ratio (scE_mem h) (a := 101076) (b := 100000) (by decide +kernel)
    rw [cast_lit, cast_lit] at a b
    generalize 2834602974720 * cE lam = y at *
    constructor <;> grind

structure IsExp (E : K → K) : Prop where
  add : ∀ x y, E (x + y) = E x * E y
  lower : ∀ x, 1 + x ≤ E x

theorem IsExp.zero {E : K → K} (h : IsExp E) : E 0 = 1 := by
  have a := h.add 0 0
  have b := h.lower 0
  have c := Field.mul_inv_cancel (a := E 0) (by grind)
  rw [Semiring.add_zero] at a
  grind

theorem IsExp.mul_neg {E : K → K} (h : IsExp E) (x : K) : E x * E (-x) = 1 := by
  rw [← h.add, show x + -x = 0 by grind, h.zero]

theorem IsExp.pos {E : K → K} (h : IsExp E) (x : K) : 0 < E x := by
  have a := h.add (x / 2) (x / 2)
  rw [show x / 2 + x / 2 = x by grind, ← Semiring.pow_two] at a
  have b := h.mul_neg (x / 2)
  rw [a]; exact OrderedRing.sq_pos (by grind)

theorem IsExp.nat_mul {E : K → K} (h : IsExp E) (x : K) (n : Nat) : E ((n : K) * x) = E x ^ n := by
  induction n with
  | zero => rw [cast_zero, Semiring.zero_mul, h.zero, Semiring.pow_zero]
  | succ n ih => rw [Semiring.natCast_succ, Semiring.right_distrib, Semiring.one_mul, h.add, ih, Semiring.pow_succ]

def zIv : Iv := ⟨(Iv.ratio (sixσ² * 2 ^ 100 - 1) (sixσ² * 2 ^ 100)).lo,
  (Iv.ratio (sixσ² * 2 ^ 100) (sixσ² * 2 ^ 100 + 1)).hi⟩

theorem IsExp.unit {E : K → K} (h : IsExp E) : IsExpUnit (E (-xU)) := by
  have a := (Iv.ratio_mem (K := K) (sixσ² * 2 ^ 100 - 1) (b := sixσ² * 2 ^ 100) (by decide)).1
  have b := (Iv.ratio_mem (K := K) (sixσ² * 2 ^ 100) (b := sixσ² * 2 ^ 100 + 1) (by decide)).2
  let y : K := 1 / 3593286162312532572401120126231768696094720
  have l1 := h.lower (-y)
  have l2 := h.lower y
  have l3 := h.mul_neg y
  have p := h.pos (-y)
  have e1 : ((sixσ² * 2 ^ 100 - 1 : Nat) : K) / ((sixσ² * 2 ^ 100 : Nat) : K) = 1 + -y := by
    simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub, cast_lit, y]; grind
  have e2 : E (-y) ≤ ((sixσ² * 2 ^ 100 : Nat) : K) / ((sixσ² * 2 ^ 100 + 1 : Nat) : K) := by
    have := mul_le_right (Std.le_of_lt p) l2
    rw [l3] at this
    simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, cast_lit]
    simp only [y] at this
    generalize E (-y) = z at *
    grind
  rw [e1] at a
  have m : zIv.mem (E (-y)) :=
    ⟨Std.le_trans a (mul_le_left (cast_nonneg _) l1), Std.le_trans (mul_le_left (cast_nonneg _) e2) b⟩
  have m2 := Iv.pow_mem m (2 ^ 100)
  rw [← h.nat_mul, show ((2 ^ 100 : Nat) : K) * -y = -xU by
    simp only [Nat.reducePow, cast_lit, y, xU]; grind] at m2
  have lo := Iv.ratio_le m2 (a := 6 * sixσ² ^ 3 + 3 * sixσ² - 6 * sixσ² ^ 2 - 1) (b := 6 * sixσ² ^ 3)
    (by decide +kernel)
  have hi := Iv.le_ratio m2 (a := 2 * sixσ² ^ 2 + 1 - 2 * sixσ²) (b := 2 * sixσ² ^ 2) (by decide +kernel)
  simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceAdd, Nat.reduceSub, cast_lit] at lo hi
  generalize E (-xU) = z at *
  constructor
  · unfold xU; grind
  · unfold xU; grind

theorem IsExp.unit_pow {E : K → K} (h : IsExp E) (j : Nat) : E (-xU) ^ j = E (-(j : K) / 2834602974720) := by
  rw [← h.nat_mul]; congr 1; unfold xU; grind

end

end Sig.Noise
