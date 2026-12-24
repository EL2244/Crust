import Model.Smooth.Sum
import Model.Sign.Avg
import Model.Sign.Nega
set_option linter.unusedSectionVars false
namespace Sm
open Lean.Grind Sig Sig.Exp
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

/-- prodTo n f = f 0 · f 1 · … · f (n-1). -/
def prodTo {R : Type} [Mul R] [OfNat R 1] : Nat → (Nat → R) → R
  | 0, _ => 1
  | n + 1, f => prodTo n f * f n

/-- y is a vector of length n: its entries from n on are 0. -/
def Supp {α : Type} [OfNat α 0] (n : Nat) (y : Nat → α) : Prop := ∀ i, n ≤ i → y i = 0

def upd {α : Type} (y : Nat → α) (n : Nat) (x : α) : Nat → α := fun i => if i = n then x else y i

def cut {α : Type} [OfNat α 0] (n : Nat) (y : Nat → α) : Nat → α := fun i => if i < n then y i else 0

def blk {α : Type} [OfNat α 0] (n j : Nat) (y : Nat → α) : Nat → α := fun i => if i < n then y (n * j + i) else 0

theorem upd_self {α : Type} (y : Nat → α) (n : Nat) (x : α) : upd y n x n = x := if_pos rfl
theorem upd_ne {α : Type} (y : Nat → α) {n i : Nat} (x : α) (h : i ≠ n) : upd y n x i = y i := if_neg h
theorem upd_upd {α : Type} (y : Nat → α) (n : Nat) (x : α) : upd (upd y n x) n (y n) = y := by
  funext i
  by_cases e : i = n
  · subst e; exact upd_self _ _ _
  · rw [upd_ne _ _ e, upd_ne _ _ e]

section prod
variable {R : Type} [CommRing R]
theorem prodTo_zero (f : Nat → R) : prodTo 0 f = 1 := rfl
theorem prodTo_succ (n : Nat) (f : Nat → R) : prodTo (n + 1) f = prodTo n f * f n := rfl
theorem prodTo_congr {n : Nat} {f g : Nat → R} (h : ∀ i, i < n → f i = g i) : prodTo n f = prodTo n g := by
  induction n with
  | zero => rfl
  | succ n ih => rw [prodTo_succ, prodTo_succ, ih (fun i hi => h i (by omega)), h n (by omega)]
theorem prodTo_mul (n : Nat) (f g : Nat → R) : prodTo n (fun i => f i * g i) = prodTo n f * prodTo n g := by
  induction n with
  | zero => simp only [prodTo_zero]; grind
  | succ n ih => simp only [prodTo_succ, ih]; grind
theorem prodTo_const (n : Nat) (c : R) : prodTo n (fun _ => c) = c ^ n := by
  induction n with
  | zero => rw [prodTo_zero, Semiring.pow_zero]
  | succ n ih => rw [prodTo_succ, ih, Semiring.pow_succ]
theorem prodTo_one (n : Nat) : prodTo n (fun _ => (1 : R)) = 1 := by
  rw [prodTo_const, Semiring.one_pow]
theorem prodTo_split (a b : Nat) (f : Nat → R) : prodTo (a + b) f = prodTo a f * prodTo b (fun i => f (a + i)) := by
  induction b with
  | zero => simp only [Nat.add_zero, prodTo_zero]; grind
  | succ b ih => rw [← Nat.add_assoc, prodTo_succ, prodTo_succ, ih]; grind
theorem prodTo_succ' (n : Nat) (f : Nat → R) : prodTo (n + 1) f = f 0 * prodTo n (fun i => f (i + 1)) := by
  induction n with
  | zero => simp only [prodTo_succ, prodTo_zero]; grind
  | succ n ih => rw [prodTo_succ, ih, prodTo_succ]; grind
theorem prodTo_mul_index (m n : Nat) (f : Nat → R) :
    prodTo (m * n) f = prodTo m (fun j => prodTo n (fun i => f (n * j + i))) := by
  induction m with
  | zero => simp only [Nat.zero_mul, prodTo_zero]
  | succ m ih => rw [Nat.succ_mul, prodTo_split, ih, prodTo_succ, Nat.mul_comm m n]
theorem prodTo_eq_zero {n k : Nat} {f : Nat → R} (hk : k < n) (h : f k = 0) : prodTo n f = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [prodTo_succ]
    by_cases e : k = n
    · subst e; rw [h]; grind
    · rw [ih (by omega)]; grind
theorem prodTo_upd {n k : Nat} (hk : k < n) (f : Nat → R) : prodTo n f = f k * prodTo n (upd f k 1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [prodTo_succ, prodTo_succ]
    by_cases e : k = n
    · subst e
      rw [prodTo_congr (f := upd f k 1) (g := f) (fun i hi => upd_ne f 1 (by omega)), upd_self]; grind
    · rw [upd_ne f 1 (show n ≠ k by omega), ih (by omega)]; grind
end prod

theorem prodTo_nonneg {n : Nat} {f : Nat → ℝ} (h : ∀ i, i < n → 0 ≤ f i) : 0 ≤ prodTo n f := by
  induction n with
  | zero => rw [prodTo_zero]; grind
  | succ n ih => exact Noise.mul_nonneg' (ih (fun i hi => h i (by omega))) (h n (by omega))
theorem prodTo_pos {n : Nat} {f : Nat → ℝ} (h : ∀ i, i < n → 0 < f i) : 0 < prodTo n f := by
  induction n with
  | zero => rw [prodTo_zero]; grind
  | succ n ih => exact Noise.mul_pos' (ih (fun i hi => h i (by omega))) (h n (by omega))
theorem prodTo_le {n : Nat} {f g : Nat → ℝ} (h0 : ∀ i, i < n → 0 ≤ f i) (h : ∀ i, i < n → f i ≤ g i) :
    prodTo n f ≤ prodTo n g := by
  induction n with
  | zero => exact Std.le_refl _
  | succ n ih =>
    exact Noise.mul_le_mul4 (prodTo_nonneg (fun i hi => h0 i (by omega)))
      (ih (fun i hi => h0 i (by omega)) (fun i hi => h i (by omega))) (h0 n (by omega)) (h n (by omega))
theorem prodTo_exp (n : Nat) (f : Nat → ℝ) : prodTo n (fun i => exp (f i)) = exp (sumTo n f) := by
  induction n with
  | zero => rw [prodTo_zero, sumTo_zero, exp_zero]
  | succ n ih => rw [prodTo_succ, sumTo_succ, ih, exp_add]
theorem pow_le_pow_left' {a b : ℝ} (h0 : 0 ≤ a) (h : a ≤ b) (n : Nat) : a ^ n ≤ b ^ n := by
  rw [← prodTo_const, ← prodTo_const]; exact prodTo_le (fun _ _ => h0) (fun _ _ => h)
theorem pow_nonneg' {a : ℝ} (h0 : 0 ≤ a) (n : Nat) : 0 ≤ a ^ n := by
  rw [← prodTo_const]; exact prodTo_nonneg (fun _ _ => h0)
theorem one_sub_pow_ge {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (n : Nat) : 1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => rw [Semiring.pow_zero, Noise.cast_zero]; grind
  | succ n ih =>
    have a := Noise.mul_le_right (c := 1 - x) (by grind) ih
    have b := Noise.mul_nonneg' (Noise.mul_nonneg' (Noise.cast_nonneg (K := ℝ) n) h0) h0
    rw [Semiring.pow_succ, Noise.cast_add, Noise.cast_one]
    generalize (1 - x) ^ n = A at *
    grind
theorem one_add_pow_le {x : ℝ} (h0 : 0 ≤ x) (n : Nat) (h1 : 2 * ((n : ℝ) * x) ≤ 1) : (1 + x) ^ n ≤ 1 + 2 * ((n : ℝ) * x) := by
  have key : ∀ m : Nat, (1 + x) ^ m * (1 - (m : ℝ) * x) ≤ 1 := by
    intro m
    induction m with
    | zero => rw [Semiring.pow_zero, Noise.cast_zero]; grind
    | succ m ih =>
      have p := pow_nonneg' (a := 1 + x) (by grind) m
      have b := Noise.mul_nonneg' (Noise.mul_nonneg' (Noise.cast_nonneg (K := ℝ) m) h0) h0
      have c := Noise.mul_nonneg' h0 h0
      have a := Noise.mul_le_left p (show (1 + x) * (1 - ((m : ℝ) + 1) * x) ≤ 1 - (m : ℝ) * x by grind)
      rw [Semiring.pow_succ, Noise.cast_add, Noise.cast_one]
      generalize (1 + x) ^ m = A at *
      grind
  have k := key n
  have y0 := Noise.mul_nonneg' (Noise.cast_nonneg (K := ℝ) n) h0
  generalize (n : ℝ) * x = y at *
  generalize (1 + x) ^ n = A at *
  have z := Noise.mul_nonneg' y0 (show 0 ≤ 1 - 2 * y by grind)
  exact Noise.le_of_mul_le (c := 1 - y) (by grind) (by grind)

section vec
variable {α : Type} [OfNat α 0]

theorem Supp.ext {n : Nat} {y z : Nat → α} (hy : Supp n y) (hz : Supp n z) (h : ∀ i, i < n → y i = z i) : y = z := by
  funext i
  by_cases e : i < n
  · exact h i e
  · rw [hy i (by omega), hz i (by omega)]
theorem supp_cut (n : Nat) (y : Nat → α) : Supp n (cut n y) := fun _ hi => if_neg (by omega)
theorem cut_lt {n i : Nat} (y : Nat → α) (h : i < n) : cut n y i = y i := if_pos h
theorem supp_blk (n j : Nat) (y : Nat → α) : Supp n (blk n j y) := fun _ hi => if_neg (by omega)
theorem blk_lt {n i : Nat} (j : Nat) (y : Nat → α) (h : i < n) : blk n j y i = y (n * j + i) := if_pos h

theorem hasSum_supp_zero {P : (Nat → α) → Prop} {F : (Nat → α) → ℝ} (hP : P (fun _ => 0)) (h0 : 0 ≤ F (fun _ => 0)) :
    HasSum (fun y => Supp 0 y ∧ P y) F (F (fun _ => 0)) :=
  (hasSum_single (f := F) (fun _ => 0) h0).congr
    (fun y => ⟨fun e => by subst e; exact ⟨fun _ _ => rfl, hP⟩, fun e => funext (fun i => e.1 i (by omega))⟩)
    (fun _ _ => rfl)

theorem upd_inj {k : Nat} {a b : Nat → α} {x x' : α} (ha : a k = 0) (hb : b k = 0) (h : upd a k x = upd b k x') :
    (a, x) = (b, x') := by
  have h1 : x = x' := by have := congrFun h k; rwa [upd_self, upd_self] at this
  have h2 : a = b := funext (fun i => by
    by_cases e : i = k
    · subst e; rw [ha, hb]
    · have := congrFun h i; rwa [upd_ne _ _ e, upd_ne _ _ e] at this)
  rw [h1, h2]

theorem hasSum_snoc (n : Nat) {P : (Nat → α) → Prop} {F : (Nat → α) → ℝ} {s : ℝ} :
    HasSum (fun p : (Nat → α) × α => Supp n p.1 ∧ P (upd p.1 n p.2)) (fun p => F (upd p.1 n p.2)) s ↔
      HasSum (fun y => Supp (n + 1) y ∧ P y) F s := by
  refine hasSum_bij (fun p : (Nat → α) × α => upd p.1 n p.2) (fun p hp => ⟨fun i hi => ?_, hp.2⟩)
    (fun p p' hp hp' e => upd_inj (hp.1 n (Nat.le_refl n)) (hp'.1 n (Nat.le_refl n)) e)
    (fun y hy => ⟨(upd y n 0, y n), ⟨fun i hi => ?_, ?_⟩, upd_upd y n 0⟩)
  · rw [upd_ne _ _ (show i ≠ n by omega)]; exact hp.1 i (by omega)
  · show upd y n 0 i = 0
    by_cases e : i = n
    · subst e; exact upd_self _ _ _
    · rw [upd_ne _ _ e]; exact hy.1 i (by omega)
  · show P (upd (upd y n 0) n (y n))
    rw [upd_upd]; exact hy.2
theorem hasSum_coord {n k : Nat} (hk : k < n) {P : (Nat → α) → Prop} {F : (Nat → α) → ℝ} {s : ℝ} :
    HasSum (fun p : (Nat → α) × α => (Supp n p.1 ∧ p.1 k = 0) ∧ P (upd p.1 k p.2)) (fun p => F (upd p.1 k p.2)) s ↔
      HasSum (fun y => Supp n y ∧ P y) F s := by
  refine hasSum_bij (fun p : (Nat → α) × α => upd p.1 k p.2) (fun p hp => ⟨fun i hi => ?_, hp.2⟩)
    (fun p p' hp hp' e => upd_inj hp.1.2 hp'.1.2 e)
    (fun y hy => ⟨(upd y k 0, y k), ⟨⟨fun i hi => ?_, upd_self _ _ _⟩, ?_⟩, upd_upd y k 0⟩)
  · rw [upd_ne _ _ (show i ≠ k by omega)]; exact hp.1.1 i hi
  · show upd y k 0 i = 0
    rw [upd_ne _ _ (show i ≠ k by omega)]; exact hy.1 i hi
  · show P (upd (upd y k 0) k (y k))
    rw [upd_upd]; exact hy.2
theorem hasSum_prodTo (n : Nat) {S : Nat → α → Prop} {f : Nat → α → ℝ} {s : Nat → ℝ}
    (h : ∀ i, i < n → HasSum (S i) (f i) (s i)) :
    HasSum (fun y : Nat → α => Supp n y ∧ ∀ i, i < n → S i (y i)) (fun y => prodTo n (fun i => f i (y i)))
      (prodTo n s) := by
  induction n with
  | zero =>
    exact hasSum_supp_zero (P := fun y => ∀ i, i < 0 → S i (y i)) (F := fun y => prodTo 0 (fun i => f i (y i)))
      (fun i hi => absurd hi (by omega)) (by rw [prodTo_zero]; grind)
  | succ n ih =>
    refine (hasSum_snoc n (P := fun y => ∀ i, i < n + 1 → S i (y i))
      (F := fun y => prodTo (n + 1) (fun i => f i (y i)))).1 ?_
    refine ((ih (fun i hi => h i (by omega))).prod (h n (by omega))).congr (fun p => ⟨fun hp => ⟨hp.1.1, fun i hi => ?_⟩,
      fun hp => ⟨⟨hp.1, fun i hi => ?_⟩, ?_⟩⟩) (fun p _ => ?_)
    · by_cases e : i = n
      · subst e; rw [upd_self]; exact hp.2
      · rw [upd_ne _ _ e]; exact hp.1.2 i (by omega)
    · have := hp.2 i (by omega); rwa [upd_ne _ _ (show i ≠ n by omega)] at this
    · have := hp.2 n (by omega); rwa [upd_self] at this
    · show _ = prodTo (n + 1) _
      rw [prodTo_succ, upd_self]; congr 1
      exact prodTo_congr (fun i hi => by rw [upd_ne _ _ (show i ≠ n by omega)])
theorem sumLe_prodTo (n : Nat) {S : Nat → α → Prop} {f : Nat → α → ℝ} {s : Nat → ℝ}
    (h0 : ∀ i, i < n → ∀ a, S i a → 0 ≤ f i a) (h : ∀ i, i < n → SumLe (S i) (f i) (s i)) :
    SumLe (fun y : Nat → α => Supp n y ∧ ∀ i, i < n → S i (y i)) (fun y => prodTo n (fun i => f i (y i)))
      (prodTo n s) :=
  (hasSum_prodTo n (s := fun i => tsum (S i) (f i)) (fun i hi => (h i hi).hasSum (h0 i hi))).ub.trans
    (prodTo_le (fun _ _ => tsum_nonneg _ _) (fun i hi => (h i hi).tsum_le))
def join (a : Nat) (u v : Nat → α) : Nat → α := fun i => if i < a then u i else v (i - a)

theorem hasSum_append (a b : Nat) {P : (Nat → α) → (Nat → α) → Prop} {F : (Nat → α) → (Nat → α) → ℝ} {s : ℝ} :
    HasSum (fun p : (Nat → α) × (Nat → α) => (Supp a p.1 ∧ Supp b p.2) ∧ P p.1 p.2) (fun p => F p.1 p.2) s ↔
      HasSum (fun y : Nat → α => Supp (a + b) y ∧ P (cut a y) (fun i => y (a + i)))
        (fun y => F (cut a y) (fun i => y (a + i))) s := by
  have c1 : ∀ p : (Nat → α) × (Nat → α), Supp a p.1 → cut a (join a p.1 p.2) = p.1 := fun p h =>
    (supp_cut _ _).ext h (fun i hi => by rw [cut_lt _ hi]; exact if_pos hi)
  have c2 : ∀ p : (Nat → α) × (Nat → α), (fun i => join a p.1 p.2 (a + i)) = p.2 := fun p =>
    funext (fun i => by unfold join; rw [if_neg (by omega), Nat.add_sub_cancel_left])
  have key := hasSum_bij (s := s) (T := fun p : (Nat → α) × (Nat → α) => (Supp a p.1 ∧ Supp b p.2) ∧ P p.1 p.2)
    (S := fun y : Nat → α => Supp (a + b) y ∧ P (cut a y) (fun i => y (a + i)))
    (f := fun y => F (cut a y) (fun i => y (a + i))) (fun p => join a p.1 p.2)
    (fun p hp => ⟨fun i hi => by unfold join; rw [if_neg (by omega)]; exact hp.1.2 _ (by omega),
      by rw [c1 p hp.1.1, c2 p]; exact hp.2⟩)
    (fun p p' hp hp' e => by
      have e1 := c1 p hp.1.1
      have e2 := c2 p
      rw [e, c1 p' hp'.1.1] at e1
      rw [e, c2 p'] at e2
      exact Prod.ext e1.symm e2.symm)
    (fun y hy => ⟨(cut a y, fun i => y (a + i)), ⟨⟨supp_cut _ _, fun i hi => hy.1 _ (by omega)⟩, hy.2⟩, by
      funext i
      show join a (cut a y) (fun i => y (a + i)) i = y i
      unfold join
      by_cases e : i < a
      · rw [if_pos e, cut_lt _ e]
      · rw [if_neg e]; show y (a + (i - a)) = y i; rw [show a + (i - a) = i by omega]⟩)
  rw [← key]
  exact ⟨fun h => h.congr (fun _ => Iff.rfl) (fun p hp => by rw [c1 p hp.1.1, c2 p]),
    fun h => h.congr (fun _ => Iff.rfl) (fun p hp => by rw [c1 p hp.1.1, c2 p])⟩
theorem hasSum_blocks (m n : Nat) {S : Nat → (Nat → α) → Prop} {F : Nat → (Nat → α) → ℝ} {s : Nat → ℝ}
    (h : ∀ j, j < m → HasSum (fun x => Supp n x ∧ S j x) (F j) (s j)) :
    HasSum (fun y : Nat → α => Supp (m * n) y ∧ ∀ j, j < m → S j (blk n j y)) (fun y => prodTo m (fun j => F j (blk n j y)))
      (prodTo m s) := by
  induction m with
  | zero =>
    rw [Nat.zero_mul]
    exact hasSum_supp_zero (P := fun y => ∀ j, j < 0 → S j (blk n j y)) (F := fun y => prodTo 0 (fun j => F j (blk n j y)))
      (fun i hi => absurd hi (by omega)) (by rw [prodTo_zero]; grind)
  | succ m ih =>
    have b1 : ∀ (y : Nat → α) j, j < m → blk n j (cut (m * n) y) = blk n j y := fun y j hj =>
      (supp_blk _ _ _).ext (supp_blk _ _ _) (fun i hi => by
        have : n * (j + 1) ≤ n * m := Nat.mul_le_mul_left n hj
        rw [blk_lt _ _ hi, blk_lt _ _ hi, cut_lt _ (by rw [Nat.mul_comm m n]; rw [Nat.mul_succ] at this; omega)])
    have b2 : ∀ y : Nat → α, Supp (m * n + n) y → (fun i => y (m * n + i)) = blk n m y := fun y hy =>
      Supp.ext (fun i hi => hy _ (by omega)) (supp_blk _ _ _) (fun i hi => by rw [blk_lt _ _ hi, Nat.mul_comm n m])
    have k := (hasSum_append (m * n) n (P := fun u v => (∀ j, j < m → S j (blk n j u)) ∧ S m v)
      (F := fun u v => prodTo m (fun j => F j (blk n j u)) * F m v)).1
      (((ih (fun j hj => h j (by omega))).prod (h m (by omega))).congr
        (fun p => ⟨fun hp => ⟨⟨hp.1.1, hp.2.1⟩, hp.1.2, hp.2.2⟩, fun hp => ⟨⟨hp.1.1, hp.2.1⟩, hp.1.2, hp.2.2⟩⟩)
        (fun _ _ => rfl))
    rw [Nat.succ_mul]
    refine k.congr (fun y => ⟨fun hy => ⟨hy.1, fun j hj => ?_⟩, fun hy => ⟨hy.1, fun j hj => ?_, ?_⟩⟩) (fun y hy => ?_)
    · by_cases e : j = m
      · subst e; rw [← b2 y hy.1]; exact hy.2.2
      · rw [← b1 y j (by omega)]; exact hy.2.1 j (by omega)
    · rw [b1 y j hj]; exact hy.2 j (by omega)
    · rw [b2 y hy.1]; exact hy.2 m (by omega)
    · show _ = prodTo (m + 1) _
      rw [prodTo_succ, b2 y hy.1]; congr 1
      exact prodTo_congr (fun j hj => by rw [b1 y j hj])
end vec

theorem hasSum_avgVec {N : Nat} (hN : 0 < N) (m : Nat) {F : (Nat → Nat) → ℝ}
    (h0 : ∀ U, Noise.InRange N m U → 0 ≤ F U) :
    HasSum (fun U : Nat → Nat => Supp m U ∧ Noise.InRange N m U) F ((N : ℝ) ^ m * Noise.avgVec N m F) := by
  induction m generalizing F with
  | zero =>
    have e : (N : ℝ) ^ 0 * Noise.avgVec N 0 F = F (fun _ => 0) := by
      rw [Semiring.pow_zero, Semiring.one_mul]; rfl
    rw [e]
    exact hasSum_supp_zero (fun i hi => absurd hi (by omega)) (h0 _ (fun i hi => absurd hi (by omega)))
  | succ m ih =>
    have hF : ∀ u, u < N → HasSum (fun U : Nat → Nat => Supp m U ∧ Noise.InRange N m U) (fun U => F (Noise.vcons u U))
        ((N : ℝ) ^ m * Noise.avgVec N m (fun U => F (Noise.vcons u U))) := fun u hu =>
      ih (fun U hU => h0 _ (hU.vcons hu))
    have k := (hasSum_sigma (S := fun u => u < N) hF).2 (hasSum_range N (fun u hu => (hF u hu).nonneg))
    have e : sumTo N (fun u => (N : ℝ) ^ m * Noise.avgVec N m (fun U => F (Noise.vcons u U)))
        = (N : ℝ) ^ (m + 1) * Noise.avgVec N (m + 1) F := by
      have i := Field.mul_inv_cancel (Noise.cast_ne (K := ℝ) hN)
      show _ = _ * Noise.avg N (fun u => Noise.avgVec N m (fun U => F (Noise.vcons u U)))
      rw [sumTo_mul_left, Noise.avg_eq, Semiring.pow_succ]
      generalize sumTo N (fun u => Noise.avgVec N m (fun U => F (Noise.vcons u U))) = A
      generalize (N : ℝ) ^ m = B
      grind
    rw [e] at k
    exact (hasSum_bij (T := fun p : Nat × (Nat → Nat) => p.1 < N ∧ Supp m p.2 ∧ Noise.InRange N m p.2)
      (S := fun U : Nat → Nat => Supp (m + 1) U ∧ Noise.InRange N (m + 1) U) (f := F) (fun p => Noise.vcons p.1 p.2)
      (fun p hp => ⟨fun i hi => by
        cases i with
        | zero => omega
        | succ i => exact hp.2.1 i (by omega), hp.2.2.vcons hp.1⟩)
      (fun p p' _ _ e => Prod.ext (congrFun e 0) (funext (fun i => congrFun e (i + 1))))
      (fun y hy => ⟨(y 0, fun i => y (i + 1)),
        ⟨hy.2 0 (by omega), fun i hi => hy.1 _ (by omega), fun i hi => hy.2 _ (by omega)⟩,
        by funext i; cases i <;> rfl⟩)).1 k

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)
def ones (n : Nat) (T : Nat → Nat) : Nat := sumTo n T
theorem ones_zero (T : Nat → Nat) : ones 0 T = 0 := by unfold ones; rw [sumTo]
theorem ones_succ (n : Nat) (T : Nat → Nat) : ones (n + 1) T = ones n T + T n := by unfold ones; rw [sumTo]
theorem ones_congr {n : Nat} {T U : Nat → Nat} (h : ∀ i, i < n → T i = U i) : ones n T = ones n U := by
  induction n with
  | zero => rw [ones_zero, ones_zero]
  | succ n ih => rw [ones_succ, ones_succ, ih (fun i hi => h i (by omega)), h n (by omega)]
theorem ones_le_self {n : Nat} {T : Nat → Nat} (h : ∀ i, i < n → T i < 2) : ones n T ≤ n := by
  induction n with
  | zero => rw [ones_zero]; omega
  | succ n ih =>
    have := ih (fun i hi => h i (by omega))
    have := h n (by omega)
    rw [ones_succ]; omega
theorem choose_zero (n : Nat) : choose n 0 = 1 := by cases n <;> rfl
theorem choose_succ (n k : Nat) : choose (n + 1) (k + 1) = choose n k + choose n (k + 1) := rfl
theorem choose_eq_zero {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ k => rfl
  | succ n ih => cases k with
    | zero => omega
    | succ k => rw [choose_succ, ih (by omega), ih (by omega)]

theorem pascal_sum (n : Nat) (g : Nat → ℝ) :
    sumTo (n + 1) (fun m => (choose n m : ℝ) * (g m + g (m + 1)))
      = sumTo (n + 1 + 1) (fun m => (choose (n + 1) m : ℝ) * g m) := by
  have a : sumTo (n + 1) (fun m => (choose n m : ℝ) * (g m + g (m + 1)))
      = sumTo (n + 1) (fun m => (choose n m : ℝ) * g m) + sumTo (n + 1) (fun m => (choose n m : ℝ) * g (m + 1)) := by
    rw [← sumTo_add]; exact sumTo_congr (fun _ _ => by grind)
  have b : sumTo (n + 1) (fun m => (choose (n + 1) (m + 1) : ℝ) * g (m + 1))
      = sumTo (n + 1) (fun m => (choose n m : ℝ) * g (m + 1))
        + sumTo (n + 1) (fun m => (choose n (m + 1) : ℝ) * g (m + 1)) := by
    rw [← sumTo_add]; exact sumTo_congr (fun _ _ => by rw [choose_succ, Noise.cast_add]; grind)
  have c := sumTo_succ' n (fun m => (choose n m : ℝ) * g m)
  have d := sumTo_succ n (fun m => (choose n (m + 1) : ℝ) * g (m + 1))
  rw [choose_eq_zero (n := n) (k := n + 1) (by omega), Noise.cast_zero] at d
  rw [choose_zero] at c
  rw [a, sumTo_succ' (n + 1), b, c, d, choose_zero]
  grind

theorem hasSum_subsets (n : Nat) {g : Nat → ℝ} (h0 : ∀ m, m ≤ n → 0 ≤ g m) :
    HasSum (fun T : Nat → Nat => Supp n T ∧ ∀ i, i < n → T i < 2) (fun T => g (ones n T))
      (sumTo (n + 1) (fun m => (choose n m : ℝ) * g m)) := by
  induction n generalizing g with
  | zero =>
    have e : sumTo (0 + 1) (fun m => (choose 0 m : ℝ) * g m) = g (ones 0 (fun _ => 0)) := by
      rw [sumTo_succ, sumTo_zero, choose_zero, Noise.cast_one, ones_zero]; grind
    rw [e]
    exact hasSum_supp_zero (P := fun T : Nat → Nat => ∀ i, i < 0 → T i < 2) (F := fun T => g (ones 0 T))
      (fun i hi => absurd hi (by omega)) (h0 _ (by rw [ones_zero]; omega))
  | succ n ih =>
    rw [← pascal_sum]
    have k := (hasSum_sigma (S := fun T : Nat → Nat => Supp n T ∧ ∀ i, i < n → T i < 2) (T := fun _ x => x < 2)
      (F := fun T x => g (ones n T + x)) (g := fun T => g (ones n T) + g (ones n T + 1)) (fun T hT => by
        have le := ones_le_self hT.2
        have r := hasSum_range 2 (f := fun x => g (ones n T + x)) (fun i hi => h0 _ (by omega))
        have e : sumTo 2 (fun x => g (ones n T + x)) = g (ones n T) + g (ones n T + 1) := by
          rw [sumTo_succ, sumTo_succ, sumTo_zero, Nat.add_zero]; grind
        rwa [e] at r)).2
      (ih (g := fun m => g m + g (m + 1)) (fun m hm => by
        have := h0 m (by omega); have := h0 (m + 1) (by omega); grind))
    refine (hasSum_snoc n (P := fun T : Nat → Nat => ∀ i, i < n + 1 → T i < 2) (F := fun T => g (ones (n + 1) T))).1
      (k.congr (fun p => ⟨fun hp => ⟨hp.1.1, fun i hi => ?_⟩, fun hp => ⟨⟨hp.1, fun i hi => ?_⟩, ?_⟩⟩) (fun p _ => ?_))
    · by_cases e : i = n
      · subst e; rw [upd_self]; exact hp.2
      · rw [upd_ne _ _ e]; exact hp.1.2 i (by omega)
    · have := hp.2 i (by omega); rwa [upd_ne _ _ (show i ≠ n by omega)] at this
    · have := hp.2 n (by omega); rwa [upd_self] at this
    · show g _ = g _
      rw [ones_succ, upd_self, ones_congr (T := upd p.1 n p.2) (U := p.1) (fun i hi => upd_ne _ _ (by omega))]

end Sm
