import Model.Sign.OField
namespace Sig
open Lean.Grind

theorem Rat.mul_le_of_abs {x y a b : Rat} (h1 : -a ≤ x) (h2 : x ≤ a) (h3 : -b ≤ y) (h4 : y ≤ b) :
    x * y ≤ a * b := by
  have p1 : 0 ≤ (a - x) * (b + y) := OrderedRing.mul_nonneg (by grind) (by grind)
  have p2 : 0 ≤ (a + x) * (b - y) := OrderedRing.mul_nonneg (by grind) (by grind)
  grind

theorem Rat.exists_nat_ge (a : Rat) : ∃ n : Nat, a ≤ (n : Rat) := by
  refine ⟨a.ceil.toNat, Rat.le_trans Rat.le_ceil ?_⟩
  rw [← Rat.intCast_natCast]
  exact Rat.intCast_le_intCast.2 (by omega)

/-- A Cauchy sequence of rationals (the condition is symmetric in m and n). -/
def IsCau (f : Nat → Rat) : Prop := ∀ ε : Rat, 0 < ε → ∃ N, ∀ m n, N ≤ m → N ≤ n → f m - f n ≤ ε

structure Cau where
  f : Nat → Rat
  cau : IsCau f

namespace Cau

theorem ext' {a b : Cau} (h : ∀ n, a.f n = b.f n) : a = b := by
  cases a; cases b; congr; funext n; exact h n

/-- lim a ≤ lim b. -/
def Le (a b : Cau) : Prop := ∀ ε : Rat, 0 < ε → ∃ N, ∀ n, N ≤ n → a.f n - b.f n ≤ ε

theorem le_of_eventually {a b : Cau} (N : Nat) (h : ∀ n, N ≤ n → a.f n ≤ b.f n) : Le a b :=
  fun ε hε => ⟨N, fun n hn => by have := h n hn; grind⟩

theorem Le.refl (a : Cau) : Le a a := le_of_eventually 0 (fun _ _ => Rat.le_refl)

theorem Le.trans {a b c : Cau} (h1 : Le a b) (h2 : Le b c) : Le a c := fun ε hε => by
  obtain ⟨N, hN⟩ := h1 (ε / 2) (by grind)
  obtain ⟨M, hM⟩ := h2 (ε / 2) (by grind)
  refine ⟨N + M, fun n hn => ?_⟩
  have := hN n (by omega); have := hM n (by omega); grind

theorem apart {a b : Cau} (h : ¬ Le a b) : ∃ ε : Rat, 0 < ε ∧ ∃ N, ∀ n, N ≤ n → b.f n + ε ≤ a.f n := by
  have h' : ∃ ε : Rat, 0 < ε ∧ ∀ N, ∃ n, N ≤ n ∧ ε < a.f n - b.f n := by
    apply Classical.byContradiction; intro hc
    apply h; intro ε hε
    apply Classical.byContradiction; intro hn
    apply hc
    refine ⟨ε, hε, fun N => ?_⟩
    apply Classical.byContradiction; intro h3
    exact hn ⟨N, fun n hn' => Rat.not_lt.1 (fun hl => h3 ⟨n, hn', hl⟩)⟩
  obtain ⟨ε, hε, h2⟩ := h'
  obtain ⟨N, hN⟩ := a.cau (ε / 3) (by grind)
  obtain ⟨M, hM⟩ := b.cau (ε / 3) (by grind)
  obtain ⟨k, hk, hl⟩ := h2 (N + M)
  refine ⟨ε / 3, by grind, N + M, fun n hn => ?_⟩
  have := hN k n (by omega) (by omega)
  have := hM n k (by omega) (by omega)
  grind

theorem Le.total (a b : Cau) : Le a b ∨ Le b a := by
  by_cases h : Le a b
  · exact Or.inl h
  · obtain ⟨ε, hε, N, hN⟩ := apart h
    exact Or.inr (le_of_eventually N (fun n hn => by have := hN n hn; grind))

instance setoid : Setoid Cau where
  r a b := Le a b ∧ Le b a
  iseqv := ⟨fun a => ⟨Le.refl a, Le.refl a⟩, fun h => ⟨h.2, h.1⟩, fun h k => ⟨h.1.trans k.1, k.2.trans h.2⟩⟩

theorem bounded (a : Cau) : ∃ B : Rat, 0 < B ∧ ∃ N, ∀ n, N ≤ n → -B ≤ a.f n ∧ a.f n ≤ B := by
  obtain ⟨N, hN⟩ := a.cau 1 (by decide)
  by_cases h : 0 ≤ a.f N
  · refine ⟨a.f N + 1, by grind, N, fun n hn => ?_⟩
    have := hN n N hn (Nat.le_refl N); have := hN N n (Nat.le_refl N) hn; grind
  · refine ⟨-a.f N + 1, by grind, N, fun n hn => ?_⟩
    have := hN n N hn (Nat.le_refl N); have := hN N n (Nat.le_refl N) hn; grind

def const (r : Rat) : Cau := ⟨fun _ => r, fun ε hε => ⟨0, fun _ _ _ _ => by grind⟩⟩

def add (a b : Cau) : Cau := ⟨fun n => a.f n + b.f n, fun ε hε => by
  obtain ⟨N, hN⟩ := a.cau (ε / 2) (by grind)
  obtain ⟨M, hM⟩ := b.cau (ε / 2) (by grind)
  refine ⟨N + M, fun m n hm hn => ?_⟩
  have := hN m n (by omega) (by omega); have := hM m n (by omega) (by omega); grind⟩

def neg (a : Cau) : Cau := ⟨fun n => - a.f n, fun ε hε => by
  obtain ⟨N, hN⟩ := a.cau ε hε
  exact ⟨N, fun m n hm hn => by have := hN n m hn hm; grind⟩⟩

def mul (a b : Cau) : Cau := ⟨fun n => a.f n * b.f n, fun ε hε => by
  obtain ⟨A, hA, N1, h1⟩ := a.bounded
  obtain ⟨B, hB, N2, h2⟩ := b.bounded
  have hδ : 0 < ε * (A + B)⁻¹ := Noise.mul_pos' hε (Noise.inv_pos' (by grind))
  obtain ⟨N3, h3⟩ := a.cau _ hδ
  obtain ⟨N4, h4⟩ := b.cau _ hδ
  refine ⟨N1 + N2 + N3 + N4, fun m n hm hn => ?_⟩
  have a1 := h1 m (by omega)
  have a2 := h2 n (by omega)
  have a3 := h3 m n (by omega) (by omega)
  have a4 := h3 n m (by omega) (by omega)
  have a5 := h4 m n (by omega) (by omega)
  have a6 := h4 n m (by omega) (by omega)
  have p1 := Rat.mul_le_of_abs (x := a.f m) (y := b.f m - b.f n) (b := ε * (A + B)⁻¹) a1.1 a1.2 (by grind) a5
  have p2 := Rat.mul_le_of_abs (x := b.f n) (y := a.f m - a.f n) (b := ε * (A + B)⁻¹) a2.1 a2.2 (by grind) a3
  have e : A * (ε * (A + B)⁻¹) + B * (ε * (A + B)⁻¹) = ε := by grind
  grind⟩

theorem add_le_add {a b c d : Cau} (h1 : Le a b) (h2 : Le c d) : Le (add a c) (add b d) := fun ε hε => by
  obtain ⟨N, hN⟩ := h1 (ε / 2) (by grind)
  obtain ⟨M, hM⟩ := h2 (ε / 2) (by grind)
  refine ⟨N + M, fun n hn => ?_⟩
  have := hN n (by omega); have := hM n (by omega)
  show a.f n + c.f n - (b.f n + d.f n) ≤ ε
  grind

theorem neg_le_neg {a b : Cau} (h : Le a b) : Le (neg b) (neg a) := fun ε hε => by
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  show - b.f n - - a.f n ≤ ε
  grind

theorem mul_le_of_equiv {a a' : Cau} (b : Cau) (h : a ≈ a') : Le (mul a b) (mul a' b) := fun ε hε => by
  obtain ⟨B, hB, N1, h1⟩ := b.bounded
  have hδ : 0 < ε * B⁻¹ := Noise.mul_pos' hε (Noise.inv_pos' hB)
  obtain ⟨N2, h2⟩ := h.1 _ hδ
  obtain ⟨N3, h3⟩ := h.2 _ hδ
  refine ⟨N1 + N2 + N3, fun n hn => ?_⟩
  have a1 := h1 n (by omega)
  have a2 := h2 n (by omega)
  have a3 := h3 n (by omega)
  have p := Rat.mul_le_of_abs (x := b.f n) (y := a.f n - a'.f n) (b := ε * B⁻¹) a1.1 a1.2 (by grind) a2
  have e : B * (ε * B⁻¹) = ε := by grind
  show a.f n * b.f n - a'.f n * b.f n ≤ ε
  grind

theorem mul_comm' (a b : Cau) : mul a b = mul b a := ext' (fun _ => Rat.mul_comm _ _)

theorem mul_congr {a a' b b' : Cau} (h : a ≈ a') (k : b ≈ b') : mul a b ≈ mul a' b' := by
  have h1 : mul a b ≈ mul a' b := ⟨mul_le_of_equiv b h, mul_le_of_equiv b (Setoid.symm h)⟩
  have h2 : mul b a' ≈ mul b' a' := ⟨mul_le_of_equiv a' k, mul_le_of_equiv a' (Setoid.symm k)⟩
  rw [mul_comm' b, mul_comm' b'] at h2
  exact Setoid.trans h1 h2

def invPos (a : Cau) {ε : Rat} (hε : 0 < ε) {N : Nat} (h : ∀ n, N ≤ n → ε ≤ a.f n) : Cau :=
  ⟨fun n => (a.f n)⁻¹, fun η hη => by
    obtain ⟨M, hM⟩ := a.cau (η * (ε * ε)) (Noise.mul_pos' hη (Noise.mul_pos' hε hε))
    refine ⟨N + M, fun m n hm hn => ?_⟩
    have a1 := h m (by omega)
    have a2 := h n (by omega)
    have a3 := hM n m (by omega) (by omega)
    have p1 : ε * ε ≤ a.f m * a.f n := Noise.mul_le_mul4 (by grind) a1 (by grind) a2
    have p2 : η * (ε * ε) ≤ η * (a.f m * a.f n) := Noise.mul_le_left (by grind) p1
    have p3 : 0 < a.f m * a.f n := Noise.mul_pos' (by grind) (by grind)
    apply Noise.le_of_mul_le p3
    have e : a.f m * a.f n * ((a.f m)⁻¹ - (a.f n)⁻¹) = a.f n - a.f m := by
      have : a.f m ≠ 0 := by grind
      have : a.f n ≠ 0 := by grind
      grind
    rw [e]; grind⟩

end Cau

/-- The real numbers. -/
def Real : Type := Quotient Cau.setoid

scoped notation "ℝ" => Real

namespace Real
attribute [local instance] Semiring.natCast Ring.intCast

/-- The limit of a Cauchy sequence of rationals. -/
def mk (a : Cau) : ℝ := Quotient.mk Cau.setoid a

theorem ind {p : ℝ → Prop} (h : ∀ a, p (mk a)) (x : ℝ) : p x := Quotient.ind h x

theorem exists_mk (x : ℝ) : ∃ a, mk a = x := Quotient.exists_rep x

theorem mk_congr {a b : Cau} (h : ∀ n, a.f n = b.f n) : mk a = mk b := congrArg mk (Cau.ext' h)

/-- The embedding of the rationals. -/
def ofRat (r : Rat) : ℝ := mk (Cau.const r)

/-- hide a equals a, but does not unfold to it. This keeps the kernel from evaluating long sums of reals. -/
noncomputable def hide {α : Type} (a : α) : α := Classical.choose (⟨a, rfl⟩ : ∃ b, b = a)
theorem hide_eq {α : Type} (a : α) : hide a = a := Classical.choose_spec (⟨a, rfl⟩ : ∃ b, b = a)

def addImpl : ℝ → ℝ → ℝ := Quotient.lift₂ (fun a b => mk (a.add b)) (fun _ _ _ _ h k =>
  Quotient.sound ⟨Cau.add_le_add h.1 k.1, Cau.add_le_add h.2 k.2⟩)
def negImpl : ℝ → ℝ := Quotient.lift (fun a => mk a.neg) (fun _ _ h =>
  Quotient.sound ⟨Cau.neg_le_neg h.2, Cau.neg_le_neg h.1⟩)
def mulImpl : ℝ → ℝ → ℝ := Quotient.lift₂ (fun a b => mk (a.mul b)) (fun _ _ _ _ h k =>
  Quotient.sound (Cau.mul_congr h k))
def leImpl : ℝ → ℝ → Prop := Quotient.lift₂ Cau.Le (fun _ _ _ _ h k =>
  propext ⟨fun l => (h.2.trans l).trans k.1, fun l => (h.1.trans l).trans k.2⟩)

noncomputable instance : Add ℝ := ⟨hide addImpl⟩
noncomputable instance : Neg ℝ := ⟨hide negImpl⟩
noncomputable instance : Mul ℝ := ⟨hide mulImpl⟩
noncomputable instance : Sub ℝ := ⟨fun a b => a + -b⟩
noncomputable instance : LE ℝ := ⟨hide leImpl⟩
noncomputable instance : LT ℝ := ⟨fun a b => a ≤ b ∧ ¬ b ≤ a⟩

theorem mk_add (a b : Cau) : mk a + mk b = mk (a.add b) := by
  show hide addImpl _ _ = _; rw [hide_eq]; rfl
theorem mk_neg (a : Cau) : - mk a = mk a.neg := by
  show hide negImpl _ = _; rw [hide_eq]; rfl
theorem mk_mul (a b : Cau) : mk a * mk b = mk (a.mul b) := by
  show hide mulImpl _ _ = _; rw [hide_eq]; rfl
theorem mk_le {a b : Cau} : mk a ≤ mk b ↔ a.Le b := by
  show hide leImpl _ _ ↔ _; rw [hide_eq]; exact Iff.rfl

theorem ofRat_add (r s : Rat) : ofRat (r + s) = ofRat r + ofRat s := (mk_add (Cau.const r) (Cau.const s)).symm
theorem ofRat_neg (r : Rat) : ofRat (-r) = - ofRat r := (mk_neg (Cau.const r)).symm
theorem ofRat_mul (r s : Rat) : ofRat (r * s) = ofRat r * ofRat s := (mk_mul (Cau.const r) (Cau.const s)).symm

noncomputable def npow (a : ℝ) : Nat → ℝ
  | 0 => ofRat 1
  | n + 1 => npow a n * a

local macro "termwise " t:term : tactic =>
  `(tactic| (simp only [ofRat, mk_add, mk_mul, mk_neg]; exact mk_congr (fun _ => $t)))

noncomputable instance instCommRing : CommRing ℝ where
  natCast := ⟨fun n => ofRat (n : Rat)⟩
  ofNat n := ⟨ofRat (OfNat.ofNat n)⟩
  nsmul := ⟨fun n a => ofRat (n : Rat) * a⟩
  npow := ⟨npow⟩
  intCast := ⟨fun n => ofRat (n : Rat)⟩
  zsmul := ⟨fun n a => ofRat (n : Rat) * a⟩
  add_zero := ind (fun a => by show mk a + ofRat 0 = _; termwise Rat.add_zero _)
  add_comm := ind (fun _ => ind (fun _ => by termwise Rat.add_comm _ _))
  add_assoc := ind (fun _ => ind (fun _ => ind (fun _ => by termwise Rat.add_assoc _ _ _)))
  mul_assoc := ind (fun _ => ind (fun _ => ind (fun _ => by termwise Rat.mul_assoc _ _ _)))
  mul_comm := ind (fun _ => ind (fun _ => by termwise Rat.mul_comm _ _))
  mul_one := ind (fun a => by show mk a * ofRat 1 = _; termwise Rat.mul_one _)
  one_mul := ind (fun a => by show ofRat 1 * mk a = _; termwise Rat.one_mul _)
  left_distrib := ind (fun _ => ind (fun _ => ind (fun _ => by termwise Rat.mul_add _ _ _)))
  right_distrib := ind (fun _ => ind (fun _ => ind (fun _ => by termwise Rat.add_mul _ _ _)))
  zero_mul := ind (fun a => by show ofRat 0 * mk a = ofRat 0; termwise Rat.zero_mul _)
  mul_zero := ind (fun a => by show mk a * ofRat 0 = ofRat 0; termwise Rat.mul_zero _)
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ n := (congrArg ofRat (Semiring.ofNat_succ (α := Rat) n)).trans (ofRat_add _ _)
  ofNat_eq_natCast _ := rfl
  nsmul_eq_natCast_mul _ _ := rfl
  neg_add_cancel := ind (fun a => by show - mk a + mk a = ofRat 0; termwise Rat.neg_add_cancel _)
  sub_eq_add_neg _ _ := rfl
  neg_zsmul i := ind (fun a => by
    show ofRat ((-i : Int) : Rat) * mk a = - (ofRat (i : Rat) * mk a)
    rw [Rat.intCast_neg]; termwise Rat.neg_mul _ _)
  zsmul_natCast_eq_nsmul _ _ := rfl
  intCast_ofNat _ := rfl
  intCast_neg i := ofRat_neg (i : Rat)

instance instIsLinearOrder : Std.IsLinearOrder ℝ where
  le_refl := ind (fun a => mk_le.2 (Cau.Le.refl a))
  le_trans := ind (fun _ => ind (fun _ => ind (fun _ h k => mk_le.2 ((mk_le.1 h).trans (mk_le.1 k)))))
  le_antisymm := ind (fun _ => ind (fun _ h k => Quotient.sound ⟨mk_le.1 h, mk_le.1 k⟩))
  le_total := ind (fun a => ind (fun b => (Cau.Le.total a b).imp mk_le.2 mk_le.2))

instance instLawfulOrderLT : Std.LawfulOrderLT ℝ := ⟨fun _ _ => Iff.rfl⟩

instance instOrderedAdd : OrderedAdd ℝ where
  add_le_left_iff := by
    intro a b c
    obtain ⟨a, rfl⟩ := exists_mk a
    obtain ⟨b, rfl⟩ := exists_mk b
    obtain ⟨c, rfl⟩ := exists_mk c
    rw [mk_add, mk_add, mk_le, mk_le]
    refine ⟨fun h => Cau.add_le_add h (Cau.Le.refl c), fun h ε hε => ?_⟩
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn => ?_⟩
    have : a.f n + c.f n - (b.f n + c.f n) ≤ ε := hN n hn
    grind

theorem pos_mk {a : Cau} : (0 : ℝ) < mk a ↔ ∃ ε : Rat, 0 < ε ∧ ∃ N, ∀ n, N ≤ n → ε ≤ a.f n := by
  show mk (Cau.const 0) ≤ mk a ∧ ¬ mk a ≤ mk (Cau.const 0) ↔ _
  rw [mk_le, mk_le]
  constructor
  · intro h
    obtain ⟨ε, hε, N, hN⟩ := Cau.apart h.2
    exact ⟨ε, hε, N, fun n hn => by have : (0 : Rat) + ε ≤ a.f n := hN n hn; grind⟩
  · intro ⟨ε, hε, N, hN⟩
    refine ⟨Cau.le_of_eventually N (fun n hn => ?_), fun h => ?_⟩
    · have := hN n hn
      show (0 : Rat) ≤ a.f n
      grind
    · obtain ⟨M, hM⟩ := h (ε / 2) (by grind)
      have h1 : a.f (N + M) - 0 ≤ ε / 2 := hM _ (by omega)
      have := hN (N + M) (by omega)
      grind

protected theorem mul_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  obtain ⟨a, rfl⟩ := exists_mk a
  obtain ⟨b, rfl⟩ := exists_mk b
  obtain ⟨ε, hε, N, hN⟩ := pos_mk.1 ha
  obtain ⟨η, hη, M, hM⟩ := pos_mk.1 hb
  rw [mk_mul]
  refine pos_mk.2 ⟨ε * η, Noise.mul_pos' hε hη, N + M, fun n hn => ?_⟩
  exact Noise.mul_le_mul4 (by grind) (hN n (by omega)) (by grind) (hM n (by omega))

instance instOrderedRing : OrderedRing ℝ where
  zero_lt_one := pos_mk.2 ⟨1, by decide, 0, fun _ _ => Rat.le_refl⟩
  mul_lt_mul_of_pos_left {a b c} h hc := by
    have := Real.mul_pos hc (OrderedAdd.sub_pos_iff.2 h)
    apply OrderedAdd.sub_pos_iff.1
    rwa [show c * b - c * a = c * (b - a) by grind]
  mul_lt_mul_of_pos_right {a b c} h hc := by
    have := Real.mul_pos hc (OrderedAdd.sub_pos_iff.2 h)
    apply OrderedAdd.sub_pos_iff.1
    rwa [show b * c - a * c = c * (b - a) by grind]

theorem exists_inv_pos {a : ℝ} (ha : 0 < a) : ∃ b, a * b = 1 := by
  obtain ⟨a, rfl⟩ := exists_mk a
  obtain ⟨ε, hε, N, hN⟩ := pos_mk.1 ha
  refine ⟨mk (a.invPos hε hN), (mk_mul _ _).trans (Quotient.sound
    ⟨Cau.le_of_eventually N (fun n hn => ?_), Cau.le_of_eventually N (fun n hn => ?_)⟩)⟩
  all_goals
    have h : a.f n * (a.f n)⁻¹ = 1 := Rat.mul_inv_cancel _ (by have := hN n hn; grind)
  · show a.f n * (a.f n)⁻¹ ≤ 1
    grind
  · show 1 ≤ a.f n * (a.f n)⁻¹
    grind

theorem exists_inv {a : ℝ} (h : a ≠ 0) : ∃ b, a * b = 1 := by
  rcases LinearOrder.trichotomy a 0 with h1 | h1 | h1
  · obtain ⟨b, hb⟩ := exists_inv_pos (OrderedAdd.neg_pos_iff.2 h1)
    exact ⟨-b, by grind⟩
  · exact absurd h1 h
  · exact exists_inv_pos h1

open Classical in
noncomputable def inv (a : ℝ) : ℝ := if h : a = 0 then 0 else Classical.choose (exists_inv h)

theorem mul_inv {a : ℝ} (h : a ≠ 0) : a * inv a = 1 := by
  unfold inv; rw [dif_neg h]; exact Classical.choose_spec (exists_inv h)

theorem inv_zero' : inv 0 = 0 := by unfold inv; rw [dif_pos rfl]

theorem zero_ne_one' : (0 : ℝ) ≠ 1 := Preorder.ne_of_lt OrderedRing.zero_lt_one

theorem inv_inv' (a : ℝ) : inv (inv a) = a := by
  by_cases ha : a = 0
  · rw [ha, inv_zero', inv_zero']
  · have h1 := mul_inv ha
    have hb : inv a ≠ 0 := fun e => by rw [e, Semiring.mul_zero] at h1; exact zero_ne_one' h1
    have h2 := mul_inv hb
    generalize inv (inv a) = c at *
    generalize inv a = b at *
    calc c = (a * b) * c := by rw [h1, Semiring.one_mul]
      _ = a * (b * c) := Semiring.mul_assoc _ _ _
      _ = a := by rw [h2, Semiring.mul_one]

noncomputable def zpow (a : ℝ) : Int → ℝ
  | .ofNat n => a ^ n
  | .negSucc n => inv (a ^ (n + 1))

noncomputable instance instField : Field ℝ where
  toCommRing := instCommRing
  inv := inv
  div a b := a * inv b
  zpow := ⟨zpow⟩
  div_eq_mul_inv _ _ := rfl
  zero_ne_one := zero_ne_one'
  inv_zero := inv_zero'
  mul_inv_cancel := mul_inv
  zpow_zero _ := rfl
  zpow_succ _ _ := rfl
  zpow_neg a n := by
    show zpow a (-n) = inv (zpow a n)
    match n with
    | .ofNat 0 =>
      have := mul_inv (a := 1) (fun e => zero_ne_one' e.symm)
      rw [Semiring.one_mul] at this
      exact this.symm
    | .ofNat (k + 1) => rfl
    | .negSucc k => exact (inv_inv' _).symm

theorem ofRat_le {r s : Rat} : ofRat r ≤ ofRat s ↔ r ≤ s := by
  constructor
  · intro h
    apply Rat.not_lt.1; intro hl
    obtain ⟨N, hN⟩ := (mk_le (a := Cau.const r) (b := Cau.const s)).1 h ((r - s) / 2) (by grind)
    have : r - s ≤ (r - s) / 2 := hN N (Nat.le_refl N)
    grind
  · intro h; exact mk_le.2 (Cau.le_of_eventually 0 (fun _ _ => h))

theorem ofRat_lt {r s : Rat} : ofRat r < ofRat s ↔ r < s := by
  show ofRat r ≤ ofRat s ∧ ¬ ofRat s ≤ ofRat r ↔ _
  rw [ofRat_le, ofRat_le]; grind

theorem ofRat_inj {r s : Rat} (h : ofRat r = ofRat s) : r = s :=
  Rat.le_antisymm (ofRat_le.1 (h ▸ Std.le_refl _)) (ofRat_le.1 (h ▸ Std.le_refl _))

theorem ofRat_zero : ofRat 0 = 0 := rfl
theorem ofRat_one : ofRat 1 = 1 := rfl
theorem ofRat_ofNat (n : Nat) : ofRat (OfNat.ofNat n) = OfNat.ofNat n := rfl
theorem ofRat_natCast (n : Nat) : ofRat (n : Rat) = (n : ℝ) := rfl
theorem ofRat_intCast (n : Int) : ofRat (n : Rat) = (n : ℝ) := rfl
theorem ofRat_sub (r s : Rat) : ofRat (r - s) = ofRat r - ofRat s := by
  rw [Rat.sub_eq_add_neg, ofRat_add, ofRat_neg]; rfl

theorem ofRat_inv (r : Rat) : ofRat r⁻¹ = (ofRat r)⁻¹ := by
  by_cases h : r = 0
  · subst h; rw [Rat.inv_zero, ofRat_zero, Field.inv_zero]
  · apply Field.eq_inv_of_mul_eq_one
    rw [← ofRat_mul, Rat.inv_mul_cancel _ h]; rfl

theorem ofRat_div (r s : Rat) : ofRat (r / s) = ofRat r / ofRat s := by
  rw [Rat.div_def, ofRat_mul, ofRat_inv, Field.div_eq_mul_inv]

theorem ofRat_pow (r : Rat) (n : Nat) : ofRat (r ^ n) = ofRat r ^ n := by
  induction n with
  | zero => rw [Rat.pow_zero, Semiring.pow_zero]; rfl
  | succ n ih => rw [Rat.pow_succ, Semiring.pow_succ, ofRat_mul, ih]

theorem mk_le_ofRat {a : Cau} {r : Rat} (N : Nat) (h : ∀ n, N ≤ n → a.f n ≤ r) : mk a ≤ ofRat r :=
  mk_le.2 (Cau.le_of_eventually N h)
theorem ofRat_le_mk {a : Cau} {r : Rat} (N : Nat) (h : ∀ n, N ≤ n → r ≤ a.f n) : ofRat r ≤ mk a :=
  mk_le.2 (Cau.le_of_eventually N h)

theorem mk_limit (a : Cau) (ε : Rat) (hε : 0 < ε) :
    ∃ N, ∀ n, N ≤ n → mk a ≤ ofRat (a.f n) + ofRat ε ∧ ofRat (a.f n) ≤ mk a + ofRat ε := by
  obtain ⟨N, hN⟩ := a.cau ε hε
  refine ⟨N, fun n hn => ⟨ofRat_add _ _ ▸ mk_le_ofRat (r := a.f n + ε) N (fun m hm => ?_), ?_⟩⟩
  · have := hN m n hm hn; grind
  · have := ofRat_le_mk (a := a) (r := a.f n - ε) N (fun m hm => by have := hN n m hn hm; grind)
    rw [ofRat_sub] at this; grind

theorem archimedean (x : ℝ) : ∃ n : Nat, x ≤ (n : ℝ) := by
  obtain ⟨a, rfl⟩ := exists_mk x
  obtain ⟨B, _, N, hN⟩ := a.bounded
  obtain ⟨n, hn⟩ := Rat.exists_nat_ge B
  exact ⟨n, mk_le_ofRat N (fun m hm => Rat.le_trans (hN m hm).2 hn)⟩

theorem exists_pos_rat_le {x : ℝ} (hx : 0 < x) : ∃ ε : Rat, 0 < ε ∧ ofRat ε ≤ x := by
  obtain ⟨a, rfl⟩ := exists_mk x
  obtain ⟨ε, hε, N, hN⟩ := pos_mk.1 hx
  exact ⟨ε, hε, ofRat_le_mk N hN⟩

theorem exists_rat_near (x : ℝ) (ε : Rat) (hε : 0 < ε) :
    ∃ r : Rat, x ≤ ofRat r + ofRat ε ∧ ofRat r ≤ x + ofRat ε := by
  obtain ⟨a, rfl⟩ := exists_mk x
  obtain ⟨N, hN⟩ := mk_limit a ε hε
  exact ⟨_, hN N (Nat.le_refl N)⟩

theorem inv_succ_small (ε : Rat) (hε : 0 < ε) : ∃ N : Nat, ∀ n : Nat, N ≤ n → ((n : Rat) + 1)⁻¹ ≤ ε := by
  obtain ⟨N, hN⟩ := Rat.exists_nat_ge ε⁻¹
  refine ⟨N, fun n hn => ?_⟩
  have h1 : (N : Rat) ≤ (n : Rat) := Rat.natCast_le_natCast.2 hn
  have h2 : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  have h3 : ε * ε⁻¹ ≤ ε * ((n : Rat) + 1) := Noise.mul_le_left (by grind) (by grind)
  have h4 : ε * ε⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  apply Noise.le_of_mul_le (c := (n : Rat) + 1) (by grind)
  have h5 : ((n : Rat) + 1) * ((n : Rat) + 1)⁻¹ = 1 := Rat.mul_inv_cancel _ (by grind)
  grind

theorem complete (x : Nat → ℝ) (hx : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ m n, N ≤ m → N ≤ n → x m - x n ≤ ε) :
    ∃ y : ℝ, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n, N ≤ n → x n - y ≤ ε ∧ y - x n ≤ ε := by
  have hq : ∀ n : Nat, ∃ r : Rat, x n ≤ ofRat r + ofRat ((n : Rat) + 1)⁻¹ ∧ ofRat r ≤ x n + ofRat ((n : Rat) + 1)⁻¹ :=
    fun n => exists_rat_near _ _ (Noise.inv_pos' (by have : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg; grind))
  obtain ⟨r, hr⟩ := Classical.axiomOfChoice hq
  have three : ∀ ε : Rat, ofRat ε = ofRat (ε / 3) + ofRat (ε / 3) + ofRat (ε / 3) := fun ε => by
    rw [← ofRat_add, ← ofRat_add]; congr 1; grind
  have hc : IsCau r := fun ε hε => by
    obtain ⟨N, hN⟩ := hx (ofRat (ε / 3)) (ofRat_lt.2 (by grind))
    obtain ⟨M, hM⟩ := inv_succ_small (ε / 3) (by grind)
    refine ⟨N + M, fun m n hm hn => ofRat_le.1 ?_⟩
    have a1 := hN m n (by omega) (by omega)
    have a2 := ofRat_le.2 (hM m (by omega))
    have a3 := ofRat_le.2 (hM n (by omega))
    have a4 := (hr m).2
    have a5 := (hr n).1
    rw [ofRat_sub, three ε]; grind
  refine ⟨mk ⟨r, hc⟩, fun ε hε => ?_⟩
  obtain ⟨η, hη, hle⟩ := exists_pos_rat_le hε
  obtain ⟨N, hN⟩ := mk_limit ⟨r, hc⟩ (η / 3) (by grind)
  obtain ⟨M, hM⟩ := inv_succ_small (η / 3) (by grind)
  refine ⟨N + M, fun n hn => ?_⟩
  have a1 := hN n (by omega)
  have a2 := ofRat_le.2 (hM n (by omega))
  have a3 := hr n
  have a4 := three η
  have a5 : (0 : ℝ) < ofRat (η / 3) := ofRat_lt.2 (by grind)
  dsimp only at a1
  constructor <;> grind

end Real
end Sig
