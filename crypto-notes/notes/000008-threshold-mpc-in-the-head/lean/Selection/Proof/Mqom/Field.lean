import Faest.Proof.GF
import Faest.Proof.Bits
import Selection.Spec.Mqom.Field
/-! The extension field is a commutative ring of characteristic 2, and the encodings are additive. -/
namespace Selection.Mqom
open Faest Lean.Grind
variable {P : Params}

instance : IsCharP K 2 := GF.isCharP_of_pos (by decide)
instance char8 : IsCharP (GF 8) 2 := GF.isCharP_of_pos (by decide)

instance : Std.Associative (α := K) (· + ·) := ⟨GF.add_assoc⟩
instance : Std.LawfulIdentity (α := K) (· + ·) 0 where
  left_id := GF.zero_add
  right_id := GF.add_zero

namespace L
@[ext] theorem ext {a b : L P} (h : a.val = b.val) : a = b := by cases a; cases b; simp_all
@[simp] theorem val_add (a b : L P) : (a + b).val = a.val ^^^ b.val := rfl
@[simp] theorem val_zero : (0 : L P).val = 0 := rfl
instance : One (L P) := ⟨⟨1⟩⟩

protected theorem add_self (a : L P) : a + a = 0 := ext (by simp)
protected theorem add_zero (a : L P) : a + 0 = a := ext (by simp)
protected theorem zero_add (a : L P) : 0 + a = a := ext (by simp)
protected theorem add_comm (a b : L P) : a + b = b + a := ext (BitVec.xor_comm _ _)
protected theorem add_assoc (a b c : L P) : a + b + c = a + (b + c) := ext (BitVec.xor_assoc _ _ _)

def lo (x : BitVec 16) : GF 8 := ⟨x.extractLsb' 0 8⟩
def hi (x : BitVec 16) : GF 8 := ⟨x.extractLsb' 8 8⟩
theorem ext16 {a b : BitVec 16} (h : lo a = lo b) (h' : hi a = hi b) : a = b := by
  apply bv_ext; intro i hi
  by_cases c : i < 8
  · simpa [lo, c] using congrArg (·.val.getLsbD i) h
  · have := congrArg (·.val.getLsbD (i - 8)) h'
    simp only [L.hi, BitVec.getLsbD_extractLsb', show 8 + (i - 8) = i by omega, show i - 8 < 8 by omega] at this
    simpa using this
theorem lo_xor (a b) : lo (a ^^^ b) = lo a + lo b := GF.ext (by ext i; simp [lo])
theorem hi_xor (a b) : hi (a ^^^ b) = hi a + hi b := GF.ext (by ext i; simp [hi])
theorem lo_append (a b : GF 8) : lo (a.val ++ b.val) = b := GF.ext (by
  apply bv_ext; intro i h; rw [lo, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [h])
theorem hi_append (a b : GF 8) : hi (a.val ++ b.val) = a := GF.ext (by
  apply bv_ext; intro i h; rw [hi, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, ite_eq_right (by omega)]; simp [h])
theorem lo_mul (a b) : lo (mul16 a b) = lo a * lo b + hi a * hi b * ⟨0x20⟩ := lo_append _ _
theorem hi_mul (a b) : hi (mul16 a b) = lo a * hi b + hi a * lo b + hi a * hi b := hi_append _ _
theorem lo_one : lo 1 = 1 := by decide
theorem hi_one : hi 1 = 0 := by decide

theorem mul16_comm (a b) : mul16 a b = mul16 b a :=
  ext16 (by simp only [lo_mul]; grind) (by simp only [hi_mul]; grind)
theorem mul16_assoc (a b c) : mul16 (mul16 a b) c = mul16 a (mul16 b c) :=
  ext16 (by simp only [lo_mul, hi_mul]; grind) (by simp only [lo_mul, hi_mul]; grind)
theorem mul16_one (a) : mul16 a 1 = a :=
  ext16 (by simp only [lo_mul, lo_one, hi_one]; grind) (by simp only [hi_mul, lo_one, hi_one]; grind)
theorem mul16_xor (a b c) : mul16 a (b ^^^ c) = mul16 a b ^^^ mul16 a c :=
  ext16 (by simp only [lo_mul, lo_xor, hi_xor]; grind) (by simp only [hi_mul, lo_xor, hi_xor]; grind)

protected theorem mul_comm (a b : L P) : a * b = b * a := by
  cases P
  · exact ext (congrArg GF.val (GF.mul_comm (⟨a.val⟩ : GF 8) ⟨b.val⟩))
  all_goals exact ext (mul16_comm _ _)
protected theorem mul_assoc (a b c : L P) : a * b * c = a * (b * c) := by
  cases P
  · exact ext (congrArg GF.val (GF.mul_assoc (⟨a.val⟩ : GF 8) ⟨b.val⟩ ⟨c.val⟩))
  all_goals exact ext (mul16_assoc _ _ _)
protected theorem mul_one (a : L P) : a * 1 = a := by
  cases P
  · exact ext (congrArg GF.val (GF.mul_one (⟨a.val⟩ : GF 8)))
  all_goals exact ext (mul16_one _)
protected theorem mul_add (a b c : L P) : a * (b + c) = a * b + a * c := by
  cases P
  · exact ext (congrArg GF.val (GF.mul_add (⟨a.val⟩ : GF 8) ⟨b.val⟩ ⟨c.val⟩))
  all_goals exact ext (mul16_xor _ _ _)
protected theorem mul_zero (a : L P) : a * 0 = 0 := by
  rw [← L.add_self 0, L.mul_add, L.add_self, L.add_self]
protected theorem zero_mul (a : L P) : 0 * a = 0 := by rw [L.mul_comm, L.mul_zero]
protected theorem one_mul (a : L P) : 1 * a = a := by rw [L.mul_comm, L.mul_one]
protected theorem add_mul (a b c : L P) : (a + b) * c = a * c + b * c := by
  rw [L.mul_comm, L.mul_add, L.mul_comm c, L.mul_comm c]

@[reducible] def ofNat' : (k : Nat) → OfNat (L P) k
  | 0 => ⟨0⟩
  | 1 => ⟨1⟩
  | k + 2 => ⟨if k % 2 = 1 then 1 else 0⟩

def castN (k : Nat) : L P := if k % 2 = 1 then 1 else 0

theorem ofNat'_eq (k : Nat) : (ofNat' (P := P) k).ofNat = castN k := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | k + 2 => show (if k % 2 = 1 then (1 : L P) else 0) = castN (k + 2)
             simp [castN]

theorem castN_succ (k : Nat) : (castN (k + 1) : L P) = castN k + 1 := by
  unfold castN
  by_cases h : k % 2 = 1
  · rw [ite_eq_left h, ite_eq_right (by omega), L.add_self]
  · rw [ite_eq_right h, ite_eq_left (by omega), L.zero_add]

def npow (a : L P) : Nat → L P
  | 0 => 1
  | k + 1 => npow a k * a

instance : CommRing (L P) where
  neg a := a
  sub a b := a + b
  natCast := ⟨castN⟩
  ofNat := ofNat'
  nsmul := ⟨fun k a => castN k * a⟩
  npow := ⟨npow⟩
  add_zero := L.add_zero
  add_comm := L.add_comm
  add_assoc := L.add_assoc
  mul_assoc := L.mul_assoc
  mul_one := L.mul_one
  left_distrib := L.mul_add
  zero_mul := L.zero_mul
  pow_zero _ := rfl
  pow_succ _ _ := rfl
  ofNat_succ := fun a => by
    show (ofNat' (a + 1)).ofNat = (ofNat' a).ofNat + 1
    rw [ofNat'_eq, ofNat'_eq, castN_succ]
  ofNat_eq_natCast := fun a => ofNat'_eq a
  intCast := ⟨fun i => castN i.natAbs⟩
  zsmul := ⟨fun i a => castN i.natAbs * a⟩
  neg_add_cancel := L.add_self
  sub_eq_add_neg := fun _ _ => rfl
  neg_zsmul := fun i a => by
    show castN (-i).natAbs * a = castN i.natAbs * a
    rw [Int.natAbs_neg]
  intCast_ofNat := fun a => (ofNat'_eq a).symm
  intCast_neg := fun i => by
    show castN (-i).natAbs = castN i.natAbs
    rw [Int.natAbs_neg]
  mul_comm := L.mul_comm
  one_mul := L.one_mul
  mul_zero := L.mul_zero
  right_distrib := L.add_mul

theorem zero_ne_one : (0 : L P) ≠ 1 := by cases P <;> decide

instance : IsCharP (L P) 2 where
  ofNat_ext_iff := fun {x y} => by
    show (ofNat' x).ofNat = (ofNat' y).ofNat ↔ _
    rw [ofNat'_eq, ofNat'_eq]; unfold castN
    have := zero_ne_one (P := P)
    by_cases hx : x % 2 = 1 <;> by_cases hy : y % 2 = 1 <;> simp [hx, hy, this, this.symm] <;> omega
end L

/-- The constants in `lift` are the powers of a root of `ρ⁴ + ρ + 1`. -/
theorem lift_mul (x y : BitVec P.base) : (lift x * lift y : L P) =
    lift (BitVec.ofNat _ (pmod (clmul x.toNat y.toNat) 0x13)) := by
  cases P <;> revert x y <;> decide +kernel

theorem lift_xor (x y : BitVec P.base) : (lift (x ^^^ y) : L P) = lift x + lift y := by
  simp only [lift, BitVec.getLsbD_xor]
  generalize x.getLsbD 0 = x0, x.getLsbD 1 = x1, x.getLsbD 2 = x2, x.getLsbD 3 = x3
  generalize y.getLsbD 0 = y0, y.getLsbD 1 = y1, y.getLsbD 2 = y2, y.getLsbD 3 = y3
  have h (a b : Bool) (c : L P) : (if (a ^^ b) = true then c else 0) = (if a then c else 0) + (if b then c else 0) := by
    cases a <;> cases b <;> simp <;> grind
  simp only [h]; grind

theorem extract_xor {n : Nat} (x y : BitVec n) (s k : Nat) :
    (x ^^^ y).extractLsb' s k = x.extractLsb' s k ^^^ y.extractLsb' s k := by ext i; simp

theorem coord_add (a b a' b' : K) (c : Fin P.n) : (coord (a + a') (b + b') c : L P) = coord a b c + coord a' b' c := by
  unfold coord; split <;> rw [GF.val_add, extract_xor, lift_xor]

theorem tail_le : P.tail ≤ 128 := by cases P <;> decide

theorem bit_cut (u : K) (i : Nat) : (cut P u).val.getLsbD i = (decide (i < P.tail) && u.val.getLsbD i) := by
  have := tail_le (P := P)
  simp only [cut, BitVec.getLsbD_setWidth]; grind
theorem bit_maskShare (u v : K) {i : Nat} (hi : i < 128) : (maskShare P u v).val.getLsbD i =
    if P.tail + i < 128 then u.val.getLsbD (P.tail + i) else v.val.getLsbD (P.tail + i - 128) := by
  simp only [maskShare, BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]

theorem cut_add (u v : K) : cut P (u + v) = cut P u + cut P v := GF.ext <| bv_ext fun i _ => by
  simp only [GF.val_add, BitVec.getLsbD_xor, bit_cut]; grind
theorem cut_cut (u : K) : cut P (cut P u) = cut P u := GF.ext <| bv_ext fun i _ => by simp only [bit_cut]; grind
theorem cut_join (u v : K) : cut P (cut P u + (v + cut P v)) = cut P u := by
  simp only [cut_add, cut_cut]; grind
theorem maskShare_add (u v u' v' : K) : maskShare P (u + u') (v + v') = maskShare P u v + maskShare P u' v' :=
  GF.ext <| bv_ext fun i hi => by
    simp only [GF.val_add, BitVec.getLsbD_xor, bit_maskShare _ _ hi]; split <;> rfl
theorem maskShare_zero : maskShare P 0 0 = 0 := by
  have := maskShare_add (P := P) 0 0 0 0
  rwa [GF.add_self, GF.add_self] at this

theorem sizes : (P.base = 4 ∧ P.n = 64 ∧ P.tail = 128) ∨ (P.base = 1 ∧ P.n = 160 ∧ P.tail = 32) := by
  cases P <;> decide
theorem tail_bit (c i : Nat) : c < P.n → i < P.base → ¬P.base * c < 128 → P.base * c % 128 + i < P.tail := by
  rcases sizes (P := P) with ⟨a, b, c⟩ | ⟨a, b, c⟩ <;> rw [a, b, c] <;> omega

theorem coord_cut (u v : K) (c : Fin P.n) : (coord u (cut P v) c : L P) = coord u v c := by
  unfold coord; split
  · rfl
  · refine congrArg _ (bv_ext fun i hi => ?_)
    have := tail_bit c i c.isLt hi ‹_›
    simp [bit_cut, this]

/-- The three parts of a stream determine it. -/
theorem stream_ext {u v u' v' : K} (h1 : cut P u = cut P u') (h2 : maskShare P u v = maskShare P u' v')
    (h3 : v + cut P v = v' + cut P v') : u = u' ∧ v = v' := by
  have := tail_le (P := P)
  constructor <;> refine GF.ext (bv_ext fun i hi => ?_) <;> by_cases h : i < P.tail
  · simpa [bit_cut, h] using congrArg (·.val.getLsbD i) h1
  · have := congrArg (·.val.getLsbD (i - P.tail)) h2
    simp only [bit_maskShare _ _ (show i - P.tail < 128 by omega), show P.tail + (i - P.tail) = i by omega, hi,
      ite_true] at this
    exact this
  · have := congrArg (·.val.getLsbD (i + 128 - P.tail)) h2
    simp only [bit_maskShare _ _ (show i + 128 - P.tail < 128 by omega), show P.tail + (i + 128 - P.tail) = i + 128 by omega,
      Nat.add_sub_cancel, ite_eq_right (show ¬i + 128 < 128 by omega)] at this
    exact this
  · simpa [bit_cut, h] using congrArg (·.val.getLsbD i) h3

theorem eta_mul_b : P.eta * P.b = 128 := by cases P <;> rfl
theorem b_pos : 0 < P.b := by cases P <;> decide

theorem elem_pack (v : Vector (L P) P.eta) (c : Fin P.eta) : elem (pack v 128) c = v[c] := by
  apply L.ext; apply bv_ext; intro i hi
  have h1 : P.b * c + i < 128 := by
    have : P.b * (c + 1) ≤ P.b * P.eta := Nat.mul_le_mul_left _ c.isLt
    rw [Nat.mul_comm _ P.eta, eta_mul_b, Nat.mul_add] at this; omega
  simp only [elem, pack, BitVec.getLsbD_extractLsb', getLsbD_bvOfFn, hi, h1, decide_true, Bool.true_and,
    Nat.mul_add_div b_pos, Nat.div_eq_of_lt hi, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.add_zero]
  simp [Vector.getD]

theorem eq_of_elem {a b : K} (h : ∀ c : Fin P.eta, (elem a.val c : L P) = elem b.val c) : a = b := by
  apply GF.ext; apply bv_ext; intro i hi
  have hc : i / P.b < P.eta := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, eta_mul_b]; exact hi)
  have := congrArg (·.val.getLsbD (i % P.b)) (h ⟨_, hc⟩)
  simpa [elem, Nat.mod_lt _ b_pos, Nat.div_add_mod] using this

/-! Vectors -/
variable {n k : Nat}

theorem sum_map_add {α : Type} (l : List α) (f g : α → L P) :
    (l.map fun a => f a + g a).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp [L.add_self]
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; grind
theorem sum_map_mul {α : Type} (l : List α) (r : L P) (f : α → L P) :
    (l.map fun a => r * f a).sum = r * (l.map f).sum := by
  induction l with
  | nil => simp [L.mul_zero]
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih]; grind

theorem dot_comm (u v : Vector (L P) n) : dot u v = dot v u := by simp only [dot, L.mul_comm]
theorem dot_add (u v w : Vector (L P) n) : dot u (v + w) = dot u v + dot u w := by
  simp only [dot, ← sum_map_add]; congr 2; funext c; simp [L.mul_add]
theorem dot_scale (r : L P) (u v : Vector (L P) n) : dot u (scale r v) = r * dot u v := by
  simp only [dot, ← sum_map_mul]; congr 2; funext c; simp [scale]; grind
theorem add_dot (u v w : Vector (L P) n) : dot (u + v) w = dot u w + dot v w := by
  rw [dot_comm, dot_add, dot_comm w, dot_comm w]
theorem scale_dot (r : L P) (u v : Vector (L P) n) : dot (scale r u) v = r * dot u v := by
  rw [dot_comm, dot_scale, dot_comm]
theorem mulVec_add (A : Vector (Vector (L P) n) k) (v w) : mulVec A (v + w) = mulVec A v + mulVec A w := by
  ext i hi : 1; simp [mulVec, dot_add]
theorem mulVec_scale (A : Vector (Vector (L P) n) k) (r v) : mulVec A (scale r v) = scale r (mulVec A v) := by
  ext i hi : 1; simp [mulVec, dot_scale, scale.eq_1 r (Vector.map _ _)]

/-- The equation of the verifier, for one quadratic form. -/
theorem quadratic_eval (A : Vector (Vector (L P) n) n) (b x x₀ : Vector (L P) n) (r : L P) :
    dot (mulVec A (x₀ + scale r x) + scale r b) (x₀ + scale r x) + dot (mulVec A x + b) x * (r * r) =
      dot (mulVec A x₀) x₀ + r * (dot (mulVec A x₀) x + dot (mulVec A x + b) x₀) := by
  simp only [mulVec_add, mulVec_scale, add_dot, dot_add, scale_dot, dot_scale]; grind

end Selection.Mqom
