import Rep3.Spec.Fields
import Faest.Proof.GF
import Faest.Proof.GFIrred
import Faest.Proof.BitsLin
/-! The subfields, their encodings, and sums. -/
namespace Faest.Rep3
variable {ι κ : Type}

@[simp] theorem K.add_zero (a : K) : a + 0 = a := by grind
@[simp] theorem K.zero_add (a : K) : 0 + a = a := by grind
@[simp] theorem K.add_self (a : K) : a + a = 0 := by grind
@[simp] theorem K.mul_zero (a : K) : a * 0 = 0 := by grind
@[simp] theorem K.zero_mul (a : K) : 0 * a = 0 := by grind
@[simp] theorem K.mul_one (a : K) : a * 1 = a := by grind
@[simp] theorem K.one_mul (a : K) : 1 * a = a := by grind

@[simp] theorem total_nil (f : ι → K) : total [] f = 0 := rfl
@[simp] theorem total_cons (a : ι) (l) (f : ι → K) : total (a :: l) f = f a + total l f := rfl
@[simp] theorem total_append (l m : List ι) (f : ι → K) : total (l ++ m) f = total l f + total m f := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.cons_append, total_cons, ih]; grind
theorem total_congr {l : List ι} {f g : ι → K} (h : ∀ i ∈ l, f i = g i) : total l f = total l g := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [total_cons, total_cons, h a (.head _), ih fun i m => h i (.tail _ m)]
@[simp] theorem total_zero (l : List ι) : total l (fun _ => 0) = 0 := by induction l <;> simp [*]
theorem total_eq_zero {l : List ι} {f : ι → K} (h : ∀ i ∈ l, f i = 0) : total l f = 0 := (total_congr h).trans (total_zero l)
theorem total_add (l : List ι) (f g : ι → K) : total l (fun i => f i + g i) = total l f + total l g := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [total_cons, ih]; grind
theorem map_total (φ : K → K) (h : ∀ a b, φ (a + b) = φ a + φ b) (l : List ι) (f : ι → K) :
    φ (total l f) = total l fun i => φ (f i) := by
  induction l with
  | nil => simpa using h 0 0
  | cons a l ih => simp only [total_cons, h, ih]
theorem mul_total (c : K) (l : List ι) (f : ι → K) : c * total l f = total l fun i => c * f i := map_total (c * ·) (by grind) l f
theorem total_mul (c : K) (l : List ι) (f : ι → K) : total l f * c = total l fun i => f i * c := map_total (· * c) (by grind) l f
@[simp] theorem total_map (l : List κ) (g : κ → ι) (f : ι → K) : total (l.map g) f = total l fun i => f (g i) := by
  induction l <;> simp [*]
theorem total_flatMap (l : List κ) (g : κ → List ι) (f : ι → K) : total (l.flatMap g) f = total l fun i => total (g i) f := by
  induction l <;> simp [*]
theorem total_comm (l : List ι) (m : List κ) (f : ι → κ → K) :
    total l (fun i => total m (f i)) = total m fun j => total l (f · j) := by
  induction l <;> simp [total_add, *]
theorem total_range_succ (n : Nat) (f : Nat → K) : total (List.range (n + 1)) f = total (List.range n) f + f n := by
  simp [List.range_succ]

theorem K.g_sq : K.g * K.g = K.g + 1 := by decide +kernel
theorem K.w_sq : K.w * K.w = K.w + K.g := by decide +kernel
theorem K.coord_add (x y : K) (i) : K.coord (x + y) i = (K.coord x i ^^ K.coord y i) := dot_xor_left ..
@[simp] theorem K.coord_zero (i) : K.coord 0 i = false := by simpa using K.coord_add 0 0 i
theorem K.bit_add (x y : K) : K.bit (x + y) = (K.bit x ^^ K.bit y) := K.coord_add x y 0
@[simp] theorem K.bit_zero : K.bit 0 = false := K.coord_zero 0
@[simp] theorem K.bit_ofBool : ∀ b, K.bit (.ofBool b) = b := by decide +kernel
@[simp] theorem K.bit_one : K.bit 1 = true := K.bit_ofBool true

namespace Subfield
variable (F : Subfield)

theorem size_pos : 0 < F.size := by cases F <;> decide
theorem size_le : F.size ≤ 128 := by cases F <;> decide
@[simp] theorem length_encode (x : K) : (F.encode x).length = F.size := by cases F <;> simp [encode, size]

theorem decode_congr {l m : Bits} (h : ∀ i, i < F.size → l.getD i false = m.getD i false) : F.decode l = F.decode m := by
  unfold decode; split
  next e => subst e; rw [ofBits_congr (n := 128) h]
  next => exact total_congr fun i hi => by rw [h i (List.mem_range.1 hi)]

theorem decode_xor {l m n : Bits} (h : ∀ i, i < F.size → n.getD i false = (l.getD i false ^^ m.getD i false)) :
    F.decode n = F.decode l + F.decode m := by
  unfold decode; split
  next e =>
    subst e; rw [← GF.mk_xor]
    exact congrArg GF.mk (bv_ext fun i hi => by simp only [BitVec.getLsbD_xor, getLsbD_ofBits, h i hi, hi, decide_true, Bool.true_and])
  next =>
    rw [← total_add]
    exact total_congr fun i hi => by rw [h i (List.mem_range.1 hi)]; cases l.getD i false <;> cases m.getD i false <;> simp

theorem decode_append {l : Bits} (m : Bits) (h : F.size ≤ l.length) : F.decode (l ++ m) = F.decode l :=
  F.decode_congr fun i hi => by simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show i < l.length by omega)]
theorem decode_take (l : Bits) {n} (h : F.size ≤ n) : F.decode (l.take n) = F.decode l :=
  F.decode_congr fun i hi => by simp only [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (show i < n by omega)]

theorem getD_encode_add (x y : K) (i) : (F.encode (x + y)).getD i false = ((F.encode x).getD i false ^^ (F.encode y).getD i false) := by
  unfold encode; split
  · simp only [toBits_getD, GF.val_add, BitVec.getLsbD_xor]
  · by_cases h : i < F.size <;> simp [h, K.coord_add]

theorem encode_add (x y : K) : F.encode (x + y) = List.zipWith (· ^^ ·) (F.encode x) (F.encode y) :=
  List.ext_getElem (by simp) fun i h _ => by
    have h : i < F.size := by simpa using h
    simpa [h] using F.getD_encode_add x y i

theorem encode_decode {l : Bits} (h : l.length = F.size) : F.encode (F.decode l) = l :=
  match F, l, h with
  | F2, [a], _ => (by decide +kernel : ∀ a, F2.encode (F2.decode [a]) = [a]) a
  | F4, [a, b], _ => (by decide +kernel : ∀ a b, F4.encode (F4.decode [a, b]) = [a, b]) a b
  | F16, [a, b, c, d], _ => (by decide +kernel : ∀ a b c d, F16.encode (F16.decode [a, b, c, d]) = [a, b, c, d]) a b c d
  | big, _, h => by simp only [encode, decode, ite_true]; exact toBits_ofBits h

theorem decode_inj {l m : Bits} (hl : l.length = F.size) (hm : m.length = F.size) (h : F.decode l = F.decode m) : l = m := by
  rw [← F.encode_decode hl, h, F.encode_decode hm]

@[simp] theorem decode_encode (x : K) : F.decode (F.encode x) = F.proj x := rfl
@[simp] theorem encode_proj (x : K) : F.encode (F.proj x) = F.encode x := F.encode_decode (F.length_encode x)
@[simp] theorem proj_decode (l : Bits) : F.proj (F.decode l) = F.decode l := by
  rw [F.decode_congr (l := l) (m := (List.range F.size).map (l.getD · false)) fun i h => by simp [h], proj, encode_decode _ (by simp)]
@[simp] theorem proj_proj (x : K) : F.proj (F.proj x) = F.proj x := F.proj_decode _
theorem proj_add (x y : K) : F.proj (x + y) = F.proj x + F.proj y := F.decode_xor fun i _ => F.getD_encode_add x y i
@[simp] theorem proj_zero : F.proj 0 = 0 := by simpa using F.proj_add 0 0
@[simp] theorem proj_big (x : K) : big.proj x = x := by simp only [proj, encode, decode, ite_true, ofBits_toBits]
@[simp] theorem proj_one : F.proj 1 = 1 := by cases F <;> first | exact proj_big _ | decide +kernel
@[simp] theorem proj_ofBool (b : Bool) : F.proj (.ofBool b) = .ofBool b := by cases b <;> simp
theorem proj_total (l : List ι) (f : ι → K) : F.proj (total l f) = total l fun i => F.proj (f i) := map_total _ F.proj_add l f

theorem encode_F2 (x : K) : F2.encode x = [K.bit x] := rfl
theorem encode_F4 (x : K) : F4.encode x = [K.coord x 0, K.coord x 1] := by simp [encode, size, List.range_succ]
theorem encode_F16 (x : K) : F16.encode x = [K.coord x 0, K.coord x 1, K.coord x 2, K.coord x 3] := by
  simp [encode, size, List.range_succ]
theorem decode_F2 (l : Bits) : F2.decode l = .ofBool (l.getD 0 false) := by
  simp [decode, size, K.basis, GF.ofBool, List.range_succ]
theorem decode_F4 (l : Bits) : F4.decode l = .ofBool (l.getD 0 false) + .ofBool (l.getD 1 false) * K.g := by
  rw [GF.ofBool_mul]; simp [decode, size, K.basis, GF.ofBool, List.range_succ]
theorem decode_F16 (l : Bits) : F16.decode l = .ofBool (l.getD 0 false) + (.ofBool (l.getD 1 false) * K.g +
    (.ofBool (l.getD 2 false) * K.w + .ofBool (l.getD 3 false) * (K.g * K.w))) := by
  simp only [GF.ofBool_mul]; simp [decode, size, K.basis, GF.ofBool, List.range_succ]
theorem proj_F2 (x : K) : F2.proj x = .ofBool (K.bit x) := by
  rw [proj, decode_F2, encode_F2, List.getD_cons_zero]
theorem proj_F4 (x : K) : F4.proj x = .ofBool (K.coord x 0) + .ofBool (K.coord x 1) * K.g := by
  rw [proj, decode_F4, encode_F4]; simp only [List.getD_cons_zero, List.getD_cons_succ]
theorem proj_F16 (x : K) : F16.proj x = .ofBool (K.coord x 0) + (.ofBool (K.coord x 1) * K.g +
    (.ofBool (K.coord x 2) * K.w + .ofBool (K.coord x 3) * (K.g * K.w))) := by
  rw [proj, decode_F16, encode_F16]; simp only [List.getD_cons_zero, List.getD_cons_succ]

private theorem bool_sq (b : Bool) : (.ofBool b : K) * .ofBool b = .ofBool b := by cases b <;> simp

private theorem split2 {x : K} (h : x * x = x) : ∃ b, x = .ofBool b := GF.bit_of_mul (by grind)

private theorem split4 {x : K} (h : x ^ 4 = x) : ∃ a b, x = .ofBool a + .ofBool b * K.g := by
  have hg := K.g_sq
  generalize K.g = g at *
  obtain ⟨b, hb⟩ := split2 (x := x * x + x) (by grind)
  obtain ⟨a, ha⟩ := split2 (x := x + (x * x + x) * g) (by grind)
  exact ⟨a, b, by rw [← ha, ← hb]; grind⟩

theorem mem_F2 {x : K} : F2.proj x = x ↔ x * x = x :=
  ⟨fun h => by rw [← h, proj_F2, bool_sq], fun h => by obtain ⟨b, rfl⟩ := split2 h; simp⟩

theorem mem_F4 {x : K} : F4.proj x = x ↔ x ^ 4 = x := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← h, proj_F4]
    exact (by decide +kernel : ∀ a b, (.ofBool a + .ofBool b * K.g : K) ^ 4 = .ofBool a + .ofBool b * K.g) _ _
  · obtain ⟨a, b, rfl⟩ := split4 h
    have := F4.proj_decode [a, b]
    rwa [decode_F4] at this

theorem mem_F16 {x : K} : F16.proj x = x ↔ x ^ 16 = x := by
  have hg := K.g_sq
  have hw := K.w_sq
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← h, proj_F16]
    generalize K.coord x 0 = a, K.coord x 1 = b, K.coord x 2 = c, K.coord x 3 = d
    have g16 : K.g ^ 16 = K.g := by decide +kernel
    have w16 : K.w ^ 16 = K.w := by decide +kernel
    have b16 : ∀ b, (.ofBool b : K) ^ 16 = .ofBool b := by decide +kernel
    have add : ∀ a b : K, (a + b) ^ 16 = a ^ 16 + b ^ 16 := by clear hg hw h g16 w16 b16; grind
    simp only [add, Lean.Grind.CommSemiring.mul_pow, g16, w16, b16]
  · have w4 : K.w ^ 4 = K.w + 1 := by decide +kernel
    clear hg hw
    obtain ⟨c, d, hb⟩ := split4 (x := x ^ 4 + x) (by grind)
    obtain ⟨a, b, ha⟩ := split4 (x := x + (x ^ 4 + x) * K.w) (by clear hb; generalize K.w = w at *; grind)
    have : x = F16.decode [a, b, c, d] := by
      rw [decode_F16]; rw [hb] at ha; clear h hb w4
      show x = .ofBool a + (.ofBool b * K.g + (.ofBool c * K.w + .ofBool d * (K.g * K.w)))
      generalize K.w = w, K.g = g at *; grind
    rw [this, proj_decode]

variable {F} in
theorem mem_add {x y : K} (hx : F.proj x = x) (hy : F.proj y = y) : F.proj (x + y) = x + y := by rw [proj_add, hx, hy]

variable {F} in
theorem mem_mul {x y : K} (hx : F.proj x = x) (hy : F.proj y = y) : F.proj (x * y) = x * y := by
  cases F
  · rw [mem_F2] at *; grind
  · rw [mem_F4] at *; rw [Lean.Grind.CommSemiring.mul_pow, hx, hy]
  · rw [mem_F16] at *; rw [Lean.Grind.CommSemiring.mul_pow, hx, hy]
  · exact proj_big _

@[simp] theorem proj_mul (x y : K) : F.proj (F.proj x * F.proj y) = F.proj x * F.proj y := mem_mul (F.proj_proj x) (F.proj_proj y)

end Subfield
end Faest.Rep3
