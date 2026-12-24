import Proof.Twin.Sponge
import Forms.MlDsaMod
import Forms.MlDsaLoops
import Proof.Twin.Fips204

/-! The parts of ML-DSA on lists, against those of note 000014. They compute on integers, which `R.cast` reduces. -/
namespace Agree.MlDsa
open Standards Standards.Fips204
open PQ.Spec hiding Byte
open PQ.Twin (shake128Take_eq shake256Take_eq)
open MlKem (map_range_eq flatMap_eq bitsOfBytesLsb_inj)

abbrev params (P : ParameterSet) : Dsa.Params := ⟨P.τ, P.lam, P.γ₁, P.γ₂, P.k, P.ℓ, P.η, P.ω⟩

theorem params_eq : params ML_DSA_44 = Dsa.mldsa44 ∧ params ML_DSA_65 = Dsa.mldsa65 ∧ params ML_DSA_87 = Dsa.mldsa87 :=
  ⟨rfl, rfl, rfl⟩

theorem H_eq [PQ.Perm] (m : Bytes) (n : Nat) : Dsa.H m n = (H m n).toList := shake256Take_eq m n

theorem streamH_eq [PQ.Perm] (m : Bytes) : (Dsa.Xof.H m).byte = stream H m := by
  funext i
  simpa [Dsa.H, Dsa.Xof.H, shake256Take, take, stream] using
    List.getElem_of_eq (H_eq m (i + 1)) (i := i) (by simp [Dsa.H, shake256Take, take])

theorem streamG_eq [PQ.Perm] (m : Bytes) : (Dsa.Xof.G m).byte = stream G m := by
  funext i
  simpa [Dsa.Xof.G, shake128Take, take, stream, G, SHAKE128] using
    List.getElem_of_eq (shake128Take_eq m (i + 1)) (i := i) (by simp [shake128Take, take])

/-! ## 7.1 -/

theorem at_eq (w : R) {j : Nat} (h : j < 256) : Dsa.Poly.at w j = w[j] := by simp [Dsa.Poly.at, h]
theorem put_eq (w : R) {j : Nat} (h : j < 256) (v) : Dsa.Poly.put w j v = w.set j v := by
  ext1; simp [Dsa.Poly.put, Vector.getElem_setIfInBounds, Vector.getElem_set]

theorem integerToBits_eq (x α : Nat) : Dsa.integerToBits x α = ((List.range α).map x.testBit).map Bool.toNat := by
  induction α generalizing x with
  | zero => rfl
  | succ α ih => simp [Dsa.integerToBits, ih, List.range_succ_eq_map, Nat.testBit_succ, Nat.toNat_testBit, -Nat.testBit_zero]

theorem bitsToInteger_eq (X : Bits) : Dsa.bitsToInteger (X.map Bool.toNat) = natOfBitsLsb X := by
  induction X <;> simp_all [Dsa.bitsToInteger, natOfBitsLsb, Nat.add_comm]

theorem integerToBytes_eq (x α : Nat) : Dsa.integerToBytes x α = (IntegerToBytes x α).toList := by
  rw [toList_IntegerToBytes]
  induction α generalizing x with
  | zero => rfl
  | succ α ih =>
    have : BitVec.ofNat 8 (x % 256) = BitVec.ofNat 8 x := BitVec.eq_of_toNat_eq (by simp)
    simp [Dsa.integerToBytes, ih, List.range_succ_eq_map, this, Nat.div_div_eq_div_mul, Nat.pow_succ']

theorem bytesToBits_eq (X : Bytes) : Dsa.bytesToBits X = (bitsOfBytesLsb X).map Bool.toNat := by
  have : ∀ c : BitVec 8, Dsa.integerToBits c.toNat 8 = (bitsLsb c).toList.map Bool.toNat := by decide +kernel
  simp [Dsa.bytesToBits, bitsOfBytesLsb, this, List.map_flatMap]

theorem pieces_eq {α} (n k : Nat) (l : List α) : Dsa.pieces n k l = (List.range k).map fun i => part l (n * i) n := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih => simp [Dsa.pieces, ih, List.range_succ_eq_map, part, Nat.mul_succ, Nat.add_comm]

theorem bitsToBytes_eq (X : Bytes) : Dsa.bitsToBytes ((bitsOfBytesLsb X).map Bool.toNat) = X := by
  rw [Dsa.bitsToBytes, show (List.length _ + 7) / 8 = X.length by simp; omega]
  induction X with
  | nil => rfl
  | cons b X ih =>
    have e : bitsOfBytesLsb (b :: X) = (bitsLsb b).toList ++ bitsOfBytesLsb X := rfl
    rw [e, List.map_append, List.length_cons, Dsa.pieces, List.take_left' (by simp), List.drop_left' (by simp),
      List.map_cons, ih, bitsToInteger_eq, natOfBitsLsb_bitsLsb, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem simpleBitPack_eq (w : R) (b h) : Dsa.simpleBitPack w b = (SimpleBitPack w b h).toList := by
  rw [← bitsToBytes_eq (SimpleBitPack w b h).toList, bits_SimpleBitPack, List.map_flatMap]
  simp only [Dsa.simpleBitPack, integerToBits_eq]; rfl

theorem bitPack_eq (w : R) (a b h) : Dsa.bitPack w a b = (BitPack w a b h).toList := by
  rw [← bitsToBytes_eq (BitPack w a b h).toList, bits_BitPack, List.map_flatMap]
  simp only [Dsa.bitPack, integerToBits_eq]; rfl

theorem field_eq' (c : Nat) (v : Bytes) (i : Fin 256) :
    Dsa.bitsToInteger ((Dsa.pieces c 256 (Dsa.bytesToBits v)).toArray.getD i []) = field c v i := by
  rw [pieces_eq, Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_map, List.getElem?_range i.isLt,
    bytesToBits_eq, field, ← bitsToInteger_eq, List.map_take, List.map_drop, Nat.mul_comm]
  rfl

theorem simpleBitUnpack_eq (v : Bytes) (b) : Dsa.simpleBitUnpack v b = .ofFn fun i => (field (bitlen b) v i : Int) := by
  simp only [Dsa.simpleBitUnpack, Dsa.poly, field_eq']; rfl

theorem bitUnpack_eq (v : Bytes) (a b) :
    Dsa.bitUnpack v a b = .ofFn fun i => (b : Int) - field (bitlen (a + b)) v i := by
  simp only [Dsa.bitUnpack, Dsa.poly, field_eq']; rfl

/-- A hint as a polynomial with coefficients 0 and 1. -/
def hint (h : R₂) : R := h.map fun b => if b then 1 else 0

/-! ## 7.5, 7.6 -/

theorem mod_emod (x : Int) : (x % Dsa.q) mod q = x mod q := Fin.ext (by simp [Dsa.q])
theorem zetas_eq (m : Nat) (h : m < 256) : Dsa.zetas.getD m 0 mod q = zetas[Fin.ofNat 256 m] := by
  have : ∀ m : Fin 256, Dsa.bitRev8 m = BitRev8 m := by decide +kernel
  simp only [Dsa.zetas, zetas, Array.getD, Array.size_ofFn, h, dite_true, Array.getInternal_eq_getElem, Array.getElem_ofFn,
    Fin.getElem_fin, Vector.getElem_ofFn, Fin.ofNat, Nat.mod_eq_of_lt h, ← this ⟨m, h⟩, Int.natCast_emod, mod_emod]
  rfl

set_option maxRecDepth 4000 in
theorem starts_eq (len) (h : len ∈ [1, 2, 4, 8, 16, 32, 64, 128]) :
    loop 0 (· < 256) (· + 2 * len) (256 - ·) (2 * len ∣ ·) (starts_end h) = Dsa.starts len ∧
      (Dsa.starts len).length = 128 / len := by
  have := h; simp at this
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide +kernel +revert, by decide⟩

theorem between_eq (a n : Nat) (h : 0 < n) : (between a (a + n - 1)).map (·.val) = List.range' a n :=
  List.ext_getElem (by simp [between]; omega) (by simp [between])

theorem fst_eq {s : Rq × Fin 256} {t : R × Nat} {p : Prop} (h : s = (t.1.cast, .ofNat 256 t.2) ∧ p) :
    t.1.cast = s.1 := h.1 ▸ rfl

theorem ntt_eq (w : R) : R.cast (Dsa.ntt w) = NTT w.cast := by
  simp only [NTT, List.forIn'_pure_yield_eq_foldl, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure, Id.run_pure,
    Dsa.ntt]
  refine fst_eq (foldl_rel (fun n (s : Rq × Fin 256) (t : R × Nat) => s = (t.1.cast, .ofNat 256 t.2) ∧ t.2 + 1 = 2 ^ n)
    ((List.attach_map_subtype_val _).trans ?_) ⟨rfl, rfl⟩ ?_)
  · decide +kernel
  rintro n ⟨len, hl⟩ _ ⟨w, m⟩ hn ⟨rfl, hm⟩
  have hl : len ∈ [1, 2, 4, 8, 16, 32, 64, 128] := by have := loop_cond hl; simp at *; omega
  have ⟨pos, lt, full⟩ := (by decide : ∀ n < 8, ∀ len ∈ [128, 64, 32, 16, 8, 4, 2, 1][n]?,
    0 < len ∧ 2 ^ n ≤ 128 ∧ 128 / len = 2 ^ n) n (List.getElem?_eq_some_iff.1 hn).1 len hn
  refine And.imp_right (fun h => ?_) (foldl_rel (fun b (s : Rq × Fin 256) (t : R × Nat) => s = (t.1.cast, .ofNat 256 t.2) ∧ t.2 = m + b)
    ((List.attach_map_subtype_val _).trans (starts_eq len hl).1) ⟨rfl, rfl⟩ ?_)
  · rw [h, (starts_eq len hl).2]; omega
  rintro b ⟨start, hs⟩ _ ⟨w, _⟩ hb ⟨rfl, rfl⟩
  have hb := (starts_eq len hl).2 ▸ (List.getElem?_eq_some_iff.1 hb).1
  have e : Fin.ofNat 256 (m + b) + 1 = .ofNat 256 (m + b + 1) := by ext; simp [Fin.val_add]
  refine ⟨Prod.ext (foldl_rel (fun _ (s : Rq) (t : R) => s = t.cast) (between_eq _ _ pos) rfl ?_) e, rfl⟩
  rintro - ⟨j, hj⟩ _ w - rfl
  have : j + len < 256 := butterfly_lt hl (loop_cond hs :) hj.2
  simp only [put_eq _ this, put_eq _ (show j < 256 by omega), at_eq _ this, at_eq _ (show j < 256 by omega), cast_set,
    mod_emod, mod_add, mod_sub, mod_mul, zetas_eq _ (show m + b + 1 < 256 by omega), e, ← getElem_cast]

theorem nttInv_eq (w : R) : R.cast (Dsa.nttInv w) = NTTinv w.cast := by
  simp only [NTTinv, List.forIn'_pure_yield_eq_foldl, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure,
    Id.run_pure, Dsa.nttInv]
  have scale (w : R) : R.cast (w.map fun x => 8347681 * x % Dsa.q) = w.cast.map (8347681 * ·) := by
    simp only [R.cast, Vector.map_map, Function.comp_def, mod_emod, mod_mul]; rfl
  refine (scale _).trans (congrArg _ (fst_eq (foldl_rel (fun n (s : Rq × Fin 256) (t : R × Nat) => s = (t.1.cast, .ofNat 256 t.2) ∧ t.2 = 256 / 2 ^ n)
    ((List.attach_map_subtype_val _).trans ?_) ⟨rfl, rfl⟩ ?_)))
  · decide +kernel
  rintro n ⟨len, hl⟩ _ ⟨w, m⟩ hn ⟨rfl, hm⟩
  have hl : len ∈ [1, 2, 4, 8, 16, 32, 64, 128] := by have := loop_cond hl; simp at *; omega
  have ⟨pos, lt, full, next⟩ := (by decide : ∀ n < 8, ∀ len ∈ [1, 2, 4, 8, 16, 32, 64, 128][n]?,
    0 < len ∧ 256 / 2 ^ n ≤ 256 ∧ 256 / 2 ^ n = 2 * (128 / len) ∧ 256 / 2 ^ (n + 1) = 128 / len) n
    (List.getElem?_eq_some_iff.1 hn).1 len hn
  refine And.imp_right (fun h => ?_) (foldl_rel (fun b (s : Rq × Fin 256) (t : R × Nat) => s = (t.1.cast, .ofNat 256 t.2) ∧ t.2 = m - b)
    ((List.attach_map_subtype_val _).trans (starts_eq len hl).1) ⟨rfl, rfl⟩ ?_)
  · rw [h, (starts_eq len hl).2]; dsimp only at hm; omega
  rintro b ⟨start, hs⟩ _ ⟨w, _⟩ hb ⟨rfl, rfl⟩
  have hb := (starts_eq len hl).2 ▸ (List.getElem?_eq_some_iff.1 hb).1
  dsimp only at hm
  have e : Fin.ofNat 256 (m - b) - 1 = .ofNat 256 (m - b - 1) := by ext; simp [Fin.val_sub]; omega
  refine ⟨Prod.ext (foldl_rel (fun _ (s : Rq) (t : R) => s = t.cast) (between_eq _ _ pos) rfl ?_) e, rfl⟩
  rintro - ⟨j, hj⟩ _ w - rfl
  have : j + len < 256 := butterfly_lt hl (loop_cond hs :) hj.2
  simp only [put_eq _ this, put_eq _ (show j < 256 by omega), at_eq _ this, at_eq _ (show j < 256 by omega), cast_set,
    mod_emod, mod_add, mod_sub, mod_mul, mod_neg, zetas_eq _ (show m - b - 1 < 256 by omega), e, ← getElem_cast]

/-! ## Vectors -/

/-- The coefficients of `V` are those of `u` under `a`. -/
def Under {α k} (a : Int → α) (u : List R) (V : Vector (Vector α 256) k) : Prop := u.map (·.map a) = V.toList

abbrev Reduces {k} (u : List R) (V : Vector Rq k) : Prop := Under (· mod q) u V

section
variable {α β γ : Type} {k : Nat}

theorem reduces (v : Vector R k) : Reduces v.toList (cast v) := Vector.toList_map.symm
theorem Under.eq {u} {V : Vector R k} (h : Under id u V) : u = V.toList := by simpa [Under] using h
theorem under_id (V : Vector R k) : Under id V.toList V := by simp [Under]

theorem Under.length {a : Int → α} {u} {U : Vector (Vector α 256) k} (h : Under a u U) : u.length = k := by
  simpa using congrArg List.length h

theorem Under.get {a : Int → α} {u} {U : Vector (Vector α 256) k} (h : Under a u U) (i) (hi : i < k) :
    U[i] = (u[i]'(h.length ▸ hi)).map a := by
  rw [← Vector.getElem_toList (by simpa using hi), ← List.getElem_of_eq h (by simpa using h.length ▸ hi), List.getElem_map]

theorem Reduces.map {u} {V : Vector Rq k} (h : Reduces u V) {f : R → R} {g : Rq → Rq} (e : ∀ w, (f w).cast = g w.cast) :
    Reduces (u.map f) (V.map g) := by
  rw [Reduces, Under, Vector.toList_map, ← h, List.map_map, List.map_map]; exact List.map_congr_left fun w _ => e w

theorem Under.each {a : Int → α} {c : Int → γ} {u} {U : Vector (Vector α 256) k} (h : Under a u U) {f} {g : α → γ}
    (e : ∀ x, c (f x) = g (a x)) : Under c (Dsa.each f u) (.ofFn fun i : Fin k => .ofFn fun j : Fin 256 => g U[i][j]) := by
  rw [show (Vector.ofFn fun i : Fin k => Vector.ofFn fun j : Fin 256 => g U[i][j]) = U.map (·.map g) by ext; simp,
    Under, Vector.toList_map, ← h]
  simp [Dsa.each, Function.comp_def, e]

theorem Under.each2 {a : Int → α} {b : Int → β} {c : Int → γ} {u v} {U : Vector (Vector α 256) k}
    {V : Vector (Vector β 256) k} (hu : Under a u U) (hv : Under b v V) {f} {g : α → β → γ}
    (e : ∀ x y, c (f x y) = g (a x) (b y)) :
    Under c (Dsa.each2 f u v) (.ofFn fun i : Fin k => .ofFn fun j : Fin 256 => g U[i][j] V[i][j]) := by
  refine List.ext_getElem (by simp [Dsa.each2, hu.length, hv.length]) fun i _ hi => Vector.ext fun j hj => ?_
  have hi : i < k := by simpa using hi
  simp [Dsa.each2, Dsa.Poly.map2, Dsa.poly, at_eq, hu.get i hi, hv.get i hi, e]

variable {u v : List R} {U V : Vector Rq k}

theorem Reduces.add (hu : Reduces u U) (hv : Reduces v V) : Reduces (Dsa.each2 (· + ·) u v) (U + V) := by
  rw [show U + V = .ofFn fun i : Fin k => .ofFn fun j : Fin 256 => U[i][j] + V[i][j] by ext; simp]
  exact Under.each2 hu hv mod_add

theorem Reduces.sub (hu : Reduces u U) (hv : Reduces v V) : Reduces (Dsa.each2 (· - ·) u v) (U - V) := by
  rw [show U - V = .ofFn fun i : Fin k => .ofFn fun j : Fin 256 => U[i][j] - V[i][j] by ext; simp]
  exact Under.each2 hu hv mod_sub

theorem Reduces.neg (hu : Reduces u U) : Reduces (Dsa.each (- ·) u) (-U) := by
  rw [show -U = .ofFn fun i : Fin k => .ofFn fun j : Fin 256 => -U[i][j] by ext; simp]
  exact Under.each hu mod_neg

theorem multiplyNTT_eq (a b : R) : R.cast (Dsa.multiplyNTT a b) = MultiplyNTT a.cast b.cast := by
  ext1; simp [Dsa.multiplyNTT, MultiplyNTT, Dsa.Poly.map2, Dsa.poly, getElem_cast, at_eq, mod_emod, mod_mul, *]

theorem addNTT_eq (a b : R) : R.cast (Dsa.addNTT a b) = AddNTT a.cast b.cast := by
  ext1; simp [Dsa.addNTT, AddNTT, Dsa.Poly.map2, Dsa.poly, getElem_cast, at_eq, mod_emod, mod_add, *]

theorem Reduces.ntt (h : Reduces u U) : Reduces (u.map Dsa.ntt) (U.map NTT) := h.map ntt_eq
theorem Reduces.nttInv (h : Reduces u U) : Reduces (u.map Dsa.nttInv) (U.map NTTinv) := h.map nttInv_eq

theorem Reduces.scalar (h : Reduces u U) (c : R) :
    Reduces (Dsa.scalarVectorNTT (Dsa.ntt c) u) (ScalarVectorNTT (NTT c.cast) U) := by
  rw [show ScalarVectorNTT (NTT c.cast) U = U.map (MultiplyNTT (NTT c.cast)) by ext1; simp [ScalarVectorNTT]]
  exact h.map fun w => by rw [multiplyNTT_eq, ntt_eq]

/-- Residues as integers. -/
def up (a : Tq) : R := a.map (·.val)
def matrix {ℓ} (A : Vector (Vector Tq ℓ) k) : List (List R) := A.toList.map (·.toList.map up)

theorem cast_up (a : Tq) : (up a).cast = a := by ext1; simp [up, R.cast, mod_val]

theorem Reduces.matrix {m} (h : Reduces u U) (A : Vector (Vector Tq k) m) :
    Reduces (Dsa.matrixVectorNTT (matrix A) u) (MatrixVectorNTT A U) := by
  have lu := Under.length h
  have e (j : Fin k) : U[j] = R.cast u[j] := Under.get h j j.isLt
  rw [MatrixVectorNTT_eq, Reduces, Under, Dsa.matrixVectorNTT, MlDsa.matrix, List.map_map, List.map_map]
  refine List.ext_getElem (by simp) fun i _ hi => ?_
  have hi : i < m := by simpa using hi
  simp only [List.getElem_map, Function.comp, Vector.getElem_toList, Vector.getElem_ofFn, e]
  rw [show List.zip _ u = (List.finRange k).map fun j => (up A[i][j], u[j]) from
    List.ext_getElem (by simp [lu]) (by simp), List.foldl_map]
  refine (List.foldl_hom R.cast (g₂ := fun w j => AddNTT w (MultiplyNTT A[i][j] (R.cast u[j]))) fun w j => by
    rw [addNTT_eq, multiplyNTT_eq, cast_up]).symm.trans ?_
  rw [show R.cast 0 = 0 by ext1; simp [R.cast]; rfl]; rfl

theorem modPM_eq (m : Int) (n : Nat) [NeZero n] : Dsa.modPM m n = m mod± n := by
  have := Int.emod_nonneg m (b := n) (by simpa using NeZero.ne n)
  simp only [Dsa.modPM, modPM, val_mod, Int.toNat_of_nonneg this]
  split <;> split <;> omega

theorem modPM_cast (x : Int) : Dsa.modPM x Dsa.q = (x mod q).val mod± q := by
  rw [← modPM_eq, val_cast]; rw [Dsa.modPM, Dsa.modPM, show x % 8380417 % q = x % Dsa.q from Int.emod_emod ..]; rfl

theorem Under.normGe {S} [InfinityNorm S] {a : Int → S} {W : Vector (Vector S 256) k} (h : Under a u W)
    (e : ∀ w ∈ u, ∀ x ∈ w.toList, (Dsa.modPM x Dsa.q).natAbs = ‖a x‖∞) {b} (hb : 0 < b) :
    Dsa.normGe u b = decide (‖W‖∞ ≥ b) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ge_iff_le, le_norm_iff _ hb, ← h]
  simp only [Dsa.normGe, List.any_eq_true, decide_eq_true_eq, List.mem_map, le_norm_iff _ hb]
  constructor
  · rintro ⟨w, hw, x, hx, l⟩
    exact ⟨_, ⟨w, hw, rfl⟩, a x, by rw [Vector.toList_map]; exact List.mem_map_of_mem hx, e w hw x hx ▸ l⟩
  · rintro ⟨_, ⟨w, hw, rfl⟩, y, hy, l⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (Vector.toList_map ▸ hy)
    exact ⟨w, hw, x, hx, e w hw x hx ▸ l⟩

theorem Reduces.normGe (h : Reduces u U) {b} (hb : 0 < b) : Dsa.normGe u b = decide (‖U‖∞ ≥ b) :=
  Under.normGe h (fun _ _ x _ => congrArg _ (modPM_cast x)) hb

theorem normGe_small (W : Vector R k) (h : ∀ (i : Fin k) (j : Fin 256), W[i][j].natAbs ≤ 4190208) {b} (hb : 0 < b) :
    Dsa.normGe W.toList b = decide (‖W‖∞ ≥ b) :=
  (under_id W).normGe (fun w hw x hx => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have := h ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩
    simp only [Fin.getElem_fin, Vector.getElem_toList, Dsa.modPM, Dsa.q, InfinityNorm.norm, id] at *
    omega) hb

theorem ones_eq (h : Vector R₂ k) : Dsa.ones (h.toList.map hint) = ones h := by
  have (l : List Bool) : (l.map fun b => if b then (1 : Int) else 0).count 1 = l.count true := by
    induction l with
    | nil => rfl
    | cons b l ih => cases b <;> simp [ih]
  rw [ones, ← Vector.sum_toList, Vector.toList_map, Dsa.ones, List.map_map]
  refine congrArg _ (List.map_congr_left fun w _ => ?_)
  rw [Function.comp, hint, Vector.toList_map, this]; cases w; simp

theorem power2Round_eq (x : Int) : Dsa.power2Round x = Power2Round (x mod q) := by
  simp only [Dsa.power2Round, Power2Round, val_cast, Int.emod_emod, ← modPM_eq]; rfl
end

variable [P : ParameterSet]

/-! ## 7.4 -/

theorem decompose_eq (x : Int) : Dsa.decompose γ₂ x = Decompose (x mod q) := by
  simp only [Dsa.decompose, Decompose, val_cast, Int.emod_emod, ← modPM_eq, Int.natCast_mul]; rfl

theorem highBits_eq (x : Int) : Dsa.highBits γ₂ x = HighBits (x mod q) := congrArg Prod.fst (decompose_eq x)
theorem lowBits_eq (x : Int) : Dsa.lowBits γ₂ x = LowBits (x mod q) := congrArg Prod.snd (decompose_eq x)

theorem makeHint_eq (z r : Int) : Dsa.makeHint γ₂ z r = if MakeHint (z mod q) (r mod q) then 1 else 0 := by
  simp [Dsa.makeHint, MakeHint, highBits_eq, mod_add]

theorem useHint_eq (h r : Int) : Dsa.useHint γ₂ h r = UseHint (h = 1) (r mod q) := by
  have e (x : Int) := Int.toNat_of_nonneg (Int.emod_nonneg x (b := ((q - 1) / (2 * γ₂) : Nat))
    (Int.natCast_ne_zero.2 (NeZero.ne _)))
  simp only [Dsa.useHint, UseHint, decompose_eq, val_mod, e, bit_one, decide_eq_true_eq]; rfl

theorem LowBits_small (r : Z q) : (LowBits r).natAbs ≤ 4190208 := by
  have := modPM_spec (r.val mod q).val (2 * γ₂)
  have := P.range
  simp only [LowBits, Decompose, q] at *
  split <;> omega

/-! ## 7.2 -/

theorem flatMap_ofFn {α β k m} {v : Vector α k} (f : α → List β) {g : Fin k → Vector β m}
    (h : ∀ i : Fin k, f v[i] = (g i).toList) : v.toList.flatMap f = (Vector.ofFn g).flatten.toList := by
  rw [toList_flatten, toList_eq, List.flatMap_map, funext h]

theorem hintBitPack_eq (h : Vector R₂ k) (w) : Dsa.hintBitPack (params P) (h.toList.map hint) = (HintBitPack h w).toList := by
  have e (i : Fin k) (j : Fin 256) : (Dsa.Poly.at ((h.toList.map hint).getD i 0) j ≠ 0) = (h[i][j] = true) := by
    simp [at_eq, hint]
  simp only [toList_HintBitPack, Dsa.hintBitPack, range_eq, List.foldl_map, e]

theorem hintBitUnpack_eq (y : 𝔹 (ω + k)) :
    Dsa.hintBitUnpack (params P) y.toList = (HintBitUnpack y).map (·.toList.map hint) := by
  have fold {σ τ : Type} (φ : σ → τ) {f : σ → Nat → Option σ} {g} (h : ∀ s x, g (φ s) x = (f s x).map φ) (l : List Nat) (s) :
      l.foldlM g (φ s) = (l.foldlM f s).map φ := by
    induction l generalizing s with
    | nil => rfl
    | cons x l ih => rw [List.foldlM_cons, List.foldlM_cons, h]; cases f s x <;> simp [ih]
  have zero : (0 : R) = hint 0 := by ext1; simp [hint]
  rw [← Function.comp_def (List.map hint), ← Option.map_map, HintBitUnpack_eq, Dsa.hintBitUnpack, hintRows]
  dsimp only
  refine (?_ : ∀ x x', x = Option.map (fun s : List R₂ × Nat => (s.1.map hint, s.2)) x' →
    x >>= _ = Option.map _ (x' >>= _)) _ _ (fold (fun s : List R₂ × Nat => (s.1.map hint, s.2)) (fun s i => ?_) _ ([], 0))
  · rintro _ (_ | s) rfl
    · rfl
    · simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]; split <;> rfl
  · split
    · rfl
    · refine (?_ : ∀ x x', x = Option.map hint x' → x >>= _ = Option.map _ (x' >>= _)) _ _
        (zero ▸ fold hint (fun r x => ?_) _ 0)
      · rintro _ (_ | _) rfl <;> simp
      · split
        · rfl
        · simp only [Option.map_some, hint, Dsa.Poly.put, Vector.map_setIfInBounds]; rfl

theorem pkEncode_eq (ρ : 𝔹 32) (t : Vector R k) (h) : Dsa.pkEncode ρ.toList t.toList = (pkEncode ρ t h).toList := by
  rw [pkEncode, Vector.toList_cast, Vector.toList_append, 
    ← flatMap_ofFn (Dsa.simpleBitPack · _) fun i => simpleBitPack_eq _ _ (h i)]
  rfl

theorem pkDecode_eq' (pk : PublicKey) :
    Dsa.pkDecode (params P) pk.toList = ((pkDecode pk).1.toList, (pkDecode pk).2.toList) := by
  rw [(pkDecode_eq pk).1, (pkDecode_eq pk).2, Dsa.pkDecode, pieces_eq, List.map_map]
  exact congrArg _ (map_eq fun i => by rw [Function.comp, simpleBitUnpack_eq, part, List.drop_drop]; rfl)

theorem skEncode_eq (ρ K : 𝔹 32) (tr : 𝔹 64) (s₁ : Vector R ℓ) (s₂ t₀ : Vector R k) (h) :
    Dsa.skEncode (params P) ⟨ρ.toList, K.toList, tr.toList, s₁.toList, s₂.toList, t₀.toList⟩ =
      (skEncode ρ K tr s₁ s₂ t₀ h).toList := by
  refine Eq.trans ?_ ((Vector.toList_cast sk_length.symm).trans Vector.toList_append).symm
  rw [Vector.toList_append, Vector.toList_append, Vector.toList_append, Vector.toList_append,
    ← flatMap_ofFn (Dsa.bitPack · _ _) fun i => bitPack_eq _ _ _ (h.1 i),
    ← flatMap_ofFn (Dsa.bitPack · _ _) fun i => bitPack_eq _ _ _ (h.2.1 i)]
  exact congrArg _ (flatMap_ofFn (Dsa.bitPack · _ _) fun i => bitPack_eq _ _ _ (h.2.2 i))

theorem skDecode_eq' (sk : PrivateKey) : let s := skDecode sk
    Dsa.skDecode (params P) sk.toList = ⟨s.1.toList, s.2.1.toList, s.2.2.1.toList, s.2.2.2.1.toList,
      s.2.2.2.2.1.toList, s.2.2.2.2.2.toList⟩ := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := skDecode_eq sk
  simp only [h₁, h₂, h₃, h₄, h₅, h₆, Dsa.skDecode, pieces_eq, List.map_map, Nat.two_mul, Nat.add_mul, ← Nat.add_assoc]
  rw [Dsa.SecretKey.mk.injEq]
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_⟩ <;>
    exact map_eq fun i => by rw [Function.comp, bitUnpack_eq, part, List.drop_drop]; rfl

theorem sigEncode_eq (c : 𝔹 (lam / 4)) (z : Vector R ℓ) (h : Vector R₂ k) (w) :
    Dsa.sigEncode (params P) c.toList z.toList (h.toList.map hint) = (sigEncode c z h w).toList := by
  simp only [sigEncode, Vector.toList_cast, Vector.toList_append]
  rw [← flatMap_ofFn (Dsa.bitPack · _ _) fun i => bitPack_eq _ _ _ (w.1 i), ← hintBitPack_eq]; rfl

theorem sigDecode_eq' (σ : Signature) : Dsa.sigDecode (params P) σ.toList =
    ((sigDecode σ).1.toList, (sigDecode σ).2.1.toList, (sigDecode σ).2.2.map (·.toList.map hint)) := by
  obtain ⟨h₁, h₂, y, h₃, h₄⟩ := sigDecode_eq σ
  simp only [h₁, h₂, h₄, ← hintBitUnpack_eq, h₃, Dsa.sigDecode, pieces_eq, List.map_map,
    show Dsa.bitlen = bitlen from rfl, ← bitlen_γ₁]
  congr 2; exact map_eq fun i => by rw [Function.comp, bitUnpack_eq, part, List.drop_drop]; rfl

theorem w1Encode_eq (w : Vector R k) (h) : Dsa.w1Encode (params P) w.toList = (w1Encode w h).toList := by
  rw [w1Encode, Vector.toList_cast, ← flatMap_ofFn (Dsa.simpleBitPack · _) fun i => simpleBitPack_eq _ _ (h i)]; rfl

theorem expandMask_eq [PQ.Perm] (ρ : 𝔹 64) (μ : Nat) : Dsa.expandMask (params P) ρ.toList μ = (ExpandMask ρ μ).toList := by
  rw [ExpandMask_eq]
  exact map_eq fun i => by rw [bitUnpack_eq, H_eq, integerToBytes_eq, bitlen_γ₁]; rfl

end Agree.MlDsa
