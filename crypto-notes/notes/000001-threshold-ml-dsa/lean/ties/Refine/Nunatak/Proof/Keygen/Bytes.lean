import Refine.Nunatak.Proof.Keygen.Run
import Refine.Nunatak.Proof.Bits
/-! # The bytes of key generation's values: lengths and round trips -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open _root_.Nunatak.Engine.Check (least before width count)

/-! ## Numbers in bytes -/

theorem le_mod (m k : ℕ) : le m (k % 256 ^ m) = le m k := by
  refine List.ext_getElem (by simp) fun i a b => Fin.ext ?_
  have h : i < m := by simpa using a
  simp only [le, List.getElem_map, List.getElem_range, Fin.val_ofNat]
  have := window_mod k (8 * m) (8 * i) 8 (by omega)
  simpa only [pow_mul, show (2 : ℕ) ^ 8 = 256 from rfl] using this
theorem le_number (m : ℕ) (y : Bytes) (h : m ≤ y.length) : le m (number y) = y.take m := by
  refine List.ext_getElem (by simp [h]) fun i a b => Fin.ext ?_
  have h' : i < m := by simpa using a
  simp only [le, List.getElem_map, List.getElem_range, Fin.val_ofNat, List.getElem_take]
  exact number_digit y i (by omega)
theorem ofDigits_windows (b n N : ℕ) :
    Nat.ofDigits (2 ^ b) (List.ofFn fun i : Fin n => N / 2 ^ (b * i.val) % 2 ^ b) = N % 2 ^ (b * n) := by
  rw [← sum_digits]
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih => rw [Fin.sum_univ_castSucc, Nat.mul_succ, pow_add, Nat.mod_mul, ← ih]; simp [Nat.mul_comm]
theorem flatMap_length {α : Type} (l : List α) (f : α → Bytes) (n : ℕ) (h : ∀ a, (f a).length = n) :
    (l.flatMap f).length = n * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, h, List.length_cons]; ring
/-- Block i of blocks of one length. -/
theorem flatMap_drop {α : Type} (l : List α) (f : α → Bytes) (n : ℕ) (h : ∀ a, (f a).length = n) (t : Bytes) (i : ℕ) :
    i ≤ l.length → (l.flatMap f ++ t).drop (n * i) = (l.drop i).flatMap f ++ t := by
  induction l generalizing i with
  | nil => intro e; obtain rfl : i = 0 := by simpa using e
           simp
  | cons a l ih =>
    intro e
    cases i with
    | zero => simp
    | succ i =>
      rw [List.flatMap_cons, List.append_assoc, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (h a),
        ih i (by simpa using e), List.drop_succ_cons]
theorem flatMap_block {α : Type} (l : List α) (f : α → Bytes) (n : ℕ) (h : ∀ a, (f a).length = n) (t : Bytes) (i : ℕ)
    (hi : i < l.length) : (l.flatMap f ++ t).drop (n * i) = f l[i] ++ ((l.drop (i + 1)).flatMap f ++ t) := by
  rw [flatMap_drop l f n h t i hi.le, List.drop_eq_getElem_cons hi, List.flatMap_cons, List.append_assoc]
/-- Bytes cut into blocks. -/
theorem blocks_flatMap (n m : ℕ) (x : Bytes) : (List.range m).flatMap (fun i => (x.drop (n * i)).take n) = x.take (n * m) := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.take_add]; simp
theorem finRange_flatMap (m : ℕ) (f : ℕ → Bytes) : (List.finRange m).flatMap (fun i => f i.val) = (List.range m).flatMap f := by
  rw [← List.map_coe_finRange_eq_range, List.flatMap_map]
theorem take_take_self (x : Bytes) (n : ℕ) : (x.take n).take n = x.take n := by simp [List.take_take]

/-! ## Strings of bits -/

@[simp] theorem bitBytes_length {n : ℕ} (x : Fin (8 * n) → ZMod 2) : (bitBytes x).length = n := by simp [bitBytes]
@[simp] theorem str32_length (x : Str32) : (str32 x).length = 32 := bitBytes_length (n := 32) x
@[simp] theorem str64_length (x : Str64) : (str64 x).length = 64 := bitBytes_length (n := 64) x
theorem bitsOf_bitBytes {n : ℕ} (x : Fin (8 * n) → ZMod 2) (t : Bytes) : bitsOf (8 * n) (bitBytes x ++ t) = x := by
  funext i
  have hi : i.val / 8 < n := by have := i.2; omega
  have lt (j : Fin (8 * n)) : (x j).val < 2 ^ 1 := ZMod.val_lt _
  let v : Fin 8 → ℕ := fun b => (x ⟨8 * (i.val / 8) + b.val, by omega⟩).val
  have s : ∑ b : Fin 8, v b * 2 ^ b.val = Nat.ofDigits (2 ^ 1) (List.ofFn v) := by
    rw [← sum_digits]; simp
  have hv : ∀ y ∈ List.ofFn v, y < 2 ^ 1 := by
    intro y hy; obtain ⟨b, rfl⟩ := List.mem_ofFn.1 hy; exact lt _
  have top := ofDigits_lt 1 _ hv
  have dig := ofDigits_digit 1 _ hv (i.val % 8) (by simp; omega)
  have e : ((bitBytes x ++ t).getD (i.val / 8) 0).val = Nat.ofDigits (2 ^ 1) (List.ofFn v) := by
    rw [List.getD_append _ _ _ _ (by simpa using hi), List.getD_eq_getElem _ _ (by simpa using hi)]
    simp only [bitBytes, List.getElem_ofFn, Fin.val_ofNat]
    rw [← s, Nat.mod_eq_of_lt]
    rw [s]; simpa using top
  unfold bitsOf
  rw [e, ← ZMod.natCast_mod _ 2]
  simp only [one_mul, pow_one, List.getElem_ofFn] at dig ⊢
  rw [dig, ZMod.natCast_zmod_val]
  congr 2
  exact Nat.div_add_mod _ _
theorem byte_bits : ∀ y : Fin 256, Fin.ofNat 256 (∑ b : Fin 8, ((y.val / 2 ^ b.val : ℕ) : ZMod 2).val * 2 ^ b.val) = y := by
  decide +kernel
theorem bitBytes_bitsOf (n : ℕ) (x : Bytes) (h : n ≤ x.length) : bitBytes (bitsOf (8 * n) x) = x.take n := by
  refine List.ext_getElem (by simp [h]) fun j a b => ?_
  have hj : j < n := by simpa using a
  simp only [bitBytes, List.getElem_ofFn, bitsOf, List.getElem_take]
  rw [← byte_bits x[j]]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  have := c.2
  rw [show (8 * j + c.val) / 8 = j by omega, show (8 * j + c.val) % 8 = c.val by omega,
    List.getD_eq_getElem _ _ (by omega)]
theorem bitsOf_take (n m : ℕ) (x : Bytes) (h : n ≤ 8 * m) : bitsOf n (x.take m) = bitsOf n x := by
  funext i
  have := i.2
  simp only [bitsOf, List.getD_eq_getElem?_getD, List.getElem?_take, show i.val / 8 < m by omega, if_true]
@[simp] theorem read32_str32 (x : Str32) (t : Bytes) : read32 (str32 x ++ t) = x := bitsOf_bitBytes (n := 32) x t
@[simp] theorem read64_str64 (x : Str64) (t : Bytes) : read64 (str64 x ++ t) = x := bitsOf_bitBytes (n := 64) x t
@[simp] theorem read32_str32' (x : Str32) : read32 (str32 x) = x := by simpa using read32_str32 x []
@[simp] theorem read64_str64' (x : Str64) : read64 (str64 x) = x := by simpa using read64_str64 x []
theorem str32_read32 {x : Bytes} (h : 32 ≤ x.length) : str32 (read32 x) = x.take 32 := bitBytes_bitsOf 32 x h
theorem str64_read64 {x : Bytes} (h : 64 ≤ x.length) : str64 (read64 x) = x.take 64 := bitBytes_bitsOf 64 x h
theorem str32_read32' {x : Bytes} (h : x.length = 32) : str32 (read32 x) = x := by
  rw [str32_read32 h.ge, List.take_of_length_le h.le]
theorem str64_read64' {x : Bytes} (h : x.length = 64) : str64 (read64 x) = x := by
  rw [str64_read64 h.ge, List.take_of_length_le h.le]
theorem read32_take (x : Bytes) : read32 (x.take 32) = read32 x := bitsOf_take 256 32 x le_rfl
theorem read64_take (x : Bytes) : read64 (x.take 64) = read64 x := bitsOf_take 512 64 x le_rfl
theorem str32_injective : Function.Injective str32 := Function.LeftInverse.injective read32_str32'
theorem str64_injective : Function.Injective str64 := Function.LeftInverse.injective read64_str64'
theorem read32_eq_iff {x : Bytes} {y : Str32} (h : 32 ≤ x.length) : read32 x = y ↔ x.take 32 = str32 y :=
  ⟨fun e => e ▸ (str32_read32 h).symm, fun e => by rw [← read32_take, e, read32_str32']⟩
theorem read64_eq_iff {x : Bytes} {y : Str64} (h : 64 ≤ x.length) : read64 x = y ↔ x.take 64 = str64 y :=
  ⟨fun e => e ▸ (str64_read64 h).symm, fun e => by rw [← read64_take, e, read64_str64']⟩
theorem str32_zero : str32 0 = List.replicate 32 0 := by decide +kernel
theorem str64_zero : str64 0 = List.replicate 64 0 := by decide +kernel
@[simp] theorem rhoBytes_length (x : Rho) : (rhoBytes x).length = 32 := by simp [rhoBytes]
theorem fix_append {n : ℕ} (f : Fin n → Fin 256) (t : Bytes) : fix n (List.ofFn f ++ t) = f := by
  funext i
  unfold fix
  rw [List.getD_append _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp)]; simp
theorem ofFn_fix_take {n : ℕ} {x : Bytes} (h : n ≤ x.length) : List.ofFn (fix n x) = x.take n := by
  refine List.ext_getElem (by simp [h]) fun i a b => ?_
  have : i < n := by simpa using a
  simp only [List.getElem_ofFn, fix, List.getElem_take]
  exact List.getD_eq_getElem _ _ (by omega)
@[simp] theorem fix_rhoBytes (x : Rho) (t : Bytes) : fix 32 (rhoBytes x ++ t) = x := fix_append x t
@[simp] theorem fix_rhoBytes' (x : Rho) : fix 32 (rhoBytes x) = x := fix_ofFn x
theorem rhoBytes_fix {x : Bytes} (h : 32 ≤ x.length) : rhoBytes (fix 32 x) = x.take 32 := ofFn_fix_take h
@[simp] theorem chainBytes_length (g : Fin 6 → Str64) : (chainBytes g).length = 384 := by
  rw [chainBytes, flatMap_length _ _ 64 fun _ => str64_length _]; rfl
@[simp] theorem readChain_chainBytes (g : Fin 6 → Str64) (t : Bytes) : readChain (chainBytes g ++ t) = g := by
  funext i
  rw [readChain, chainBytes, flatMap_block _ _ 64 (fun _ => str64_length _) t i (by simp), read64_str64]; simp
@[simp] theorem readChain_chainBytes' (g : Fin 6 → Str64) : readChain (chainBytes g) = g := by
  simpa using readChain_chainBytes g []
theorem chainBytes_readChain {x : Bytes} (h : 384 ≤ x.length) : chainBytes (readChain x) = x.take 384 := by
  rw [← blocks_flatMap 64 6 x, ← finRange_flatMap, chainBytes]
  refine List.flatMap_congr fun i _ => str64_read64 ?_
  have := i.2
  simp; omega

/-! ## Packed values -/

@[simp] theorem packQ_length {n : ℕ} (v : Fin n → Fq) : (packQ v).length = n * 23 / 8 := bitPack_length _ _
theorem unpackQ_packQ {n : ℕ} (p : Bytes) (v : Fin n → Fq) (t : Bytes) {a : ℕ} (ha : p.length = a) (h8 : 8 ∣ n * 23) :
    unpackQ n (p ++ (packQ v ++ t)) a = some v := residuesAt_pack p t v a ha (by norm_num [q]) h8
theorem unpackQ_packQ₀ {n : ℕ} (v : Fin n → Fq) (t : Bytes) (h8 : 8 ∣ n * 23) : unpackQ n (packQ v ++ t) 0 = some v :=
  unpackQ_packQ [] v t rfl h8
theorem unpackQ_some {n a : ℕ} {x : Bytes} {v : Fin n → Fq} (h : unpackQ n x a = some v) (i : Fin n) :
    (v i).val = bitsAt 23 x a i := by
  unfold unpackQ at h
  split at h
  · rename_i lt
    cases h
    exact ZMod.val_cast_of_lt (lt i i.2)
  · cases h
theorem packQ_unpackQ {n a : ℕ} {x : Bytes} {v : Fin n → Fq} (h : unpackQ n x a = some v) (h8 : 8 ∣ n * 23)
    (l : a + n * 23 / 8 ≤ x.length) : packQ v = (x.drop a).take (n * 23 / 8) := by
  obtain ⟨m, e⟩ := h8
  have e' : n * 23 / 8 = m := by omega
  rw [packQ, bitPack_eq, funext (unpackQ_some h)]
  unfold bitsAt
  rw [ofDigits_windows, e', Nat.mul_comm 23 n, e, pow_mul, show (2 : ℕ) ^ 8 = 256 from rfl, le_mod, le_number]
  simp; omega
theorem unpackQ_drop (n : ℕ) (x : Bytes) (a : ℕ) : unpackQ n (x.drop a) 0 = unpackQ n x a := rfl
/-- unpackQ reads the bytes of its values alone. -/
theorem unpackQ_take {n m : ℕ} (x : Bytes) (h : n * 23 ≤ 8 * m) : unpackQ n (x.take m) 0 = unpackQ n x 0 := by
  have e (i : ℕ) (hi : i < n) : bitsAt 23 (x.take m) 0 i = bitsAt 23 x 0 i := by
    unfold bitsAt
    simp only [List.drop_zero]
    by_cases l : m ≤ x.length
    · rw [← le_number m x l, number_le, show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul, window_mod]
      nlinarith
    · rw [List.take_of_length_le (by omega)]
  unfold unpackQ
  rw [if_congr (forall₂_congr fun i hi => by rw [e i hi]) (congrArg some (funext fun i => by rw [e i i.2])) rfl]
theorem packQ_injective {n : ℕ} (h8 : 8 ∣ n * 23) : Function.Injective (packQ (n := n)) := fun a b e =>
  Option.some.inj ((unpackQ_packQ₀ a [] h8).symm.trans (e ▸ unpackQ_packQ₀ b [] h8))
@[simp] theorem valsPair_pairVals (s : ModPair) : valsPair (pairVals s) = s := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · have := i.2
    simp only [valsPair, ofCoeffs, pairVals, coeff]
    rw [dif_pos (by omega), dif_pos (by omega)]
  · have := i.2
    simp only [valsPair, ofCoeffs, pairVals, coeff]
    rw [dif_pos (by omega), dif_neg (by omega), dif_pos (by omega)]
    exact congrArg s.2 (Fin.ext (Nat.add_sub_cancel_left ..))
theorem coeff_ofCoeffs (f : ℕ → Fq) {c : ℕ} (h : c < 2816) : coeff (ofCoeffs f) c = f c := by
  unfold coeff ofCoeffs
  split
  · rfl
  · rw [dif_pos (by omega)]; exact congrArg f (show 5 * 256 + (c - 5 * 256) = c by omega)
theorem coeff_zero (s : ModPair) {c : ℕ} (h : 2816 ≤ c) : coeff s c = 0 := by
  unfold coeff
  rw [dif_neg (by omega), dif_neg (by omega)]
@[simp] theorem pairVals_valsPair (v : Fin 2816 → Fq) : pairVals (valsPair v) = v := by
  funext c
  rw [pairVals, valsPair, coeff_ofCoeffs _ c.2, dif_pos c.2]

/-! ## Elements of the field -/

theorem fqBytes_eq (e : FqE) : fqBytes e = (List.finRange 11).flatMap fun i => le 3 (fqCoeffs e i).val := by
  rw [fqBytes, List.ofFn_eq_map, List.flatMap_def]
@[simp] theorem fqBytes_length (e : FqE) : (fqBytes e).length = 33 := by
  rw [fqBytes_eq, flatMap_length _ _ 3 fun _ => le_length _ _]; rfl
theorem fqBytes_coeff (e : FqE) (i : Fin 11) : number (((fqBytes e).drop (3 * i.val)).take 3) = (fqCoeffs e i).val := by
  have := flatMap_block (List.finRange 11) (fun i => le 3 (fqCoeffs e i).val) 3 (fun _ => le_length _ _) [] i (by simp)
  rw [List.append_nil, ← fqBytes_eq] at this
  rw [this, List.take_left' (le_length _ _), number_le, List.getElem_finRange]
  exact Nat.mod_eq_of_lt (lt_trans (ZMod.val_lt _) (by norm_num [q]))
@[simp] theorem fqRead_fqBytes (e : FqE) : fqRead (fqBytes e) = some e := by
  unfold fqRead
  rw [if_pos ⟨fqBytes_length e, fun i hi => (fqBytes_coeff e ⟨i, hi⟩).trans_lt (ZMod.val_lt _)⟩]
  simp only [fqBytes_coeff, ZMod.natCast_zmod_val, fqOf_fqCoeffs]
theorem fqRead_some {x : Bytes} {e : FqE} (h : fqRead x = some e) : fqBytes e = x := by
  unfold fqRead at h
  split at h
  · rename_i lt
    cases h
    rw [fqBytes_eq, fqCoeffs_fqOf]
    refine Eq.trans ?_ ((blocks_flatMap 3 11 x).trans (List.take_of_length_le lt.1.le))
    rw [← finRange_flatMap]
    refine List.flatMap_congr fun i _ => ?_
    have := i.2
    have := lt.1
    rw [ZMod.val_cast_of_lt (lt.2 i i.2), le_number, take_take_self]
    simp; omega
  · cases h
theorem fqBytes_injective : Function.Injective fqBytes := fun a b e =>
  Option.some.inj ((fqRead_fqBytes a).symm.trans (e ▸ fqRead_fqBytes b))
theorem three_length (a b c : FqE) : (fqBytes a ++ fqBytes b ++ fqBytes c).length = 99 := by simp
@[simp] theorem finalBytes_length (f : Final field) : (finalBytes f).length = 99 := three_length _ _ _
theorem readFinal_three (a b c : FqE) : readFinal (fqBytes a ++ fqBytes b ++ fqBytes c) = some ((a, b), c) := by
  unfold readFinal
  rw [List.append_assoc, List.take_left' (fqBytes_length _), List.drop_left' (fqBytes_length _),
    List.take_left' (fqBytes_length _), ← List.append_assoc, List.drop_left' (by simp)]
  simp only [fqRead_fqBytes]; rfl
@[simp] theorem readFinal_finalBytes (f : Final field) : readFinal (finalBytes f) = some f := readFinal_three _ _ _
theorem readFinal_some {x : Bytes} {f : Final field} (h : readFinal x = some f) : finalBytes f = x := by
  unfold readFinal at h
  cases a : fqRead (x.take 33) with
  | none => rw [a] at h; cases h
  | some a' =>
  cases b : fqRead ((x.drop 33).take 33) with
  | none => rw [a, b] at h; cases h
  | some b' =>
  cases c : fqRead (x.drop 66) with
  | none => rw [a, b, c] at h; cases h
  | some c' =>
    rw [a, b, c] at h; cases h
    show fqBytes a' ++ fqBytes b' ++ fqBytes c' = x
    rw [fqRead_some a, fqRead_some b, fqRead_some c, ← List.take_add, List.take_append_drop]

end Refine.Nunatak.Keygen
