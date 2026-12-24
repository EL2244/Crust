import Refine.SeedEngine.Proof.Lanes
/-! # Writes of bytes and words of the states -/
noncomputable section
namespace Refine.SeedEngine.Proof.Reader
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Common (Bytes)
open Fips204.Keccak (State keccakF absorb xorBlock xorByte readByte kmacXof256)
open Refine.Mldsa (st read cshakeHead)

/-! ## Writes of bytes -/
theorem put_eq {α : Type} (l s : List α) (i : ℕ) (h : i + s.length ≤ l.length) :
    l.setSlice! i s = l.take i ++ s ++ l.drop (i + s.length) := by
  simp only [List.setSlice!]
  rw [min_eq_left (by omega), List.take_length]
theorem put_length {α : Type} (l s : List α) (i : ℕ) (h : i + s.length ≤ l.length) : (l.setSlice! i s).length = l.length := by
  rw [put_eq l s i h]; simp; omega
theorem put_bytes (l s : List U8) (i : ℕ) : bytes (l.setSlice! i s) = (bytes l).setSlice! i (bytes s) := by
  simp [List.setSlice!, bytes_take, bytes_drop]
theorem put_take {α : Type} (l s : List α) (i : ℕ) (h : i + s.length ≤ l.length) :
    (l.setSlice! i s).take (i + s.length) = l.take i ++ s := by
  rw [put_eq l s i h, List.take_left' (by simp; omega)]
theorem put_twice {α : Type} (l s : List α) (i : ℕ) (h : i + s.length ≤ l.length) :
    l.setSlice! i ((l.drop i).setSlice! 0 s) = l.setSlice! i s := by
  have h1 : 0 + s.length ≤ (l.drop i).length := by simp; omega
  have h2 := put_length _ _ _ h1
  rw [put_eq l _ i (by rw [h2]; simp; omega), h2, put_eq _ _ _ h1, put_eq l s i h,
    show l.drop (i + (l.drop i).length) = [] from List.drop_eq_nil_of_le (by simp; omega)]
  simp
theorem put_getD (l s : Bytes) (i j : ℕ) (h : i + s.length ≤ l.length) :
    (l.setSlice! i s).getD j 0 = if i ≤ j ∧ j < i + s.length then s.getD (j - i) 0 else l.getD j 0 := by
  rw [put_eq l s i h]
  have hl : (l.take i).length = i := by simp; omega
  split_ifs with c
  · rw [List.getD_append _ _ _ _ (by simp; omega), List.getD_append_right _ _ _ _ (by omega), hl]
  · by_cases c' : j < i
    · rw [List.append_assoc, List.getD_append _ _ _ _ (by omega)]
      simp [List.getD_eq_getElem?_getD, c']
    · rw [List.getD_append_right _ _ _ _ (by simp; omega)]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, List.length_append, hl]
      congr 2; omega
theorem getD_read (t : Tape) (i n j : ℕ) (h : j < n) : (read t i n).getD j 0 = t (i + j) := by
  simp [Refine.Mldsa.read, List.getD_eq_getElem?_getD, h]
theorem part_eq_read (x : Bytes) (t : Tape) (a i n : ℕ) (h : a + n ≤ x.length) (e : ∀ j < n, x.getD (a + j) 0 = t (i + j)) :
    (x.drop a).take n = read t i n := by
  refine List.ext_getElem (by simp; omega) fun j h1 h2 => ?_
  have hj : j < n := by simpa using h2
  have := e j hj
  rw [List.getD_eq_getElem _ _ (by omega)] at this
  simp [Refine.Mldsa.read, ← this]
theorem le_split (m n k : ℕ) : le (m + n) k = le m k ++ le n (k / 256 ^ m) := by
  induction m generalizing k with
  | zero => simp [le]
  | succ m ih => rw [show m + 1 + n = (m + n) + 1 by omega, le_succ, le_succ, ih, pow_succ', Nat.div_div_eq_div_mul]; rfl

/-! ## Words of the states -/
/-- Word w of state l. -/
def wd (a : Array (Array U64 4#usize) 25#usize) (w l : ℕ) : BitVec 64 := ((a.val[w]!).val[l]!).bv
theorem wd_get (a : Array (Array U64 4#usize) 25#usize) (w l : ℕ) (hw : w < a.val.length) (hl : l < a.val[w].val.length) :
    (a.val[w].val[l]).bv = wd a w l := by
  rw [wd, getElem!_pos a.val w hw, getElem!_pos _ l hl]
theorem wd_set (a : Array (Array U64 4#usize) 25#usize) (w l : Usize) (v : U64) (hw : w.val < a.val.length) (hl : l.val < 4)
    (x y : ℕ) : wd (a.set w (a.val[w.val].set l v)) x y = if x = w.val ∧ y = l.val then v.bv else wd a x y := by
  have h4 : a.val[w.val].val.length = 4 := by simp
  unfold wd
  rw [Array.set_val_eq]
  by_cases c : x = w.val
  · subst c
    rw [getElem!_pos (a.val.set _ _) _ (by simpa using hw), List.getElem_set_self, Array.set_val_eq, getElem!_pos a.val _ hw]
    by_cases c' : y = l.val
    · subst c'; rw [if_pos ⟨rfl, rfl⟩, getElem!_pos _ _ (by simp; omega)]; simp
    · rw [if_neg (fun h => c' h.2)]; simp [List.getElem!_eq_getElem?_getD, Ne.symm c']
  · rw [if_neg (fun h => c h.1)]; simp [List.getElem!_eq_getElem?_getD, Ne.symm c]
theorem aes_aes : keys.Long.Insts.CoreCmpPartialEqLong.eq .Aes .Aes = ok true := by
  simp [keys.Long.Insts.CoreCmpPartialEqLong.eq]
theorem keccak_aes : keys.Long.Insts.CoreCmpPartialEqLong.eq .Keccak .Aes = ok false := by
  simp [keys.Long.Insts.CoreCmpPartialEqLong.eq, read_discriminant, keys.Long.read_discriminant]
theorem wd_xor {A : Array (Array U64 4#usize) 25#usize} (w l : Usize) {a a1 a2 : Array U64 4#usize} {i1 i2 v : U64} {hw hl hw'}
    (ha : a = A.val[w.val]'hw) (h1 : i1 = a.val[l.val]'hl) (h2 : i2.bv = i1.bv ^^^ v.bv) (ha1 : a1 = A.val[w.val]'hw')
    (ha2 : a2 = a1.set l i2) (x y : ℕ) : wd (A.set w a2) x y = if x = w.val ∧ y = l.val then wd A x y ^^^ v.bv else wd A x y := by
  subst ha ha1 ha2 h1
  rw [wd_set _ _ _ _ hw (by simpa using hl), h2, wd_get]
  split_ifs with c
  · rw [c.1, c.2]
  · rfl
theorem side_of_words {s : lanes.States} {l : ℕ} {A : State} (h : ∀ w < 25, wd s.words w l = Fips204.Keccak.lane A w) : side s l = A :=
  Refine.Mldsa.Sponge.lane_ext fun w hw => (lane_side s l w hw).trans (h w hw)
theorem ofNat_le8 (x : U64) : BitVec.ofNat 64 (number (le 8 x.val)) = x.bv := by
  have : x.val < 256 ^ 8 := by scalar_tac
  rw [number_le, Nat.mod_eq_of_lt this]
  exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt x.bv.isLt)
theorem le_pair (lo hi : ℕ) (h : lo < 2 ^ 64) : le 16 (2 ^ 64 * hi + lo) = le 8 lo ++ le 8 hi := by
  rw [show 16 = 8 + 8 from rfl, le_split, show (2 ^ 64 * hi + lo) / 256 ^ 8 = hi by omega]
  congr 1
  refine List.map_congr_left fun i hi => Fin.ext ?_
  have : i < 8 := by simpa using hi
  simp only [Fin.ofNat]
  interval_cases i <;> omega
theorem usize_max (W : Words64) : Usize.max = 2 ^ 64 - 1 := by
  simp only [Usize.max, Usize.numBits, UScalarTy.numBits, show System.Platform.numBits = 64 from W]

end Refine.SeedEngine.Proof.Reader
