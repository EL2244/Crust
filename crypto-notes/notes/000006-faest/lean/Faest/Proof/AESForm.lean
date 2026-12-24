import Forms.Aes
import Faest.Spec.Constraints
import Faest.Spec.Laws.GF
import Faest.Proof.Bits

/-! Since Rijndael with four columns is AES, the proofs compute with the rounds of `Faest/Spec/AES.lean` for all six ciphers. -/
namespace Faest.AESForm
open Standards Standards.Fips197 Agree.Aes

theorem mul_eq (a b : B8) : (a * b).val = a.val • b.val := by
  refine Additive.ext₂ (fun a b => ((⟨a⟩ : B8) * ⟨b⟩).val) mul
    (fun c a b => congrArg GF.val (GF.add_mul ⟨a⟩ ⟨b⟩ ⟨c⟩)) (fun _ _ _ => xor_mul ..)
    (fun a b c => congrArg GF.val (GF.mul_add ⟨a⟩ ⟨b⟩ ⟨c⟩)) mul_xor ?_ a.val b.val
  simp only [mul_eq_multiple]; decide +kernel

theorem pow_eq (b : B8) (n : Nat) : (b ^ n).val = pow b.val n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow, ← ih, ← mul_eq]; rfl

theorem sbox_eq (b : B8) : Faest.sbox b = ⟨SBOX b.val⟩ := rfl

/-- Inversion, with `0 ↦ 0`, followed by the affine layer. -/
theorem _root_.Faest.sbox_affine (b : B8) : sbox b = sboxAffine (b ^ 254) := by
  rw [sbox_eq, show b ^ 254 = ⟨pow b.val 254⟩ from congrArg GF.mk (pow_eq b 254), pow_254, SBOX_eq]
  generalize b.val = b
  revert b; exact forall_byte (by decide +kernel)

/-- Bytes as elements of the field. -/
def elements {n : Nat} (x : Vector Standards.Byte n) : List B8 := x.toList.map GF.mk

theorem getD_tab {α : Type} {n i : Nat} (h : i < n) (f : Nat → α) (d : α) : (Faest.tab n f).getD i d = f i := by
  simp [Faest.tab, h]

variable {Nk Nr : Nat}

/-- For every number of rounds and every key schedule. -/
theorem encrypt_eq (x : Block) (w : Schedule Nr) :
    Faest.encrypt 4 Nr (elements w.flatten) (elements x) = elements (CIPHER x Nr w) := by
  let W (i : Nat) : Standards.Byte := ((elements w.flatten).getD i 0).val
  have add (s : List B8) (hs : s.length = 16) (n) (hn : n ≤ Nr) :
      let t := Faest.addBytes s (Faest.roundKey 4 (elements w.flatten) n)
      t.length = 16 ∧ ∀ i < 16, (t.getD i 0).val = (s.getD i 0).val ^^^ W (16 * n + i) := by
    have : (elements w.flatten).length = 16 * (Nr + 1) := by simp [elements]; omega
    refine ⟨by simp [Faest.addBytes, Faest.roundKey]; omega, fun i hi => ?_⟩
    simp only [W, Faest.addBytes, Faest.roundKey, List.getD_eq_getElem?_getD, List.getElem?_zipWith,
      List.getElem?_take_of_lt hi, List.getElem?_drop, List.getElem?_eq_getElem (hs ▸ hi),
      List.getElem?_eq_getElem (show 16 * n + i < (elements w.flatten).length by omega)]
    rfl
  have sub (s : List B8) (hs : s.length = 16) (i) (hi : i < 16) :
      ((Faest.subShift 4 s).getD i 0).val = Agree.Aes.subShift (fun i => (s.getD i 0).val) i := by
    have e : 4 * ((i / 4 + i % 4) % 4) + i % 4 = (i + 4 * (i % 4)) % 16 := by omega
    rw [Faest.subShift, Faest.shiftRows, getD_tab hi, Faest.rowShift, ite_eq_left (.inl (by decide)), e]
    simp [Agree.Aes.subShift, sbox_eq, hs, show (i + 4 * (i % 4)) % 16 < 16 by omega]
  have len (n) (hn : n ≤ Nr) : (Faest.roundState 4 (elements w.flatten) (elements x) n).length = 16 := by
    cases n <;> exact (add _ (by simp [elements, Faest.mixColumns, Faest.tab]) _ hn).1
  have last := add (Faest.subShift 4 (Faest.roundState 4 (elements w.flatten) (elements x) (Nr - 1)))
    (by simp [Faest.subShift, Faest.shiftRows, Faest.tab]) Nr (Nat.le_refl _)
  refine List.ext_getElem (last.1.trans (by simp [elements])) fun i hi hi' => ?_
  have h : i < 16 := by simpa [elements] using hi'
  have := last.2 i h
  rw [sub _ (len _ (by omega)) i h, ← getElem_CIPHER x (w := w) (W := W) (fun j hj r hr => ?_)
    (fun n i => ((Faest.roundState 4 (elements w.flatten) (elements x) n).getD i 0).val) (fun i h => ?_)
    (fun r hr i h => ?_) i h, List.getD_eq_getElem?_getD, ← Faest.encrypt, List.getElem?_eq_getElem hi] at this
  · exact (congrArg GF.mk this).trans (by simp [elements])
  · simp [W, elements, show 4 * j + r < 4 * (Nr + 1) * 4 by omega, show (4 * j + r) / 4 = j by omega,
      show (4 * j + r) % 4 = r by omega]
  · rw [Faest.roundState, (add _ (by simp [elements]) 0 (by omega)).2 i h]; simp [elements, h]
  · rw [Faest.roundState, (add _ (by simp [Faest.mixColumns, Faest.tab]) _ (by omega)).2 i h, Faest.mixColumns,
      getD_tab h, mix]
    have s (t) := sub _ (len r (by omega)) (i / 4 * 4 + (i + t) % 4) (by omega)
    simp only [← s, Nat.mul_comm 4, Nat.mod_add_mod]
    exact congrArg (· ^^^ _ ^^^ _ ^^^ _) (congr (congrArg HXor.hXor (mul_eq (Faest.byte 2) _)) (mul_eq (Faest.byte 3) _))

/-- For the three sizes of key. -/
theorem keyExpansion_eq [Combination Nk Nr] (key : Vector Standards.Byte (4 * Nk)) :
    Faest.keyExpansion Nk 4 Nr (elements key) = elements (KEYEXPANSION Nk key).flatten := by
  have := table3 Nk
  generalize hw : KEYEXPANSION Nk key = w
  have word (i j : Nat) (hj : j < i) (hi : i ≤ 4 * (Nr + 1)) :
      Faest.word ((elements w.flatten).take (4 * i)) j = elements w[j] := by
    refine List.ext_getElem (by simp [Faest.word, elements]; omega) fun r _ hr => ?_
    have : r < 4 := by simpa [elements] using hr
    simp [Faest.word, elements, show (4 * j + r) / 4 = j by omega, show (4 * j + r) % 4 = r by omega]
  have next (i) (hi : i < 4 * (Nr + 1)) :
      (elements w.flatten).take (4 * (i + 1)) = (elements w.flatten).take (4 * i) ++ elements w[i] := by
    rw [← word (i + 1) i (by omega) hi, Faest.word, List.drop_take, List.take_take, Nat.mul_succ, List.take_add]
    congr 2; omega
  have tmp (i h) (a b : Word) : Faest.addBytes (elements b)
      (let t := if i % Nk = 0 then Faest.addBytes ((Faest.rotWord (elements a)).map Faest.sbox)
        [Faest.rcon (i / Nk - 1), 0, 0, 0] else elements a
      if Nk > 6 ∧ i % Nk = 4 then t.map Faest.sbox else t) = elements (b ^^^ temp (Nr := Nr) Nk i h a) := by
    have four (a : Word) : elements a = [⟨a[0]⟩, ⟨a[1]⟩, ⟨a[2]⟩, ⟨a[3]⟩] :=
      congrArg elements (Word.ext (a := a) (b := #v[a[0], a[1], a[2], a[3]]) rfl rfl rfl rfl)
    have t := getElem_temp (Nr := Nr) i h a (fun t => a[t]?.getD 0) fun t ht => by simp [ht]
    have r : Faest.rcon (i / Nk - 1) = ⟨pow 0x02 (i / Nk - 1)⟩ := congrArg GF.mk (pow_eq ..)
    have add (a b : Standards.Byte) : (⟨a⟩ + ⟨b⟩ : B8) = ⟨a ^^^ b⟩ := rfl
    have zero : (0 : B8) = ⟨0⟩ := rfl
    rw [four a, four b, four (_ ^^^ _), get_xor, get_xor, get_xor, get_xor, t, t, t, t, r]
    simp only [added, Nat.reduceEqDiff, ↓reduceIte]
    repeat' split
    all_goals first | omega | simp [Faest.addBytes, Faest.rotWord, sbox_eq, add, zero]
  have loop (n i) (hi : Nk ≤ i) (hn : i + n = 4 * (Nr + 1)) : (List.range' i n).foldl (fun k i =>
      let tmp := Faest.word k (i - 1)
      let tmp := if i % Nk = 0 then
        Faest.addBytes ((Faest.rotWord tmp).map Faest.sbox) [Faest.rcon (i / Nk - 1), 0, 0, 0] else tmp
      let tmp := if Nk > 6 ∧ i % Nk = 4 then tmp.map Faest.sbox else tmp
      k ++ Faest.addBytes (Faest.word k (i - Nk)) tmp) ((elements w.flatten).take (4 * i)) = elements w.flatten := by
    induction n generalizing i with
    | zero => exact List.take_of_length_le (by simp [elements]; omega)
    | succ n ih =>
      have e := get_KEYEXPANSION key i (by omega)
      rw [dite_eq_right (by omega), hw] at e
      refine Eq.trans ?_ (ih (i + 1) (by omega) (by omega))
      rw [List.range'_succ, List.foldl_cons, next i (by omega), e, ← tmp, ← word i _ (by omega) (by omega),
        ← word i _ (by omega) (by omega)]
  refine Eq.trans ?_ (loop (4 * (Nr + 1) - Nk) Nk (Nat.le_refl _) (by omega))
  rw [Faest.keyExpansion]
  congr 1
  refine List.ext_getElem (by simp [elements]; omega) fun i hi _ => ?_
  have hi : i < 4 * Nk := by simpa [elements] using hi
  have e := get_KEYEXPANSION key (i / 4) (by omega)
  rw [dite_eq_left (by omega), hw] at e
  simp [elements, e, Nat.div_add_mod]

theorem bytesOf_eq {n : Nat} (x : BitVec (8 * n)) : Faest.bytesOf x = elements (bytesLE x) :=
  List.ext_getElem (by simp [Faest.bytesOf, Faest.tab, elements]) fun i _ _ => by
    simp [Faest.bytesOf, Faest.tab, elements, bytesLE]

theorem _root_.Faest.aes_eq_encrypt {lam : Nat} (h : lam = 128 ∨ lam = 192 ∨ lam = 256) (k : BitVec lam) (x : BitVec 128) :
    aes lam k x = ofBytes 128 (encrypt 4 (max (lam / 32) 4 + 6)
      (keyExpansion (lam / 32) 4 (max (lam / 32) 4 + 6) (bytesOf k)) (bytesOf x)) := by
  have e (Nk Nr) [Combination Nk Nr] (k : BitVec (8 * (4 * Nk))) :
      ofBytes 128 (elements (CIPHER (bytesLE (n := 16) x) Nr (KEYEXPANSION Nk (bytesLE (k.setWidth _))))) =
      ofBytes 128 (encrypt 4 Nr (keyExpansion Nk 4 Nr (bytesOf k)) (bytesOf x)) := by
    rw [bytesOf_eq, bytesOf_eq (n := 16), keyExpansion_eq, encrypt_eq, BitVec.setWidth_eq]
  rcases h with rfl | rfl | rfl
  · exact e 4 10 k
  · exact e 6 12 k
  · exact e 8 14 k

end Faest.AESForm
