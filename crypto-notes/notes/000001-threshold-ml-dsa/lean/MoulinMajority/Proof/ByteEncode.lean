import MoulinMajority.Proof.ByteFacts
open Common
noncomputable section
namespace MoulinMajority.Byte
open Classical Shared.Games MoulinMajority

theorem le_succ (n x : ℕ) : le (n + 1) x = Fin.ofNat 256 x :: le n (x / 256) := by
  unfold le
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · refine List.map_congr_left fun i _ => ?_
    simp [Function.comp, pow_succ', Nat.div_div_eq_div_mul]

theorem le_length (n x : ℕ) : (le n x).length = n := by simp [le]

theorem integer_le (n x : ℕ) : integer (le n x) = x % 256 ^ n := by
  induction n generalizing x with
  | zero => simp [le, integer, Nat.mod_one]
  | succ n ih =>
    rw [le_succ]
    simp only [integer, List.foldr_cons] at ih ⊢
    rw [ih, pow_succ', Nat.mod_mul]
    simp

theorem le_inj {n x y : ℕ} (hx : x < 256 ^ n) (hy : y < 256 ^ n) (h : le n x = le n y) : x = y := by
  have := congrArg integer h
  rwa [integer_le, integer_le, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

def lenBytes (L : ℕ) : ℕ := (8 * L).log2 / 8 + 1

theorem lenBytes_lt {L : ℕ} (h : L < 2 ^ 2037) : lenBytes L < 256 := by
  unfold lenBytes
  rcases Nat.eq_zero_or_pos L with h0 | hp
  · subst h0; simp
  · have : (8 * L).log2 < 2040 := (Nat.log2_lt (by omega)).2 (by
      have : (2 : ℕ) ^ 2040 = 8 * 2 ^ 2037 := by rw [show 2040 = 3 + 2037 from rfl, pow_add]; norm_num
      omega)
    omega

theorem lt_lenBytes (L : ℕ) : 8 * L < 256 ^ lenBytes L := by
  unfold lenBytes
  have h := Nat.lt_log2_self (n := 8 * L)
  have e : (256 : ℕ) ^ ((8 * L).log2 / 8 + 1) = 2 ^ (8 * ((8 * L).log2 / 8 + 1)) := by
    rw [pow_mul]; norm_num
  rw [e]
  exact h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem encode_cons (p : Bytes) (l : List Bytes) :
    encode (p :: l) = (Fin.ofNat 256 (lenBytes p.length) :: (le (lenBytes p.length) (8 * p.length)).reverse ++ p) ++ encode l := by
  simp [encode_form, lenBytes]

theorem encode_nil : encode [] = [] := encode_form []

theorem encode_ne_nil (p : Bytes) (l : List Bytes) : encode (p :: l) ≠ [] := by
  rw [encode_cons]; simp

theorem length_lt_of_mem {p : Bytes} {l : List Bytes} (h : p ∈ l) : p.length ≤ (encode l).length := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rw [encode_cons]
    rcases List.mem_cons.1 h with rfl | h
    · simp; omega
    · have := ih h; simp; omega

theorem encode_inj : EncodeInj := by
  intro l
  induction l with
  | nil => intro l' _ e; cases l' with
    | nil => rfl
    | cons p l' => exact absurd (e.symm.trans encode_nil) (encode_ne_nil p l')
  | cons p r ih =>
    intro l' hl e
    cases l' with
    | nil => exact absurd (e.trans encode_nil) (encode_ne_nil p r)
    | cons p' r' =>
      have hp : p.length < 2 ^ 2037 := (length_lt_of_mem (List.mem_cons_self ..)).trans_lt hl
      have hl' : (encode (p' :: r')).length < 2 ^ 2037 := e ▸ hl
      have hp' : p'.length < 2 ^ 2037 := (length_lt_of_mem (List.mem_cons_self ..)).trans_lt hl'
      rw [encode_cons, encode_cons] at e
      simp only [List.cons_append, List.cons.injEq, List.append_assoc] at e
      obtain ⟨e1, e2⟩ := e
      have n1 : lenBytes p.length = lenBytes p'.length := by
        have := congrArg Fin.val e1
        simpa [Fin.val_ofNat, Nat.mod_eq_of_lt (lenBytes_lt hp), Nat.mod_eq_of_lt (lenBytes_lt hp')] using this
      rw [n1] at e2
      obtain ⟨e3, e4⟩ := List.append_inj e2 (by simp [le_length])
      have e5 := le_inj (n1 ▸ lt_lenBytes p.length) (lt_lenBytes p'.length) (List.reverse_injective e3)
      obtain ⟨e6, e7⟩ := List.append_inj e4 (by omega)
      subst e6
      have hr : (encode r).length < 2 ^ 2037 := by
        have : (encode r).length ≤ (encode (p :: r)).length := by rw [encode_cons]; simp; omega
        exact this.trans_lt hl
      rw [ih r' hr e7]

theorem decode_sound : DecodeSound := fun d l h => by
  unfold decodeParts at h
  split_ifs at h with hd
  · cases h; exact hd.choose_spec
theorem decode_encode : DecodeEncode := fun l hl => by
  have hd : ∃ l', encode l' = encode l := ⟨l, rfl⟩
  unfold decodeParts
  rw [dif_pos hd]
  congr 1
  exact (encode_inj l hd.choose hl hd.choose_spec.symm).symm

end MoulinMajority.Byte
