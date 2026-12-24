import Proof.Shrincs.Twin
/-! Numbers and hash values as bytes. -/
namespace Upgrade.Shrincs.Reference

theorem foldl_bytes (a : ℕ) (l : Bytes) : l.foldl (fun x (b : Fin 256) => 256 * x + b.val) a = a * 256 ^ l.length + fromBytes l := by
  induction l generalizing a with
  | nil => simp [fromBytes]
  | cons b l ih => rw [fromBytes, List.foldl_cons, List.foldl_cons, ih, ih]; simp [pow_succ]; ring
theorem fromBytes_cons (b) (l : Bytes) : fromBytes (b :: l) = b * 256 ^ l.length + fromBytes l := by
  rw [fromBytes, List.foldl_cons, foldl_bytes]; simp
theorem fromBytes_lt (l : Bytes) : fromBytes l < 256 ^ l.length := by
  induction l with
  | nil => simp [fromBytes]
  | cons b l ih => rw [fromBytes_cons, List.length_cons, pow_succ]; nlinarith [b.2]
theorem from_to (x n) : fromBytes (toBytes x n) = x % 256 ^ n := by
  induction n with
  | zero => simp [toBytes, fromBytes, Nat.mod_one]
  | succ n ih => rw [toBytes, fromBytes_cons, ih, Nat.mod_pow_succ]; simp; ring
theorem toBytes_add (a x m) : ∀ n ≤ m, toBytes (a * 256 ^ m + x) n = toBytes x n
  | 0, _ => rfl
  | n + 1, h => by
    rw [toBytes, toBytes, toBytes_add a x m n (by omega)]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show a * 256 ^ (n + 1 + k) = 256 ^ n * (256 * (a * 256 ^ k)) by ring, Nat.mul_add_div (by positivity)]
    simp [Fin.ext_iff]
theorem to_from (l : Bytes) : toBytes (fromBytes l) l.length = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.length_cons, toBytes, fromBytes_cons, toBytes_add _ _ _ _ le_rfl, ih, mul_comm,
      Nat.mul_add_div (by positivity), Nat.div_eq_of_lt (fromBytes_lt l)]
    simp
theorem toBytes_inj {x y n} (a : x < 256 ^ n) (b : y < 256 ^ n) (e : toBytes x n = toBytes y n) : x = y := by
  rw [← Nat.mod_eq_of_lt a, ← from_to, e, from_to, Nat.mod_eq_of_lt b]

theorem bytes_cons (x l) : bytes (x :: l) = toBytes x 16 ++ bytes l := rfl
@[simp] theorem length_bytes (l) : (bytes l).length = 16 * l.length := by
  induction l <;> simp_all [bytes_cons, bytes.eq_1 []]; omega
theorem word_succ (x : Bytes) (h : x.length = 16) (r i) : word (x ++ r) (i + 1) = word r i := by
  rw [word, word, show 16 * (i + 1) = x.length + 16 * i by omega, List.drop_length_add_append]
theorem word_zero (x : Word) (r) : word (toBytes x 16 ++ r) 0 = x := by
  have := x.2
  simp [word, List.take_left', from_to, Fin.ext_iff]
theorem word_bytes : ∀ l i, word (bytes l) i = l.getD i 0
  | [], _ => by simp [word, bytes, fromBytes]
  | _ :: _, 0 => word_zero _ _
  | x :: l, i + 1 => by rw [bytes_cons, word_succ _ (by simp), word_bytes l i]; rfl
theorem toBytes_word (d : Bytes) (h : 16 ≤ d.length) : toBytes (word d 0) 16 = d.take 16 := by
  have l : (d.take 16).length = 16 := by simp [h]
  have := fromBytes_lt (d.take 16)
  have e := to_from (d.take 16)
  rw [l] at this e
  simpa [word, Nat.mod_eq_of_lt (show _ < 340282366920938463463374607431768211456 from this)] using e
theorem exists_bytes : ∀ (k) (d : Bytes), d.length = 16 * k → ∃ l, bytes l = d
  | 0, d, h => ⟨[], (List.length_eq_zero_iff.1 h).symm⟩
  | k + 1, d, h => by
    obtain ⟨l, e⟩ := exists_bytes k (d.drop 16) (by simp; omega)
    exact ⟨word d 0 :: l, by rw [bytes_cons, e, toBytes_word d (by omega), List.take_append_drop]⟩
theorem bytes_inj {l l'} (e : bytes l = bytes l') : l = l' := by
  have : l.length = l'.length := by simpa using congrArg List.length e
  refine List.ext_getElem this fun i a b => ?_
  have k := word_bytes l i
  rw [e, word_bytes] at k
  simpa [a, b] using k.symm

end Upgrade.Shrincs.Reference
