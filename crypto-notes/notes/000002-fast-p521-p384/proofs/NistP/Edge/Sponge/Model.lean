import NistP.Protocol.Keccak
/-!
# SHAKE256 in pieces

A state of 200 bytes and a position, which takes bytes in and gives bytes out one at a time.  It stands between the
specification, which works on whole strings, and the code.
-/
namespace NistP.Edge
open NistP.Hash NistP.Hash.Keccak

structure Sponge where
  st : Bytes
  pos : Nat
  deriving DecidableEq

namespace Sponge

/-- The permutation on bytes. -/
def perm (s : Bytes) : Bytes := bytes (permute (lanes s))

def xorAt (s : Bytes) (i : Nat) (b : UInt8) : Bytes := s.set i (s.getD i 0 ^^^ b)

def init : Sponge := ⟨zeros 200, 0⟩

def take (s : Sponge) (b : UInt8) : Sponge :=
  if s.pos + 1 = 136 then ⟨perm (xorAt s.st s.pos b), 0⟩ else ⟨xorAt s.st s.pos b, s.pos + 1⟩

def absorb (s : Sponge) (m : Bytes) : Sponge := m.foldl take s

def finish (s : Sponge) : Sponge := ⟨xorAt (xorAt s.st s.pos 0x1f) 135 0x80, 136⟩

/-- A new block if the last one is used up. -/
def ready (s : Sponge) : Sponge := if s.pos = 136 then ⟨perm s.st, 0⟩ else s

def squeeze (s : Sponge) : Nat → Bytes × Sponge
  | 0 => ([], s)
  | n + 1 =>
    let r := squeeze ⟨s.ready.st, s.ready.pos + 1⟩ n
    (s.ready.st.getD s.ready.pos 0 :: r.1, r.2)

/-- The state after the message `m` went in and `k` bytes came out. -/
def after (m : Bytes) (k : Nat) : Sponge := ((init.absorb m).finish.squeeze k).2

/-! ## Bytes and lanes -/

/-- Least significant byte first. -/
def le (l : Bytes) : Nat := beNat l.reverse

@[simp] theorem le_nil : le [] = 0 := rfl
theorem le_cons (b : UInt8) (l : Bytes) : le (b :: l) = b.toNat + 256 * le l := by
  simp [le, beNat_concat]; omega
theorem le_lt (l : Bytes) : le l < 256 ^ l.length := by simpa [le] using beNat_lt l.reverse

/-- `t` added into the beginning of `s`. -/
def mix : Bytes → Bytes → Bytes
  | a :: s, b :: t => (a ^^^ b) :: mix s t
  | s, _ => s

@[simp] theorem mix_nil (s : Bytes) : mix s [] = s := by cases s <;> rfl
@[simp] theorem nil_mix (t : Bytes) : mix [] t = [] := by cases t <;> rfl
@[simp] theorem length_mix : ∀ s t : Bytes, (mix s t).length = s.length
  | [], _ => by simp
  | _ :: _, [] => by simp
  | _ :: s, _ :: t => by simp [mix, length_mix s t]

theorem take_mix : ∀ (n : Nat) (s t : Bytes), (mix s t).take n = mix (s.take n) (t.take n)
  | 0, _, _ => by simp
  | _ + 1, [], _ => by simp
  | _ + 1, _ :: _, [] => by simp
  | n + 1, _ :: s, _ :: t => by simp [mix, take_mix n s t]

theorem drop_mix : ∀ (n : Nat) (s t : Bytes), (mix s t).drop n = mix (s.drop n) (t.drop n)
  | 0, _, _ => by simp
  | _ + 1, [], _ => by simp
  | _ + 1, _ :: _, [] => by simp
  | n + 1, _ :: s, _ :: t => by simp [mix, drop_mix n s t]

theorem xor_split (a b x y : Nat) (ha : a < 256) (hb : b < 256) :
    (a + 256 * x) ^^^ (b + 256 * y) = (a ^^^ b) + 256 * (x ^^^ y) := by
  have h1 := @Nat.xor_div_two_pow (a + 256 * x) (b + 256 * y) 8
  have h2 := @Nat.xor_mod_two_pow (a + 256 * x) (b + 256 * y) 8
  rw [show (a + 256 * x) / 2 ^ 8 = x by omega, show (b + 256 * y) / 2 ^ 8 = y by omega] at h1
  rw [show (a + 256 * x) % 2 ^ 8 = a by omega, show (b + 256 * y) % 2 ^ 8 = b by omega] at h2
  omega

theorem le_mix : ∀ s t : Bytes, t.length ≤ s.length → le (mix s t) = le s ^^^ le t
  | _, [], _ => by simp
  | [], _ :: _, h => by simp at h
  | a :: s, b :: t, h => by
    rw [mix, le_cons, le_cons, le_cons, le_mix s t (by simpa using h), xor_split _ _ _ _ a.toNat_lt b.toNat_lt, UInt8.toNat_xor]

theorem pieces_mix : ∀ (c : Nat) (s t : Bytes), t.length ≤ s.length →
    (pieces 8 c (mix s t)).map (fun w => UInt64.ofNat (beNat w.reverse)) =
      List.zipWith (· ^^^ ·) ((pieces 8 c s).map fun w => UInt64.ofNat (beNat w.reverse))
        ((pieces 8 c t).map fun w => UInt64.ofNat (beNat w.reverse))
  | 0, _, _, _ => rfl
  | c + 1, s, t, h => by
    simp only [pieces, List.map_cons, List.zipWith_cons_cons, take_mix, drop_mix]
    rw [pieces_mix c _ _ (by simp; omega)]
    congr 1
    have := le_mix (s.take 8) (t.take 8) (by simp; omega)
    simp only [le] at this
    rw [this, UInt64.ofNat_xor]

theorem lanes_mix {s t : Bytes} (h : t.length ≤ s.length) :
    lanes (mix s t) = List.zipWith (· ^^^ ·) (lanes s) (lanes t) := pieces_mix 25 s t h

theorem length_bytes (a : State) : (bytes a).length = 8 * a.length := by
  induction a with
  | nil => rfl
  | cons w a ih => simp only [bytes, List.flatMap_cons, List.length_append] at ih ⊢; simp [ih]; omega

theorem pieces_bytes : ∀ a : State, (pieces 8 a.length (bytes a)).map (fun w => UInt64.ofNat (beNat w.reverse)) = a
  | [] => rfl
  | w :: a => by
    have e : bytes (w :: a) = (beBytes 8 w.toNat).reverse ++ bytes a := by simp [bytes]
    rw [List.length_cons, pieces, e, List.take_left' (by simp), List.drop_left' (by simp), List.map_cons, pieces_bytes a,
      List.reverse_reverse, beNat_beBytes (by have := w.toNat_lt; omega), UInt64.ofNat_toNat]

theorem lanes_bytes {a : State} (h : a.length = 25) : lanes (bytes a) = a := by
  have := pieces_bytes a; rwa [h] at this

theorem bytes_pieces : ∀ (c : Nat) (s : Bytes), s.length = 8 * c →
    bytes ((pieces 8 c s).map fun w => UInt64.ofNat (beNat w.reverse)) = s
  | 0, s, h => by simp at h; subst h; rfl
  | c + 1, s, h => by
    have ih := bytes_pieces c (s.drop 8) (by simp; omega)
    have hl : (s.take 8).reverse.length = 8 := by simp; omega
    have lt := beNat_lt (s.take 8).reverse
    rw [hl] at lt
    simp only [pieces, List.map_cons, bytes, List.flatMap_cons] at ih ⊢
    rw [ih, UInt64.toNat_ofNat', Nat.mod_eq_of_lt lt, beBytes_beNat' hl, List.reverse_reverse, List.take_append_drop]

theorem bytes_lanes {s : Bytes} (h : s.length = 200) : bytes (lanes s) = s := bytes_pieces 25 s h

theorem length_pieces (n : Nat) : ∀ (c : Nat) (s : Bytes), (pieces n c s).length = c
  | 0, _ => rfl
  | c + 1, s => by simp [pieces, length_pieces n c]

theorem length_lanes (s : Bytes) : (lanes s).length = 25 := by simp [lanes, length_pieces]

/-- One round of the specification. -/
def round (a : State) (rc : UInt64) : State := iota rc (chi (pi (rho (theta a))))

theorem length_round (a : State) (rc : UInt64) : (round a rc).length = 25 := by
  have (x : State) : (iota rc x).length = x.length := by cases x <;> rfl
  simp [round, this, chi, build]

theorem length_rounds : ∀ (l : List UInt64) (a : State), a.length = 25 → (l.foldl round a).length = 25
  | [], _, h => h
  | rc :: l, a, _ => length_rounds l _ (length_round a rc)

theorem permute_eq (a : State) : permute a = roundConstants.foldl round a := rfl

theorem length_permute (a : State) : (permute a).length = 25 := by
  rw [permute_eq]; unfold roundConstants; rw [List.foldl_cons]; exact length_rounds _ _ (length_round _ _)

theorem length_perm (s : Bytes) : (perm s).length = 200 := by rw [perm, length_bytes, length_permute]

theorem perm_bytes {a : State} (h : a.length = 25) : perm (bytes a) = bytes (permute a) := by rw [perm, lanes_bytes h]

@[simp] theorem length_xorAt (s : Bytes) (i : Nat) (b : UInt8) : (xorAt s i b).length = s.length := by simp [xorAt]

theorem xorAt_mix : ∀ (s t : Bytes) (b : UInt8), xorAt (mix s t) t.length b = mix s (t ++ [b])
  | [], _, _ => by simp [xorAt]
  | a :: s, [], b => by simp [xorAt, mix]
  | a :: s, c :: t, b => by
    have := xorAt_mix s t b
    simp only [xorAt] at this
    simp [xorAt, mix, ← this]

theorem mix_zeros : ∀ (s t : Bytes) (n : Nat), mix s (t ++ zeros n) = mix s t
  | [], _, _ => by simp
  | a :: s, [], 0 => by simp [zeros]
  | a :: s, [], n + 1 => by
    have := mix_zeros s [] n
    simp only [zeros, List.nil_append, mix_nil] at this
    simp [zeros, List.replicate_succ, mix, this]
  | a :: s, c :: t, n => by simp [mix, mix_zeros s t n]

/-! ## The state keeps its shape -/

/-- While bytes go in. -/
def In (s : Sponge) : Prop := s.st.length = 200 ∧ s.pos < 136
/-- While bytes come out. -/
def Out (s : Sponge) : Prop := s.st.length = 200 ∧ s.pos ≤ 136

theorem in_init : init.In := by simp [In, init]
theorem In.take {s : Sponge} (h : s.In) (b : UInt8) : (s.take b).In := by
  unfold Sponge.take; split
  · exact ⟨length_perm _, show (0 : Nat) < 136 by decide⟩
  · exact ⟨by simpa using h.1, by have := h.2; dsimp only; omega⟩
theorem In.absorb {s : Sponge} (h : s.In) (m : Bytes) : (s.absorb m).In := by
  induction m generalizing s with
  | nil => exact h
  | cons b m ih => exact ih (h.take b)
theorem In.finish {s : Sponge} (h : s.In) : s.finish.Out := ⟨by simpa [Sponge.finish] using h.1, Nat.le_refl _⟩
theorem Out.ready {s : Sponge} (h : s.Out) : s.ready.In := by
  unfold Sponge.ready; split
  · exact ⟨length_perm _, show (0 : Nat) < 136 by decide⟩
  · exact ⟨h.1, by have := h.2; omega⟩
theorem Out.squeeze {s : Sponge} (h : s.Out) (n : Nat) : (s.squeeze n).2.Out := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih => exact ih ⟨h.ready.1, h.ready.2⟩
theorem out_after (m : Bytes) (k : Nat) : (after m k).Out := (in_init.absorb m).finish.squeeze k

@[simp] theorem absorb_nil (s : Sponge) : s.absorb [] = s := rfl
theorem absorb_cons (s : Sponge) (b : UInt8) (m : Bytes) : s.absorb (b :: m) = (s.take b).absorb m := rfl
theorem absorb_append (s : Sponge) (a b : Bytes) : s.absorb (a ++ b) = (s.absorb a).absorb b := List.foldl_append

@[simp] theorem length_squeeze (s : Sponge) (n : Nat) : (s.squeeze n).1.length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [squeeze, ih]

theorem squeeze_add (s : Sponge) (k n : Nat) :
    s.squeeze (k + n) = ((s.squeeze k).1 ++ ((s.squeeze k).2.squeeze n).1, ((s.squeeze k).2.squeeze n).2) := by
  induction k generalizing s with
  | zero => simp [squeeze]
  | succ k ih => rw [Nat.add_right_comm]; simp [squeeze, ih]

/-! ## Against the specification -/

theorem pieces_append (n : Nat) : ∀ (c : Nat) (s t : Bytes), n * c ≤ s.length → pieces n c (s ++ t) = pieces n c s
  | 0, _, _, _ => rfl
  | c + 1, s, t, h => by
    rw [Nat.mul_succ] at h
    rw [pieces, pieces, List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
      pieces_append n c _ _ (by simp; omega)]

theorem pieces_succ (n : Nat) : ∀ (c : Nat) (s : Bytes), pieces n (c + 1) s = pieces n c s ++ [(s.drop (n * c)).take n]
  | 0, _ => by simp [pieces]
  | c + 1, s => by
    rw [pieces, pieces_succ n c, pieces, List.drop_drop, Nat.mul_succ, Nat.add_comm n]; rfl

theorem length_absorb (p : Bytes) : (Keccak.absorb 136 p).length = 25 := by
  unfold Keccak.absorb
  generalize p.length / 136 = c
  cases c with
  | zero => simp [pieces]
  | succ c => rw [pieces_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]; exact length_permute _

/-- A last block of 136 bytes behind whole blocks and a rest. -/
theorem absorb_block (m t : Bytes) (h : m.length % 136 + t.length = 136) :
    bytes (Keccak.absorb 136 (m ++ t)) = perm (mix (bytes (Keccak.absorb 136 m)) (m.drop (136 * (m.length / 136)) ++ t)) := by
  have e : (m ++ t).length / 136 = m.length / 136 + 1 := by simp; omega
  have l := length_absorb m
  rw [perm, lanes_mix (by simp [length_bytes, l]; omega), lanes_bytes l]
  conv => lhs; rw [Keccak.absorb, e, pieces_succ, List.foldl_append, pieces_append _ _ _ _ (by omega)]
  rw [List.drop_append_of_le_length (by omega), List.take_of_length_le (by simp; omega), List.foldl_cons, List.foldl_nil]
  rfl

theorem absorb_init_rev : ∀ m : Bytes, init.absorb m.reverse =
    ⟨mix (bytes (Keccak.absorb 136 m.reverse)) (m.reverse.drop (136 * (m.reverse.length / 136))), m.reverse.length % 136⟩
  | [] => by decide +kernel
  | b :: r => by
    rw [List.reverse_cons, absorb_append, absorb_init_rev r]
    generalize r.reverse = m
    have e : m.length % 136 = (m.drop (136 * (m.length / 136))).length := by simp; omega
    show Sponge.take _ b = _
    unfold Sponge.take
    dsimp only
    split
    · rename_i h
      rw [e, xorAt_mix, ← absorb_block m [b] h, List.drop_of_length_le (by simp; omega), mix_nil]
      congr 1; simp; omega
    · rename_i h
      have q : (m ++ [b]).length / 136 = m.length / 136 := by simp; omega
      have : Keccak.absorb 136 (m ++ [b]) = Keccak.absorb 136 m := by
        rw [Keccak.absorb, q, pieces_append _ _ _ _ (by omega)]; rfl
      rw [q, this, List.drop_append_of_le_length (by omega), ← xorAt_mix, ← e]
      congr 1; simp; omega

theorem absorb_init (m : Bytes) : init.absorb m =
    ⟨mix (bytes (Keccak.absorb 136 m)) (m.drop (136 * (m.length / 136))), m.length % 136⟩ := by
  simpa using absorb_init_rev m.reverse

theorem xorAt_twice (s : Bytes) (i : Nat) (a b : UInt8) : xorAt (xorAt s i a) i b = xorAt s i (a ^^^ b) := by
  by_cases h : i < s.length
  · simp [xorAt, h, UInt8.xor_assoc]
  · simp [xorAt, List.set_eq_of_length_le (Nat.le_of_not_lt h)]

theorem perm_finish (m : Bytes) : perm (init.absorb m).finish.st = bytes (Keccak.absorb 136 (pad 136 0x1f m)) := by
  have e : m.length % 136 = (m.drop (136 * (m.length / 136))).length := by simp; omega
  rw [absorb_init, finish, pad]
  dsimp only
  split
  · rename_i h
    rw [show m.length % 136 = 135 by omega, xorAt_twice, absorb_block _ _ (by simp; omega), ← xorAt_mix, ← e,
      show m.length % 136 = 135 by omega]
    rfl
  · rename_i h
    rw [List.append_assoc, List.append_assoc, absorb_block _ _ (by simp; omega), ← List.append_assoc, ← List.append_assoc,
      ← xorAt_mix, mix_zeros, ← xorAt_mix, ← e]
    congr 2; simp; omega

theorem squeeze_spec : ∀ (n c pos : Nat) (a : State), a.length = 25 → pos ≤ 136 → pos + n ≤ 136 * c →
    (squeeze ⟨bytes a, pos⟩ n).1 = ((Keccak.squeeze 136 c a).drop pos).take n
  | 0, _, _, _, _, _, _ => by simp [squeeze]
  | n + 1, 0, _, _, _, _, h => by omega
  | n + 1, c + 1, pos, a, ha, hp, h => by
    have step (c pos : Nat) (a : State) (ha : a.length = 25) (hp : pos < 136) :
        ((Keccak.squeeze 136 (c + 1) a).drop pos).take (n + 1) =
          (bytes a).getD pos 0 :: ((Keccak.squeeze 136 (c + 1) a).drop (pos + 1)).take n := by
      have l : ((bytes a).take 136).length = 136 := by simp [length_bytes, ha]
      rw [List.drop_eq_getElem_cons (by simp [Keccak.squeeze, l]; omega), List.take_succ_cons]
      congr 1
      simp only [Keccak.squeeze]
      rw [List.getElem_append_left (by omega), List.getElem_take, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem]; rfl
    by_cases e : pos = 136
    · subst e
      obtain ⟨c, rfl⟩ : ∃ d, c = d + 1 := ⟨c - 1, by omega⟩
      have : (Keccak.squeeze 136 (c + 1 + 1) a).drop 136 = (Keccak.squeeze 136 (c + 1) (permute a)).drop 0 := by
        rw [Keccak.squeeze, List.drop_left' (by simp [length_bytes, ha])]; rfl
      rw [this, step c 0 _ (length_permute a) (by decide)]
      simp only [squeeze, ready, ite_true, perm_bytes ha]
      rw [squeeze_spec n (c + 1) _ _ (length_permute a) (by decide) (by omega)]
    · rw [step c pos a ha (by omega)]
      simp only [squeeze, ready, e, ite_false]
      rw [squeeze_spec n (c + 1) _ _ ha (by omega) (by omega)]

/-- The machine computes SHAKE256. -/
theorem squeeze_finish (m : Bytes) (n : Nat) : ((init.absorb m).finish.squeeze n).1 = shake256 m n := by
  have := squeeze_spec n ((n + 135) / 136) 0 _ (length_absorb (pad 136 0x1f m)) (by decide) (by omega)
  rw [shake256, ← List.drop_zero (l := Keccak.squeeze ..), ← this, ← perm_finish]
  cases n with
  | zero => rfl
  | succ n => simp [squeeze, ready, finish]

theorem after_zero (m : Bytes) : after m 0 = (init.absorb m).finish := rfl

theorem length_shake256 (m : Bytes) (n : Nat) : (shake256 m n).length = n := by rw [← squeeze_finish, length_squeeze]

/-- The output in pieces. -/
theorem squeeze_after (m : Bytes) (k n : Nat) :
    (after m k).squeeze n = ((shake256 m (k + n)).drop k, after m (k + n)) := by
  rw [← squeeze_finish, after, after, squeeze_add, List.drop_left' (length_squeeze ..)]

theorem take_shake256 (m : Bytes) (k n : Nat) : (shake256 m (k + n)).take k = shake256 m k := by
  rw [← squeeze_finish, ← squeeze_finish, squeeze_add, List.take_left' (length_squeeze ..)]

end Sponge
end NistP.Edge
