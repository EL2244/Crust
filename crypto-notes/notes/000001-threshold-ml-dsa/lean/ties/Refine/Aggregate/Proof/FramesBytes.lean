import Aggregate.Circuit.Statement.Fidelity.Value
import Digest.Ring
import Refine.Aggregate.Statement.Oracle
open Aggregate.Iop.MessageClaim

namespace Refine.Aggregate
open Aeneas Aeneas.Std Aggregate.Reader Aggregate.Iop Aggregate.Iop.Compile
open Aggregate.Iop.Entries (Bytes)

def ofLe (l : Bytes) : ℕ := Nat.ofDigits 256 (l.map Fin.val)

theorem le_succ (n x : ℕ) : le (n + 1) x = Fin.ofNat 256 x :: le n (x / 256) := by
  unfold le
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · simp
  · apply List.map_congr_left
    intro i _
    simp only [Function.comp, pow_succ', Nat.div_div_eq_div_mul]

@[simp] theorem le_length (n x : ℕ) : (le n x).length = n := by simp [le]

theorem ofLe_le (n x : ℕ) : ofLe (le n x) = x % 256 ^ n := by
  induction n generalizing x with
  | zero => simp [ofLe, le, Nat.mod_one]
  | succ n ih =>
    rw [le_succ, ofLe, List.map_cons, Nat.ofDigits_cons, ← ofLe, ih, Fin.val_ofNat, pow_succ', Nat.mod_mul]

theorem le_inj {n x y : ℕ} (hx : x < 256 ^ n) (hy : y < 256 ^ n) (h : le n x = le n y) : x = y := by
  have := congrArg ofLe h
  rwa [ofLe_le, ofLe_le, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this

theorem le_app {n x y : ℕ} {s t : Bytes} (hx : x < 256 ^ n) (hy : y < 256 ^ n) (h : le n x ++ s = le n y ++ t) :
    x = y ∧ s = t := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp)
  exact ⟨le_inj hx hy h1, h2⟩

theorem bytesOf_cons (w : Word) (ws : List Word) : bytesOf (w :: ws) = le 8 w.val ++ bytesOf ws := List.flatMap_cons ..
@[simp] theorem bytesOf_nil : bytesOf [] = [] := rfl
@[simp] theorem bytesOf_length (ws : List Word) : (bytesOf ws).length = 8 * ws.length := by
  induction ws with
  | nil => rfl
  | cons w ws ih => rw [bytesOf_cons, List.length_append, ih, le_length, List.length_cons]; ring

theorem word_lt (w : Word) : w.val < 256 ^ 8 := w.isLt.trans_eq (by norm_num)

theorem bytesOf_inj : ∀ {ws ws' : List Word}, ws.length = ws'.length → bytesOf ws = bytesOf ws' → ws = ws'
  | [], [], _, _ => rfl
  | w :: ws, w' :: ws', hl, h => by
    rw [bytesOf_cons, bytesOf_cons] at h
    obtain ⟨e, h2⟩ := le_app (word_lt w) (word_lt w') h
    rw [Fin.ext e, bytesOf_inj (by simpa using hl) h2]

theorem bytesOf_app {ws ws' : List Word} {s t : Bytes} (hl : ws.length = ws'.length)
    (h : bytesOf ws ++ s = bytesOf ws' ++ t) : ws = ws' ∧ s = t := by
  obtain ⟨h1, h2⟩ := List.append_inj h (by simp [hl])
  exact ⟨bytesOf_inj hl h1, h2⟩

def pad (label : String) : Bytes := (label.toList.map fun c => Fin.ofNat 256 c.toNat).rightpad 64 0

theorem begun_eq (label : String) (k : Fin 8 → Word) : begun label k = pad label ++ bytesOf (List.ofFn k) := rfl

theorem key_app {k k' : Fin 8 → Word} {s t : Bytes} (h : bytesOf (List.ofFn k) ++ s = bytesOf (List.ofFn k') ++ t) :
    k = k' ∧ s = t := by
  obtain ⟨h1, h2⟩ := bytesOf_app (by simp) h
  exact ⟨List.ofFn_injective h1, h2⟩

theorem slice_val (b : Bytes) : (slice b).val = (b.take (2 ^ 31)).map fun x => (⟨.ofNat _ x.val⟩ : U8) := Slice.from_val ..

theorem slice_inj {b b' : Bytes} (h1 : b.length ≤ 2 ^ 31) (h2 : b'.length ≤ 2 ^ 31) (h : slice b = slice b') : b = b' := by
  have e := congrArg Slice.val h
  rw [slice_val, slice_val, List.take_of_length_le h1, List.take_of_length_le h2] at e
  refine List.map_injective_iff.2 (fun x y hxy => Fin.ext ?_) e
  have := congrArg (fun u : U8 => u.bv.toNat) hxy
  simpa [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] using this

theorem digit_ofDigits : ∀ (l : List ℕ), (∀ x ∈ l, x < 256) → ∀ b, Nat.ofDigits 256 l / 256 ^ b % 256 = l.getD b 0
  | [], _, b => by simp
  | x :: l, h, 0 => by
    have := h x (by simp)
    rw [Nat.ofDigits_cons, pow_zero, Nat.div_one, List.getD_cons_zero]; omega
  | x :: l, h, b + 1 => by
    have := h x (by simp)
    rw [Nat.ofDigits_cons, List.getD_cons_succ, pow_succ', ← Nat.div_div_eq_div_mul,
      show (x + 256 * Nat.ofDigits 256 l) / 256 = Nat.ofDigits 256 l by omega]
    exact digit_ofDigits l (fun y hy => h y (by simp [hy])) b

theorem sum_ofLe (c : Bytes) : ∑ i ∈ Finset.range c.length, (c.getD i 0).val * 256 ^ i = ofLe c := by
  induction c with
  | nil => rfl
  | cons x c ih =>
    rw [List.length_cons, Finset.sum_range_succ', ofLe, List.map_cons, Nat.ofDigits_cons, ← ofLe, ← ih, Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

theorem ofLe_lt (c : Bytes) : ofLe c < 256 ^ c.length := by
  have := Nat.ofDigits_lt_base_pow_length (b := 256) (l := c.map Fin.val) (by norm_num) (by simp)
  simpa [ofLe] using this

theorem chunks_getD : ∀ (i : ℕ) (l : Bytes), 8 * i < l.length →
    (chunks8 l).getD i 0 = leWord ((l.drop (8 * i)).take 8)
  | _, [], h => by simp at h
  | 0, _ :: _, _ => by rw [chunks8, List.getD_cons_zero]; rfl
  | i + 1, x :: l, h => by
    rw [chunks8, List.getD_cons_succ, chunks_getD i _ (by rw [List.length_drop]; omega), List.drop_drop,
      show 8 + 8 * i = 8 * (i + 1) by ring]

theorem wordAt_val (d : Block) {i : ℕ} (hi : i < 8) :
    (wordAt d i).val = ofLe (((bytes d.val).drop (8 * i)).take 8) := by
  have hl : (bytes d.val).length = 64 := by simp [bytes]
  have h0 : (0 : Word) = BitVec.toFin (0 : W) := rfl
  rw [wordAt, wordsOf, h0, List.getD_map, chunks_getD i _ (by omega), leWord, sum_ofLe]
  refine Nat.mod_eq_of_lt ((ofLe_lt _).trans_le ?_)
  exact (Nat.pow_le_pow_right (by norm_num) (List.length_take_le 8 _)).trans (by norm_num)

theorem wordAt_byte (d : Block) {i b : ℕ} (hi : i < 8) (hb : b < 8) :
    (wordAt d i).val / 256 ^ b % 256 = d.val[8 * i + b]!.val := by
  have hl : d.val.length = 64 := by simp
  rw [wordAt_val d hi, ofLe, digit_ofDigits _ (List.forall_mem_map.2 fun x _ => x.isLt), getElem!_pos d.val _ (by omega)]
  simp [bytes, byte, List.getD_eq_getElem?_getD, hb, List.getElem?_eq_getElem (show 8 * i + b < d.val.length by omega)]

theorem word_ext {x y : Word} (h : ∀ b < 8, x.val / 256 ^ b % 256 = y.val / 256 ^ b % 256) : x = y :=
  Fin.ext (le_inj (word_lt x) (word_lt y) (List.map_congr_left fun b hb => Fin.ext (h b (List.mem_range.1 hb))))

end Refine.Aggregate
