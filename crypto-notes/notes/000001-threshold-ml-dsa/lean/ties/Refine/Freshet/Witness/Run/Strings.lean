import Refine.Freshet.Proof.Base
import Refine.Nilas.Statement.Bodies
import Refine.RangeKeys.Statement
import Fips204.Witness.Check
/-! # Strings and hashes on natural numbers, which the kernel runs fast -/
noncomputable section
namespace Refine.Freshet.Run
open Common Rust Spec Fips204.Keccak
open Fips204.Twin hiding cut first
open Refine.Nilas (label first)
open Refine.RangeKeys (candidate)
open Refine.RangeKeys.Spec (cut)

theorem le_number (x : Bytes) : le x.length (number x) = x :=
  Fips204.eq_of_number (le_length ..) ((number_le ..).trans (Nat.mod_eq_of_lt (number_lt x)))
theorem cut_le (x : Bytes) {a n : ℕ} (h : a + n ≤ x.length) : cut x a n = le n (piece (number x) a n) := by
  have e : piece (number x) a n = number (cut x a n) := piece_eq x a n
  have l : (cut x a n).length = n := by simp [cut]; omega
  rw [e]; conv_rhs => rw [← l]
  rw [l]; exact (l ▸ le_number (cut x a n)).symm
theorem cut_zero (x : Bytes) (n : ℕ) : cut x 0 n = x.take n := by rw [cut, List.drop_zero]
theorem cut_add (x : Bytes) (a m n : ℕ) : cut x a (m + n) = cut x a m ++ cut x (a + m) n := by
  simp only [cut, List.take_add, List.drop_drop]
theorem cut_cut (x : Bytes) (a : ℕ) {n b m : ℕ} (h : b + m ≤ n) : cut (cut x a n) b m = cut x (a + b) m := by
  simp only [cut, List.drop_take, List.take_take, List.drop_drop]; rw [min_eq_left (by omega)]
theorem le_add (a b N : ℕ) : le (b + a) N = le b N ++ le a (N / 256 ^ b) := by
  simp only [le, List.range_add, List.map_append, List.map_map, Function.comp_def, pow_add, Nat.div_div_eq_div_mul]
theorem le_mod (b N : ℕ) : le b (N % 256 ^ b) = le b N :=
  Fips204.eq_of_number (by simp) ((number_le ..).trans ((Nat.mod_mod ..).trans (number_le ..).symm))
theorem le_eq {n A B : ℕ} (h : Nat.beq (A % 256 ^ n) (B % 256 ^ n) = true) : le n A = le n B := by
  rw [← le_mod, Nat.eq_of_beq_eq_true h, le_mod]
/-- The number of the 2^k bytes that N shows, high end first. -/
def turn (k : ℕ) : ℕ → ℕ := k.rec (fun N => Nat.mod N 256) fun k r N => now (Nat.mul 8 (Nat.pow 2 k)) fun w =>
  now (Nat.shiftRight N w) fun a => now (Nat.mod N (Nat.pow 2 w)) fun b => Nat.add (r a) (Nat.shiftLeft (r b) w)
theorem turn_eq (k N : ℕ) : turn k N = number (be (2 ^ k) N) := by
  induction k generalizing N with
  | zero => simp [turn, be, le, number]; rfl
  | succ k ih =>
    have e : turn (k + 1) N = now (8 * 2 ^ k) fun w => now (N >>> w) fun a => now (N % 2 ^ w) fun b => turn k a + turn k b <<< w := rfl
    have app (x y : Bytes) : number (x ++ y) = number x + 256 ^ x.length * number y := Fips204.Pack.number_append x y
    rw [e, now_eq, now_eq, now_eq, ih, ih, pow_succ, mul_two, be, be, be, le_add, List.reverse_append, app,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, ← Fips204.Pack.pow256, le_mod, List.length_reverse, le_length, mul_comm]
def turned (k n N : ℕ) : ℕ := turn k (Nat.shiftLeft N (8 * (2 ^ k - n)))
theorem turned_eq {k n : ℕ} (h : n ≤ 2 ^ k) (N : ℕ) : number (be n N) = turned k n N := by
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le' h
  have app (x y : Bytes) : number (x ++ y) = number x + 256 ^ x.length * number y := Fips204.Pack.number_append x y
  have z : number (le d 0).reverse = 0 := by simp [le, number]
  rw [turned, turn_eq, e, Nat.add_sub_cancel, be, be, le_add, List.reverse_append, app, Nat.shiftLeft_eq', Nat.shiftLeft_eq,
    ← Fips204.Pack.pow256, Nat.mul_div_cancel _ (by positivity), ← le_mod d, Nat.mul_mod_left, z, mul_zero, add_zero]

/-! ## Hashes -/

/-- The oracles are the functions of the standards. -/
structure Real (O : Oracles) : Prop where
  real : Refine.Nilas.IsReal O.toRange.toOracles
  values : ∀ l x k, O.values l x 0 k = (candidate (cshake256 l x) 0 (Nat.nth (candidate (cshake256 l x) 0 · < q) k) : ℕ)
/-- The stream under a label holds n values below q. -/
def Plenty (lab : String) (x : Bytes) (n : ℕ) : Prop := ∃ m, n ≤ Nat.count (candidate (cshake256 (label lab) x) 0 · < q) m
/-- The shares of the most trusted voters give σ at the first try, and the streams of their pads hold enough values. -/
def FirstTry [Lock] (O : Oracles) (s : Setting) (x : Shares) (T : Table) (o : Opened) (order : List ℕ) (σ : Bytes) : Prop :=
  let y := { x with tally := x.tally.open O s order }; let P := y.ranked O s order; let J := P.take (s.degree + 1)
  o.dig = x.dig ∧ o.tab = T.tab ∧ y.tally.opened ≠ [] ∧ P.length ≠ x.spent ∧
    (∀ i ∈ J, Plenty "freshet/pad" (x.dig ++ le 1 i ++ enc (valueAt y.tally.opened i)) s.width) ∧
    ∃ ch, o.challenge O T = .ok ch ∧ ∀ coins, (J.foldl (Shares.uncover O s) y).sign ⟨T, o.salt, ch, coins⟩ P = some σ
variable {O : Oracles}

def leftN (x : ℕ) : Bytes := let d := if x = 0 then [0] else (Nat.digits 256 x).reverse; (d.length :: d).map (.ofNat 256)
/-- What cSHAKE256 puts before its input, in a form that the kernel runs fast. -/
def headOf (lab : String) : Bytes :=
  let z := leftN 136 ++ (leftN 0 ++ (leftN (8 * (label lab).length) ++ label lab)); z ++ .replicate ((136 - z.length % 136) % 136) 0
theorem headOf_eq (lab : String) : bytepad (encodeString [] ++ encodeString (label lab)) 136 = headOf lab := by
  rewrite [bytepad_form, encodeString_form, encodeString_form, List.append_nil, leftEncode_fun]; rfl
/-- The first m blocks of cSHAKE256 under a label. -/
def gN (lab : String) (x : Bytes) (m : ℕ) : ℕ := stream 136 4 (headOf lab ++ x) m
theorem g_byte {lab : String} (h : label lab ≠ []) (x : Bytes) {m i : ℕ} (hi : i < 136 * m) :
    (cshake256 (label lab) x i).val = gN lab x m / 256 ^ i % 256 := by
  rw [cshake256, cshake256N, if_neg fun c => h c.2, headOf_eq]
  exact sponge_eq 136 (by omega) 4 (by decide) _ m i hi
def gB (lab : String) (x : Bytes) (n : ℕ) : Bytes := now (gN lab x 1) (le n)
theorem bytesG_eq (hO : Real O) (lab : String) (x : Bytes) (n : ℕ) (h : label lab ≠ [] := by decide) (hn : n ≤ 136 := by omega) :
    bytesG O lab x n = gB lab x n := by
  rw [gB, now_eq, bytesG, hO.real.g]
  refine List.ext_getElem (by simp [first]) fun i h1 _ => Fin.ext ?_
  have hi : i < n := by simpa [first] using h1
  simp only [first, le, List.getElem_ofFn, List.getElem_map, List.getElem_range]
  exact g_byte h x (by omega)
/-- The first block, from the number and the length of a long input. -/
def gLong (lab : String) (S n : ℕ) : ℕ := forceB (headOf lab) fun h => now (num h + 256 ^ len h * S) fun S => now (len h + n) fun n =>
  soakN 136 (n / 136 + 1) (S + 256 ^ n * (4 + 128 * 256 ^ (136 - n % 136 - 1))) 0
theorem gLong_eq (lab : String) (x : Bytes) : gN lab x 1 = gLong lab (number x) x.length := by
  rw [gN, gLong, stream, forceB_eq, now_eq, now_eq, now_eq, now_eq, now_eq, num_eq, num_eq, len_eq, len_eq,
    Fips204.Pack.number_append, List.length_append]
  rfl

theorem filter_range (p : ℕ → Prop) [DecidablePred p] (m : ℕ) :
    (List.range m).filter p = (List.range (Nat.count p m)).map (Nat.nth p) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.filter_append, ih, Nat.count_succ]
    by_cases h : p m <;> simp [h, List.range_succ, Nat.nth_count]
/-- The values below q among the first m candidates in b blocks, at 24 bits each. -/
def gV (lab : String) (x : Bytes) (b m : ℕ) : ℕ := now (gN lab x b) (keep m)
def holds (n K : ℕ) : Bool := Nat.blt 0 (Nat.shiftRight K (24 * (n - 1)))
theorem valsG_eq (hO : Real O) {lab : String} {x : Bytes} {b m n : ℕ} (f : holds n (gV lab x b m) = true)
    (h : label lab ≠ [] := by decide) (hm : 3 * m ≤ 136 * b := by omega) :
    Plenty lab x n ∧ valsG O lab x 0 n = (List.range n).map fun j => (dig 24 (gV lab x b m) j : Fq) := by
  generalize hc : candidate (cshake256 (label lab) x) 0 = c
  have e : gV lab x b m = packL ((List.range (Nat.count (c · < q) m)).map fun k => c (Nat.nth (c · < q) k)) := by
    rw [gV, now_eq, keep_eq, List.map_congr_left (g := c) fun j hj => ?_, List.filter_map]
    · exact congrArg packL ((congrArg _ (filter_range (c · < q) m)).trans List.map_map)
    have := List.mem_range.1 hj
    rw [← hc, candidate, g_byte h x (m := b) (by omega), g_byte h x (m := b) (by omega), g_byte h x (m := b) (by omega), dig_eq,
      zero_add, pow_add, pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, Fips204.Pack.pow256,
      show 8 * (3 * j) = 24 * j by omega]
    generalize gN lab x b / 2 ^ (24 * j) = y
    show y % 2 ^ 24 % 8388608 = _
    omega
  obtain ⟨u, v⟩ := packL_spec ((List.range (Nat.count (c · < q) m)).map fun k => c (Nat.nth (c · < q) k)) fun a ha => by
    obtain ⟨k, -, rfl⟩ := List.mem_map.1 ha
    rw [← hc, candidate]; omega
  rw [← e] at u v
  have l : n ≤ Nat.count (c · < q) m := by
    have a : 0 < gV lab x b m >>> (24 * (n - 1)) := Nat.blt_eq.mp f
    rw [Nat.shiftRight_eq_div_pow, Nat.div_pos_iff] at a
    have := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).1 (a.2.trans_lt u)
    rw [List.length_map, List.length_range] at this; omega
  refine ⟨⟨m, hc ▸ l⟩, List.map_congr_left fun j hj => ?_⟩
  have := List.mem_range.1 hj
  rw [hO.values, hc, v, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range]
theorem take_h (hO : Real O) (x : Bytes) (n : ℕ) (hn : n ≤ 256 := by omega) : take n (O.h x) = Fips204.real.h x n := by
  rw [show O.h x = Fips204.real.out x from funext (hO.real.h x)]; exact Fips204.take_out x hn

end Refine.Freshet.Run
