import Refine.RimeEarned.Witness.Outside
import Refine.RimeEarned.Proof.Sums
import Refine.RimeEarned.Proof.Lists
import Refine.RimeEarned.Proof.Process
import Refine.RimeEarned.Statement.Fixed
import Fips204.Witness.Check
/-! # Strings of zeros, lists, the matrix of the zero seed, and the way from claims to runs -/
noncomputable section
namespace Refine.RimeEarned.Witness.Keys
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Aeneas.Std.alloc.vec (Vec)
open Rime (ascii xorBytes)
set_option maxRecDepth 100000

/-! ## Strings of zeros -/
@[irreducible] def Z (n : ℕ) : Bytes := List.replicate n 0
@[simp] theorem Z_length (n : ℕ) : (Z n).length = n := by simp [Z]
@[simp] theorem Z_take (n k : ℕ) : (Z n).take k = Z (min k n) := by simp [Z]
@[simp] theorem Z_drop (n k : ℕ) : (Z n).drop k = Z (n - k) := by simp [Z]
@[simp] theorem Z_append (n k : ℕ) : Z n ++ Z k = Z (n + k) := by simp [Z]
theorem Z_eq (n : ℕ) : List.replicate n 0 = Z n := by rw [Z]
theorem first_const (a : Fin 256) (n : ℕ) : first (fun _ => a) n = List.replicate n a := by simp [first]
theorem xor_zero (x : Bytes) {n : ℕ} (h : x.length = n) : xorBytes (Z n) x = x := by
  subst h
  induction x with
  | nil => simp [xorBytes]
  | cons a x ih =>
    rw [List.length_cons, Z, List.replicate_succ, xorBytes, List.zipWith_cons_cons, ← xorBytes, Z_eq, ih]
    simp
theorem flat_zero {α : Type} (l : List α) (n : ℕ) : (l.flatMap fun _ => Z n) = Z (l.length * n) := by
  induction l with
  | nil => simp [Z]
  | cons a l ih => rw [List.flatMap_cons, ih, List.length_cons, Z_append]; congr 1; ring
theorem flat_copies (n k : ℕ) : (List.replicate n (Z k)).flatten = Z (k * n) := by simp [Z, Nat.mul_comm]
theorem part_zero {n i k : ℕ} (x : Bytes) (h : i + k ≤ n) : part (Z n ++ x) i k = Z k := by
  rw [part, List.drop_append_of_le_length (by simp; omega), List.take_append_of_le_length (by simp; omega)]
  simp only [Z_drop, Z_take]; congr 1; omega
theorem part_Z {n i k : ℕ} (h : i + k ≤ n) : part (Z n) i k = Z k := by rw [← List.append_nil (Z n), part_zero _ h]
theorem num_Z (n i k : ℕ) : num (Z n) i k = 0 := by
  rw [num, part, Z_drop, Z_take, Z]; exact number_zeros [] _

/-! ## Lists -/
theorem blame_ok {T : ℕ} {p : ℕ → Prop} (h : ∀ j, 1 ≤ j → j ≤ T → p j) : blame T p = .ok () := by
  rw [blame, List.find?_eq_none.2]
  intro j hj
  rw [List.mem_range'_1] at hj
  simpa using h j hj.1 (by omega)
theorem split_flatten (l : List Bytes) {lens b} (h : l.map List.length = lens) (e : l.flatten = b) : split lens b = some l :=
  decode_some h e fun _ hu e' => List.eq_iff_flatten_eq.2 ⟨e'.trans e.symm, hu.trans h.symm⟩
theorem part_right (a b : Bytes) {n : ℕ} (h : a.length = n) (i k : ℕ) : part (a ++ b) (n + i) k = part b i k := by
  rw [part, ← List.drop_drop, List.drop_left' h, part]
theorem part_left (a b : Bytes) {n : ℕ} (h : a.length = n) : part (a ++ b) 0 n = a := by rw [part, List.drop_zero, List.take_left' h]
theorem part_copy (a : Bytes) {n m i : ℕ} (h : a.length = n) (hi : i < m) : part (List.replicate m a).flatten (n * i) n = a := by
  induction m generalizing i with
  | zero => omega
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons]
    cases i with
    | zero => exact part_left _ _ h
    | succ i => rw [Nat.mul_succ, Nat.add_comm, part_right _ _ h, ih (by omega)]
theorem at_party {α : Type} [Inhabited α] (f : ℕ → α) {T j : ℕ} (h : 1 ≤ j ∧ j ≤ T) : ((List.range' 1 T).map f)[j - 1]! = f j := by
  rw [getElem!_pos _ _ (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range']; congr 1; omega

/-! ## The matrix of the zero seed, and packed images -/
open Fips204.Witness Fips204.Twin in
theorem zero_check : (Fips204.Twin.matrix ml65 (.replicate 32 0) fun _ => true) = true := by decide +kernel
open Fips204.Witness Fips204.Twin in
theorem expands : ∃ A, expandA ml65 real Mldsa.used (Z 32) = some A := by
  obtain ⟨A, e, -⟩ := matrix_spec zero_check
  exact ⟨_, by rw [Z]; exact expandA_keeps _ _ _ (by simp [Bound.Le, bnd, Mldsa.used]) _ e⟩
section
open FixedSet (packQ)
variable {k : ℕ} (t : Vector Rq k)
theorem entries_lt (p : ℕ) : entries t p < q := ZMod.val_lt _
theorem unpacked_packQ {p : ℕ} (hp : p < 256 * k) : unpacked 23 (packQ t) p = entries t p :=
  Sums.unpacked_packed hp fun p => ⟨Int.natCast_nonneg _, by exact_mod_cast (entries_lt t p).trans (by decide)⟩
theorem packQ_length : (packQ t).length = 736 * k := Sums.packed_length 23 k _
theorem repacked : modq (polys k (unpacked 23 (packQ t))) = t := by
  refine Vector.ext fun l hl => Vector.ext fun i hi => ?_
  simp only [modq, toRq, polys, Vector.getElem_map, Vector.getElem_ofFn]
  rw [unpacked_packQ t (by omega), entries, show (256 * l + i) / 256 = l by omega, show (256 * l + i) % 256 = i by omega,
    getElem!_pos t l hl, getElem!_pos _ i hi]
  simp
end

/-! ## From claims to runs -/
theorem ok_of {α β : Type} {P : α → β → Prop} {r : Result (Res α)} {s : Except Why β} {b : β} (h : r ⦃ (Gives P · s) ⦄) (e : s = .ok b) :
    ∃ a, r = ok (.Ok a) ∧ P a b := by
  obtain ⟨y, ey, h⟩ := spec_imp_exists h
  subst e
  cases y with
  | Ok a => exact ⟨a, ey, h⟩
  | Err _ => exact h.elim
theorem same_eq {v w : Vec U8} {b : Bytes} (h : Same v b) (h' : Same w b) : v = w := same_vec h h'
theorem owned_at {v : List (Vec U8)} {l : List Bytes} (h : owned v = l) {a : ℕ} (ha : a < l.length) : Same v[a]! l[a]! := by
  subst h
  rw [Same, getElem!_pos v a (by simpa [owned] using ha), getElem!_pos _ a ha]
  simp [owned]
/-- The vectors that hold short strings. -/
def vecs (l : List Bytes) : Vec (Vec U8) := vecOf (l.map toVec)
theorem vecs_owned {l : List Bytes} (h : l.length ≤ 2 ^ 16) (h' : ∀ b ∈ l, b.length ≤ 2 ^ 31) : owned (vecs l).val = l := by
  rw [vecs, vecOf_val (by simp; omega), owned, List.map_map]
  exact (List.map_congr_left fun b hb => toVec_bytes (big ((h' b hb).trans (by norm_num)))).trans (List.map_id _)
/-- A new process takes up each signer. -/
theorem taken_up [rime_earned.Ext] {x a} (h : IsSigner x a) : ∃ machine label date y y', process.Process.new machine label = ok y ∧
    y.take_up x date = ok (true, y') := by
  obtain ⟨y, e, hy⟩ := spec_imp_exists (process_claims.new (toArray _ []) (toArray _ []))
  obtain ⟨⟨b, y'⟩, e', hb, -⟩ := spec_imp_exists (process_claims.takeUp y _ x a 1#u64 hy h (show 0 < _ by norm_num))
  obtain rfl : b = true := hb
  exact ⟨_, _, _, y, y', e, e'⟩
end Refine.RimeEarned.Witness.Keys
