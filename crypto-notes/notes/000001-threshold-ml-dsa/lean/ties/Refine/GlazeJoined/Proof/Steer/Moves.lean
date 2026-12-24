import Refine.GlazeJoined.Proof.Steer.Hashes
import Refine.GlazeJoined.Proof.Steer.Nearest
/-! # The moves, and the bytes that they change -/
noncomputable section
namespace Refine.GlazeJoined.Steers
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical ControlFlow Finset
open Common (Bytes Fq q modpm)
open Fips204 (R Rq real decompose w1Encode)
open Mldsa (par ri rq vi used Red AllRed AllUnder IsMatrix ballLoop Poly intProduct read_spec set_get Gives Took)
open Glaze (Vec Ints Small ip setOf cellsOf Q_val N_val)
open Glaze.Steering (Key File FileIs grid sign turn product centring centredScore near commitment challenge Admits keyOf spreadOf)
open Glaze.Steer (lay Has u32 i64 k_le FirstIs slice_read rows_spec clone_array)
open Glaze.Ans (q_eq get_set)
open Glaze.Comb (vec_read format_set)

theorem drop_chunks {α β : Type} (g : α → List β) (c : ℕ) (h : ∀ x, (g x).length = c) (l : List α) (n : ℕ) : (l.flatMap g).drop (c * n) = (l.drop n).flatMap g := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    cases l with
    | nil => simp
    | cons a l => rw [List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (h a), ih, List.drop_succ_cons]
theorem pack_four (w : R) (h : ∀ i < 256, w[i]!.toNat < 16) :
    Fips204.simpleBitPack w 15 = (List.range 128).map fun t => .ofNat 256 (w[2 * t]!.toNat + 16 * w[2 * t + 1]!.toNat) := by
  have key : ∀ a < 16, ∀ b < 16, Fips204.bitsToInteger (Fips204.integerToBits a 4 ++ Fips204.integerToBits b 4) = a + 16 * b := by decide +kernel
  have len (x : ℤ) : (Fips204.integerToBits x.toNat 4).length = 4 := by simp [Fips204.integerToBits]
  have tot : (w.toList.flatMap fun x => Fips204.integerToBits x.toNat 4).length = 1024 := by
    rw [List.length_flatMap, List.map_congr_left fun x _ => len x, List.map_const', List.sum_replicate, Vector.length_toList]; rfl
  rw [Fips204.simpleBitPack, show Fips204.bitlen 15 = 4 by decide, Fips204.bitsToBytes, tot]
  refine List.map_congr_left fun t ht => ?_
  have ht : t < 128 := List.mem_range.1 ht
  rw [Fips204.part, show 8 * t = 4 * (2 * t) by omega, drop_chunks _ 4 len, List.drop_eq_getElem_cons (by simp; omega), List.drop_eq_getElem_cons (by simp; omega),
    List.flatMap_cons, List.flatMap_cons, ← List.append_assoc, List.take_left' (by simp [len]), Vector.getElem_toList, Vector.getElem_toList,
    ← getElem!_pos w _, ← getElem!_pos w _, key _ (h _ (by omega)) _ (h _ (by omega))]
theorem flat_rows {α β : Type} [Inhabited α] (g : α → ℕ → β) (l : List α) :
    (l.flatMap fun w => (List.range 128).map (g w)) = (List.range (128 * l.length)).map fun j => g l[j / 128]! (j % 128) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [List.flatMap_append, ih, List.length_append, List.length_singleton, Nat.mul_succ, List.range_add, List.map_append, List.map_map, List.flatMap_singleton]
    congr 1 <;> refine List.map_congr_left fun j hj => ?_ <;> have := List.mem_range.1 hj
    · rw [Glaze.Steer.Tab.snoc_get, if_neg (by omega)]
    · rw [Function.comp, Glaze.Steer.Tab.snoc_get, if_pos (by omega), show (128 * l.length + j) % 128 = j by omega]
/-- Byte j of the encoding of w1. -/
def pairs (h : ℕ → ℕ → ℤ) (j : ℕ) : ℕ := (h (j / 128) (2 * (j % 128))).toNat + 16 * (h (j / 128) (2 * (j % 128) + 1)).toNat
theorem encode_eq (f : glaze.params.Format) (h : ℕ → ℕ → ℤ) (hh : ∀ k i, h k i < 16) :
    w1Encode (par (setOf f)) (.ofFn fun k => .ofFn fun i => h k i) = (List.range (128 * (par (setOf f)).k)).map fun j => .ofNat 256 (pairs h j) := by
  have g : (q - 1) / (2 * (par (setOf f)).gamma2) - 1 = 15 := by cases f <;> decide
  rw [w1Encode, g, List.flatMap_congr (fun w hw => pack_four w fun i hi => ?_), flat_rows fun (w : R) t => Fin.ofNat 256 (w[2 * t]!.toNat + 16 * w[2 * t + 1]!.toNat),
    Vector.length_toList]
  · refine List.map_congr_left fun j hj => ?_
    have := List.mem_range.1 hj
    rw [getElem!_pos _ (j / 128) (by simp; omega), Vector.getElem_toList, Vector.getElem_ofFn, getElem!_pos _ _ (by omega), getElem!_pos _ _ (by omega),
      Vector.getElem_ofFn, Vector.getElem_ofFn, pairs]
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
    rw [Vector.getElem_toList, Vector.getElem_ofFn, getElem!_pos (Vector.ofFn _) i hi, Vector.getElem_ofFn]
    have := hh k i
    dsimp only; omega

variable (lo : ℕ → ℕ → ℤ) (L : List ℕ) (ch : ℕ)
/-- The moves below m. -/
def moveTo (m k i : ℕ) : ℤ := if ∃ n < m, ch.testBit n ∧ place L[n]! = (k, i) then (if 0 ≤ lo k i then 1 else -1) else 0
theorem moveTo_succ (m k i : ℕ) : moveTo lo L ch (m + 1) k i =
    if ch.testBit m ∧ place L[m]! = (k, i) then (if 0 ≤ lo k i then 1 else -1) else moveTo lo L ch m k i := by
  unfold moveTo
  by_cases d : ch.testBit m ∧ place L[m]! = (k, i)
  · rw [if_pos d, if_pos ⟨m, by omega, d⟩]
  · rw [if_neg d]
    exact if_congr ⟨fun ⟨n, a, b⟩ => ⟨n, lt_of_le_of_ne (by omega) fun e => d (e ▸ b), b⟩, fun ⟨n, a, b⟩ => ⟨n, by omega, b⟩⟩ rfl rfl
theorem moveTo_fresh (h : L.Nodup) {m k i : ℕ} (hm : m < L.length) (e : place L[m]! = (k, i)) : moveTo lo L ch m k i = 0 :=
  if_neg fun ⟨n, a, _, b⟩ => by
    have := place_inj (b.trans e.symm)
    rw [getElem!_pos L n (by omega), getElem!_pos L m hm, h.getElem_inj_iff] at this
    omega
theorem move_eq {S : Key} (h : near S lo 10 = L.map place) (hl : L.length = 10) : move S lo ch = moveTo lo L ch 10 := by
  funext k i
  unfold move moveTo
  refine @if_congr _ _ _ (_) (_) _ _ _ _ (exists_congr fun n => and_congr_right fun hn => ?_) rfl rfl
  rw [h, getElem!_pos _ n (by simp; omega), List.getElem_map, getElem!_pos L n (by omega)]
variable (hi : ℕ → ℕ → ℤ)
/-- The high part after move n, and the change of its byte. -/
def target (n : ℕ) : ℕ := ((hi (L[n]! / 256) (L[n]! % 256) + if 0 ≤ lo (L[n]! / 256) (L[n]! % 256) then 1 else -1) % 16).toNat
def change (n : ℕ) : ℕ := ((hi (L[n]! / 256) (L[n]! % 256)).toNat ^^^ target lo L hi n) * 16 ^ (L[n]! % 2)
theorem pairs_moved (h : L.Nodup) (hh : ∀ k i, 0 ≤ hi k i ∧ hi k i < 16) (j m : ℕ) (hm : m ≤ L.length) :
    pairs hi j ^^^ mask (fun n => 64 + L[n]! / 2) (change lo L hi) ch (64 + j) m = pairs (fun k i => (hi k i + moveTo lo L ch m k i) % 16) j := by
  have k0 : ∀ a < 16, ∀ b < 16, ∀ t < 16, (a + 16 * b) ^^^ (a ^^^ t) * 16 ^ 0 = t + 16 * b ∧ (b + 16 * a) ^^^ (a ^^^ t) * 16 ^ 1 = b + 16 * t := by decide +kernel
  have nat (v : ℤ) : (v % 16).toNat < 16 := by omega
  induction m with
  | zero =>
    have z (k i) : (hi k i + moveTo lo L ch 0 k i) % 16 = hi k i := by have := hh k i; rw [moveTo, if_neg (by simp)]; omega
    simp only [z, mask, Nat.xor_zero]
  | succ m ih =>
    rw [mask, ← Nat.xor_assoc, ih (by omega)]
    simp only [pairs, moveTo_succ]
    split
    · rename_i c
      obtain ⟨c1, c2⟩ := c
      have same (k i) : ((hi k i + 0) % 16).toNat = (hi k i).toNat := by have := hh k i; omega
      have lt := hh (L[m]! / 256) (L[m]! % 256)
      obtain d | d : L[m]! % 2 = 0 ∨ L[m]! % 2 = 1 := by omega
      · have e : place L[m]! = (j / 128, 2 * (j % 128)) := by simp only [place, Prod.mk.injEq]; omega
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        rw [if_pos ⟨c1, e⟩, if_neg (show ¬ (_ ∧ place L[m]! = _) by rw [e]; simp), moveTo_fresh lo L ch h hm e, same, change, target, d, e1, e2, (k0 _ (by rw [← e1, ← e2]; omega) _ (nat _) _ (nat _)).1]
      · have e : place L[m]! = (j / 128, 2 * (j % 128) + 1) := by simp only [place, Prod.mk.injEq]; omega
        obtain ⟨e1, e2⟩ := Prod.mk.inj e
        rw [if_neg (show ¬ (_ ∧ place L[m]! = _) by rw [e]; simp), if_pos ⟨c1, e⟩, moveTo_fresh lo L ch h hm e, same, change, target, d, e1, e2, (k0 _ (by rw [← e1, ← e2]; omega) _ (nat _) _ (nat _)).2]
    · rename_i c
      rw [Nat.xor_zero, if_neg fun d => c ⟨d.1, by have := d.2; simp only [place, Prod.mk.injEq] at this; omega⟩,
        if_neg fun d => c ⟨d.1, by have := d.2; simp only [place, Prod.mk.injEq] at this; omega⟩]
theorem flipped_eq (f : glaze.params.Format) (h : L.Nodup) (hl : L.length = 10) (hh : ∀ k i, 0 ≤ hi k i ∧ hi k i < 16) (mu : Bytes) (hmu : mu.length = 64)
    (inp : ℕ → ℕ) (h1 : ∀ j (hj : j < 64), inp j = mu[j].val) (h2 : ∀ j < 128 * (par (setOf f)).k, inp (64 + j) = pairs hi j) :
    flipped (fun n => 64 + L[n]! / 2) (change lo L hi) inp ch (64 + 128 * (par (setOf f)).k) =
      mu ++ w1Encode (par (setOf f)) (.ofFn fun k => .ofFn fun i => (hi k i + moveTo lo L ch 10 k i) % 16) := by
  have zero (j) (hj : j < 64) (m) : mask (fun n => 64 + L[n]! / 2) (change lo L hi) ch j m = 0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [mask, ih, if_neg (by omega)]; rfl
  rw [flipped, List.range_add, List.map_append, List.map_map, encode_eq f (fun k i => (hi k i + moveTo lo L ch 10 k i) % 16) fun _ _ => by omega]
  congr 1
  · refine List.ext_getElem (by simp [hmu]) fun j j1 j2 => ?_
    have hj : j < 64 := hmu ▸ j2
    rw [List.getElem_map, List.getElem_range, zero j hj, h1 j hj, Nat.xor_zero, Fin.ofNat_val_eq_self]
  · exact List.map_congr_left fun j hj => by rw [Function.comp, h2 j (List.mem_range.1 hj), pairs_moved lo L ch hi h hh j 10 hl.ge]

end Refine.GlazeJoined.Steers
