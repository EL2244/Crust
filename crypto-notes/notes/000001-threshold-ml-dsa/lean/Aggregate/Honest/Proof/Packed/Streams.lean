import Aggregate.Honest.Proof.Packed.Rows
import Aggregate.Honest.Proof.Packed.Sha
import Aggregate.Honest.Statement.Registered

/-! # The streams in numbers are those of the specifications -/

namespace Aggregate.Honest.Packed
open Fips204 Fips204.Pack Aggregate.Honest.Registered
open Fips204.Twin (forceB forceB_eq num num_eq piece piece_eq)
open Common (Bytes)

/-- k at the hash of m, and at the hashes of n inputs from number i on. -/
noncomputable def hashOne (m : Bytes) (k : Bytes → Bool) : Bool := forceB m fun m =>
  Nat.blt m.length 1000 && shaK (m.map BitVec.ofFin) fun y => forceB (y.map BitVec.toFin) k
@[inherit_doc hashOne] noncomputable def hashes (f : ℕ → Bytes) (n : ℕ) : ℕ → (Bytes → Bool) → Bool :=
  n.rec (fun _ k => k []) fun _ ih i k => hashOne (f i) fun y => ih (i + 1) fun r => k (y ++ r)

theorem hashOne_spec {m k} (h : hashOne m k = true) : k (sha512 m) = true := by
  rw [hashOne, forceB_eq, Bool.and_eq_true, Nat.blt_eq] at h
  have l : (m.map (BitVec.ofFin (w := 8))).length < 2 ^ 125 := by rw [List.length_map]; omega
  have := shaK_spec l h.2
  rwa [forceB_eq, ← dif_pos (t := fun h => (Standards.Fips180.SHA512.bytes _ h).toList.map BitVec.toFin) (e := fun _ => []) l] at this
theorem hashes_spec {f} : ∀ {n i k}, hashes f n i k = true → k ((List.range' i n).flatMap fun j => sha512 (f j)) = true
  | 0, _, _, h => h
  | n + 1, i, k, h => hashes_spec (n := n) (k := fun r => k (sha512 (f i) ++ r))
      (hashOne_spec (k := fun y => hashes f n (i + 1) fun r => k (y ++ r)) h)

/-- Number a of a stream holds the 24 blocks from 24 a on. -/
noncomputable def blocksK (s : String) (address : Bytes) (parts : List ℕ) (a : ℕ) : Bool :=
  forceB address fun address => forceB (label s) fun l => now a false fun a =>
    hashes (fun j => l ++ integerToBytes (24 * a + j) 4 ++ integerToBytes (address.length / 8) 4 ++ address) 24 0 fun y => parts.getD a 0 == num y

theorem leNat_eq : ∀ l : Bytes, Value.leNat l = number l
  | [] => rfl
  | b :: l => by rw [Value.leNat, leNat_eq l, ← num_eq, ← num_eq]; rfl
theorem get_blocks {f : ℕ → Bytes} (hf : ∀ j, (f j).length = 64) : ∀ m, ((List.range m).flatMap f).length = 64 * m ∧
    ∀ i < 64 * m, ((List.range m).flatMap f).getD i 0 = (f (i / 64)).getD (i % 64) 0
  | 0 => ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | m + 1 => by
    obtain ⟨l, g⟩ := get_blocks hf m
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨by rw [List.length_append, l, hf]; ring, fun i hi => ?_⟩
    by_cases c : i < 64 * m
    · rw [List.getD_append _ _ _ _ (by omega), g i c]
    · rw [List.getD_append_right _ _ _ _ (by omega), l, show i / 64 = m by omega, show i - 64 * m = i % 64 by omega]

theorem stream_eq {s address parts n m} (ha : address.length ≤ 64) (hn : n ≤ 256 * m) (h : ∀ a < m, blocksK s address parts a = true) :
    Packed.stream n parts = Registered.stream s n address := funext fun i => Fin.ext <| by
  have e := h (i / 256) (by omega)
  simp only [blocksK, forceB_eq, now_eq] at e
  replace e := hashes_spec e
  rw [beq_iff_eq, num_eq, ← List.range_eq_range'] at e
  obtain ⟨l, g⟩ := get_blocks (f := fun j => block s address (24 * (i / 256) + j)) (fun j => by
    rw [Registered.block, sha512, dif_pos (by simp [label, integerToBytes]; omega)]; simp) 24
  have p : part ((List.range 24).flatMap fun j => block s address (24 * (i / 256) + j)) (6 * (i % 256)) 6 =
      (List.range 6).map fun k => (block s address ((6 * i + k) / 64)).getD ((6 * i + k) % 64) 0 := by
    refine List.ext_getElem (by simp only [part, List.length_take, List.length_drop, l, List.length_map, List.length_range]; omega) fun k h1 h2 => ?_
    have hk : k < 6 := by simpa using h2
    simp only [part, List.getElem_take, List.getElem_drop, List.getElem_map, List.getElem_range]
    rw [← List.getD_eq_getElem _ 0, g _ (by omega), show 24 * (i / 256) + (6 * (i % 256) + k) / 64 = (6 * i + k) / 64 by omega,
      show (6 * (i % 256) + k) % 64 = (6 * i + k) % 64 by omega]
  rw [Registered.stream, Fin.val_ofNat, ← p, leNat_eq, ← piece_eq, piece, Nat.shiftRight_eq, Nat.shiftRight_eq_div_pow,
    show 8 * (6 * (i.val % 256)) = 48 * (i.val % 256) by ring, show 256 ^ 6 = 2 ^ 48 by norm_num, Nat.mod_mod]
  show draw parts i = _
  rw [draw, now_eq, e, dig_eq]
  rfl

/-- The test at number i mod m of stream i / m, for keys and for slots. -/
noncomputable def keyedK (s : String) (m : ℕ) (keys : List (Bytes × List ℕ)) (i : ℕ) : Bool :=
  Twin.hash (keys.getD (i / m) ([], [])).1 8 fun a => blocksK s a (keys.getD (i / m) ([], [])).2 (i % m)
@[inherit_doc keyedK] noncomputable def slotsK (S : List (List ℕ)) (i : ℕ) : Bool :=
  hashOne (label "aggregate/any-salt" ++ integerToBytes 0 8) fun y =>
    blocksK "aggregate/any-pair" (y.take 56 ++ integerToBytes (16 + i / 34) 8) (S.getD (i / 34) []) (i % 34)

theorem keyed_eq {s n m} {keys : List (Bytes × List ℕ)} (hn : n ≤ 256 * m) (h : Span (keyedK s m keys) 0 (keys.length * m)) :
    (keys.map fun k => (k.1, Packed.stream n k.2)) = streams s n (keys.map Prod.fst) := by
  rw [streams, List.map_map]
  refine List.map_congr_left fun k hk => congrArg _ (stream_eq (by simp [Xof.h]) hn fun a ha => ?_)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hk
  have := h (m * j + a) (Nat.zero_le _) (by nlinarith)
  rwa [keyedK, Twin.hash_eq, Nat.mul_add_div (by omega), Nat.div_eq_of_lt ha, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt ha,
    List.getD_eq_getElem _ _ hj] at this
theorem slots_eq {S : List (List ℕ)} (h : Span (slotsK S) 0 1632) : ((List.range 48).map fun j => Packed.stream 8600 (S.getD j [])) = slots :=
  List.map_congr_left fun j hj => stream_eq (m := 34) (by simp [salt0, integerToBytes]) (by norm_num) fun a ha => by
    have := hashOne_spec (h (34 * j + a) (Nat.zero_le _) (by have := List.mem_range.1 hj; omega))
    rwa [show (34 * j + a) / 34 = j by omega, show (34 * j + a) % 34 = a by omega] at this

end Aggregate.Honest.Packed
