import Refine.RimeEarned.Witness.Keys.Fixed.Toy
/-! # The public side of the run at the toy functions -/
noncomputable section
namespace Refine.RimeEarned.Witness.Keys.Fixed
open Classical Rust Fips204 Finset FixedSet
open RimeCapped (num split boxLen unpacked entries)
open Rime (ascii xorBytes)
set_option maxRecDepth 100000

def all {α : Type} (f : ℕ → α) : List α := (List.range' 1 9).map f
@[simp] theorem all_length {α : Type} (f : ℕ → α) : (all f).length = 9 := by simp [all]
theorem all_at {α : Type} [Inhabited α] (f : ℕ → α) {j : ℕ} (h : 1 ≤ j) (h' : j ≤ 9) : (all f)[j - 1]! = f j := at_party f ⟨h, h'⟩
theorem all_congr {α : Type} {f g : ℕ → α} (h : ∀ j, 1 ≤ j → j ≤ 9 → f j = g j) : all f = all g :=
  List.map_congr_left fun j hj => by rw [List.mem_range'_1] at hj; exact h j hj.1 (by omega)
def desc : Bytes := [1, 21, 9, 9, 0, 1] ++ Z 64 ++ (all key).flatten
def D : Description := ⟨desc, one, all key⟩
@[simp] theorem D_row : D.ρ = one := rfl
@[simp] theorem D_pid : D.pid toy = Z 64 := by simp [Description.pid]
theorem keys_facts : (all key).Nodup ∧ desc.length = 23398 ∧ ∀ i ∈ List.range' 1 9, key i ∈ all key ∧ (all key).idxOf (key i) + 1 = i := by
  rw [desc, Z]; decide +kernel
theorem head_facts : num desc 0 1 = 1 ∧ num desc 1 1 = 21 ∧ num desc 2 1 = 9 ∧ num desc 3 1 = 9 ∧ num desc 4 1 = 0 ∧ num desc 5 1 = 1 ∧
    part desc 6 64 = Z 64 ∧ ((List.range 9).map fun j => part desc (70 + 0 + 2592 * j) 2592) = all key := by
  rw [desc, Z]; decide +kernel
theorem described : describe toy desc = .ok D := by
  obtain ⟨h₀, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := head_facts
  rw [describe, need_pos (by rw [keys_facts.2.1]; decide), h₅, show Row.find 1 = some one from rfl]
  simp only [must_some, bind, Except.bind, h₄, one_T, h₇]
  rw [need_pos ⟨rfl, h₀, h₁, h₂, h₃⟩, need_pos (p := _ = one.digest toy) (h₆.trans (H_zero ..).symm),
    need_pos (p := _ = 70 + 0 + 2592 * 9) keys_facts.2.1, need_pos keys_facts.1]
  rfl
theorem party {i : ℕ} (h : 1 ≤ i) (h' : i ≤ 9) : D.partyOf toy (seed i) = .ok i := by
  have m : i ∈ List.range' 1 9 := by rw [List.mem_range'_1]; omega
  have k := keys_facts.2.2 i m
  rw [Description.partyOf, identityKey_seed m]
  show (need (key i ∈ all key) .fault >>= fun _ => pure ((all key).idxOf (key i) + 1)) = _
  rw [need_pos k.1, k.2]; rfl

variable (t : Vector Rq 6)
/-- The entries of the rounds, with the image t in round 3. -/
def entry : ℕ → ℕ → Bytes
  | 1, j => Z (96 + 64 * (9 - j)) | 2, _ => Z 1600 | 3, j => Z (64 * (2 * (9 - j) + 1) + 64) ++ packQ t | _, _ => Z 48
def listed (k j : ℕ) : Bytes := if k = 2 then Z 6227 else entry t k j
def pub : Bytes := Z 2976 ++ (all fun _ => packQ t).flatten
def board (k : ℕ) : Board :=
  ⟨D, k, List.replicate k (Z 64), (List.range' 1 (k - 1)).map fun r => all (entry t r), Z 32, Z 64, if k = 5 then pub t else []⟩
@[simp] theorem board_d (k : ℕ) : (board t k).d = D := rfl
@[simp] theorem board_round (k : ℕ) : (board t k).round = k := rfl
theorem board_start : Board.start toy D = board t 1 := by simp only [Board.start, D_pid, Z_eq, board]; rfl
theorem listed_length {k j : ℕ} (hk : 1 ≤ k ∧ k ≤ 4) : (listed t k j).length = (board t k).listedLen j := by
  obtain rfl | rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  all_goals simp [listed, entry, Board.listedLen, Board.entryLen, packQ_length]
  omega
theorem listed_take {k j : ℕ} (hk : 1 ≤ k ∧ k ≤ 4) : (listed t k j).take ((board t k).entryLen j) = entry t k j := by
  by_cases c : k = 2
  · subst c; simp [listed, entry, Board.entryLen]
  · have := listed_length t (j := j) hk
    rw [Board.listedLen, board_round, if_neg c, Nat.add_zero] at this
    rw [← this, List.take_length, listed, if_neg c]
theorem quiet_ok {T : ℕ} {p : ℕ → Prop} (h : ∀ j, 1 ≤ j → j ≤ T → p j) : quiet T p = .ok () :=
  need_pos fun j hj => have := List.mem_range'_1.1 hj; h j this.1 (by omega)
theorem tested {k : ℕ} (hk : 1 ≤ k ∧ k ≤ 4) (e s : ℕ → Bytes) (he : ∀ j, 1 ≤ j → j ≤ 9 → e j = entry t k j) :
    (board t k).test toy e s = .ok (if k + 1 = 5 then pub t else []) := by
  obtain rfl | rfl | rfl | rfl : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  · simp only [Board.test, Board.Fits, board_round, board_d, D_row, one_T]
    rw [quiet_ok]; · rfl
    intro j a b l hl
    rw [mem_Ioc] at hl
    rw [he j a b, entry, ← List.append_nil (Z _), part_zero _ (by omega), Board.dealDigest, HR_zero]
  · simp only [Board.test, Board.Fits, board_round, board_d, D_row, one_T]
    rw [quiet_ok fun _ _ _ => signed_toy .., blame_ok (p := fun j => toy.valid _ = true) fun _ _ _ => rfl, blame_ok]; · rfl
    intro j a b
    rw [Board.coinDigest, HR_zero]
    show part (all (entry t 1))[j - 1]! 32 64 = _
    rw [all_at _ a b, entry, ← List.append_nil (Z _), part_zero _ (by omega)]
  · simp only [Board.test, Board.Fits, board_round]
    rw [quiet_ok fun _ _ _ => trivial]; rfl
  · have e3 (j) (a : 1 ≤ j) (b : j ≤ 9) : (board t 4).entry 3 j = entry t 3 j := all_at (entry t 3) a b
    have o (j) (a : 1 ≤ j) (b : j ≤ 9) : xorBytes ((board t 4).imagePad toy j (e j)) (((board t 4).entry 3 j).drop (64 * (2 * (9 - j) + 1))) =
        Z 64 ++ packQ t := by
      rw [e3 j a b, entry, List.drop_append_of_le_length (by simp), Z_drop, Nat.add_sub_cancel_left, Board.imagePad, HR_zero,
        xor_zero _ (by simp [packQ_length])]
    simp only [Board.test, Board.Fits, board_round, board_d, D_row, one_T]
    rw [quiet_ok fun j a b => ⟨by rw [o j a b, List.take_left' (Z_length _), Z_eq], fun p hp => by
        rw [o j a b, List.drop_left' (Z_length _), unpacked_packQ t hp]; exact_mod_cast entries_lt t p⟩]
    have i : (List.range' 1 9).flatMap (fun j => part ((board t 4).entry 3 j) (64 * (9 - j)) (64 * (9 - j + 1))) =
        (List.range' 1 9).flatMap fun j => Z (64 * (9 - j + 1)) := List.flatMap_congr fun j hj => by
      rw [List.mem_range'_1] at hj; rw [e3 j hj.1 (by omega), entry, part_zero _ (by omega)]
    have m : (List.range' 1 9).reverse.flatMap (fun j => (xorBytes ((board t 4).imagePad toy j (e j))
        (((board t 4).entry 3 j).drop (64 * (2 * (9 - j) + 1)))).drop 64) = (List.range' 1 9).reverse.flatMap fun _ => packQ t :=
      List.flatMap_congr fun j hj => by
        rw [List.mem_reverse, List.mem_range'_1] at hj; rw [o j hj.1 (by omega), List.drop_left' (Z_length _)]
    show Except.ok _ = _
    rw [i, m]
    simp [board, pub, all, List.range'_succ]
theorem closed {k : ℕ} (hk : 1 ≤ k ∧ k ≤ 4) : (board t k).close toy (all (listed t k)) = .ok (board t (k + 1)) := by
  have he (j) (a : 1 ≤ j) (b : j ≤ 9) : (all (listed t k))[j - 1]!.take ((board t k).entryLen j) = entry t k j := by
    rw [all_at _ a b, listed_take t hk]
  rw [Board.close]
  dsimp only
  rw [tested t hk _ _ he, show (List.range' 1 (board t k).d.ρ.T).map _ = all (entry t k) from all_congr he]
  have b : (if (board t k).round = 2 then toy.HR (board t k).d.ρ.P "dkg/rho" [(board t k).view, (all (entry t k)).flatMap (·.drop 1568)] 96
      else (board t k).rho ++ (board t k).sid) = Z 96 := by split <;> simp [board]
  show Except.ok _ = _
  rw [b]
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  simp [board, List.replicate_succ', List.range'_concat, Nat.add_comm 1 n]

/-- The messages of the parties and the replies of the relay. -/
def sent (k j : ℕ) : Bytes := if k = 5 then Z 5012 else listed t k j ++ Z (if k = 3 then 1568 * (9 - j) else 0)
def reply (k i : ℕ) : Bytes := (all (listed t k)).flatten ++ Z (if k = 3 then 1568 * (i - 1) else 0)
theorem relayed {k : ℕ} (hk : 1 ≤ k ∧ k ≤ 4) : (board t k).relay toy (all (sent t k)) = .ok (all (reply t k), board t (k + 1)) := by
  have p (j) (a : 1 ≤ j) (b : j ≤ 9) : split ((board t k).listedLen j :: List.replicate (if (board t k).round = 3 then 9 - j else 0) 1568)
      (all (sent t k))[j - 1]! = some (listed t k j :: List.replicate (if k = 3 then 9 - j else 0) (Z 1568)) :=
    split_flatten _ (by simp [listed_length t hk]; rfl) (by
      rw [all_at _ a b, List.flatten_cons, flat_copies, sent, if_neg (show k ≠ 5 by omega)]; split <;> rfl)
  rw [Board.relay]
  simp only [board_d, D_row, one_T]
  rw [need_pos ⟨all_length _, hk.2⟩, quiet_ok fun j a b => by rw [p j a b]; rfl,
    show (List.range' 1 9).map _ = all (listed t k) from all_congr fun j a b => by rw [p j a b]; rfl, closed t hk]
  show Except.ok (all _, _) = _
  congr 2
  refine all_congr fun i a b => ?_
  rw [reply]
  congr 1
  by_cases c : k = 3
  · rw [if_pos c, if_pos (show (board t k).round = 3 from c), List.flatMap_congr (g := fun _ => Z 1568), flat_zero, List.length_range',
      Nat.mul_comm]
    intro j hj
    rw [List.mem_range'_1] at hj
    rw [p j hj.1 (by omega), if_pos c, Option.getD_some, show i - j = i - j - 1 + 1 by omega, List.getElem!_cons_succ,
      getElem!_pos _ _ (by simp; omega)]
    simp
  · rw [if_neg c, if_neg (show ¬ (board t k).round = 3 from c)]; simp [Z]
def data : Bytes := le 4 desc.length ++ desc ++ Z 64 ++ pub t ++ Z (9 * 5012)
theorem finished : (board t 5).finish toy (all (sent t 5)) = .ok (data t) := by
  rw [Board.finish]
  simp only [board_round, board_d, D_row, one_T]
  rw [need_pos ⟨all_length _, trivial⟩, quiet_ok fun j a b => ⟨by rw [all_at _ a b]; simp [sent, boxLen], signed_toy ..⟩]
  show Except.ok _ = _
  have : (all (sent t 5)).flatten = Z (9 * 5012) := by
    rw [all, ← List.flatMap_def, show sent t 5 = fun _ => Z 5012 from rfl, flat_zero]; rfl
  rw [this]; rfl
end Refine.RimeEarned.Witness.Keys.Fixed
