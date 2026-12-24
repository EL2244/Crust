import Refine.RimeEarned.Witness.Keys.Pieces.Toy
/-! # The public side of the run at the toy functions -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Toy
open Classical Rust Fips204 Finset RimeCapped Witness Witness.Keys
open Rime (ascii xorBytes)
set_option maxRecDepth 100000

def all {α : Type} (f : ℕ → α) : List α := (List.range' 1 10).map f
@[simp] theorem all_length {α : Type} (f : ℕ → α) : (all f).length = 10 := by simp [all]
theorem all_at {α : Type} [Inhabited α] (f : ℕ → α) {j : ℕ} (h : 1 ≤ j) (h' : j ≤ 10) : (all f)[j - 1]! = f j := at_party f ⟨h, h'⟩
theorem all_congr {α : Type} {f g : ℕ → α} (h : ∀ j, 1 ≤ j → j ≤ 10 → f j = g j) : all f = all g :=
  List.map_congr_left fun j hj => by rw [List.mem_range'_1] at hj; exact h j hj.1 (by omega)
theorem mem_parties {i : ℕ} (a : 1 ≤ i) (b : i ≤ 10) : i ∈ List.range' 1 10 := by rw [List.mem_range'_1]; omega
def desc : Bytes := [5, 7, 10, 5] ++ List.replicate 64 0 ++ (all enr).flatten
def D : Description := ⟨desc, five, fun j => part desc (68 + 4160 * (j - 1)) 4160⟩
@[simp] theorem D_row : D.ρ = five := rfl
@[simp] theorem D_did : D.did toy = Z 64 := HW_description ..
theorem D_parties : D.parties = List.range' 1 10 := rfl
theorem part_flat {n : ℕ} : ∀ (l : List Bytes) (k) (hk : k < l.length) (pre : Bytes), (∀ a ∈ l, a.length = n) →
    part (pre ++ l.flatten) (pre.length + n * k) n = l[k]
  | a :: l, 0, _, pre, h => by simp [part, ← h a List.mem_cons_self]
  | a :: l, k + 1, hk, pre, h => by
    have := part_flat l k (by simpa using hk) (pre ++ a) fun b m => h b (List.mem_cons_of_mem _ m)
    rw [List.length_append, h a List.mem_cons_self, List.append_assoc] at this
    rwa [List.flatten_cons, Nat.mul_succ, Nat.add_comm (n * k), ← Nat.add_assoc, List.getElem_cons_succ]
theorem D_part (j : ℕ) : D.enrolment j = part desc (68 + 4160 * (j - 1)) 4160 := rfl
theorem D_enrolment {j : ℕ} (a : 1 ≤ j) (b : j ≤ 10) : D.enrolment j = enr j := by
  have := part_flat (n := 4160) (all enr) (j - 1) (by rw [all_length]; omega) ([5, 7, 10, 5] ++ List.replicate 64 0) fun x m => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 m; exact List.length_replicate
  rw [← getElem!_pos, all_at _ a b, List.length_append, List.length_replicate, show ([5, 7, 10, 5] : Bytes).length + 64 = 68 from rfl,
    ← desc] at this
  exact (D_part j).trans this
theorem desc_facts : desc.length = 41668 ∧ num desc 0 1 = 5 ∧ num desc 1 1 = 7 ∧ num desc 2 1 = 10 ∧ num desc 3 1 = 5 ∧
    part desc 4 64 = List.replicate 64 0 ∧ all D.enrolment = all enr ∧ ((all enr).map (·.take 2592)).Nodup ∧
    ((all enr).map (·.drop 2592)).Nodup ∧ ∀ i ∈ List.range' 1 10, (List.range' 1 10).find? (D.enrolment · = enr i) = some i := by
  have e : all D.enrolment = all enr := all_congr fun _ => D_enrolment
  have f (i) : (List.range' 1 10).find? (D.enrolment · = enr i) = (List.range' 1 10).find? (enr · = enr i) :=
    List.find?_congr fun j m => by rw [List.mem_range'_1] at m; rw [D_enrolment m.1 (by omega)]
  simp only [f]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, e, ?_, ?_, ?_⟩ <;> decide +kernel
theorem describe_of (φ : Fns) {b : Bytes} {ρ : Row} (h₀ : 68 ≤ b.length) (h₁ : Row.find (num b 3 1) = some ρ)
    (h₂ : num b 0 1 = 5 ∧ ρ.kind = .pieces ∧ num b 1 1 = ρ.T ∧ num b 2 1 = ρ.N) (h₃ : part b 4 64 = ρ.digest φ)
    (h₄ : b.length = 68 + 4160 * ρ.N) (h₅ : ∀ e, φ.valid e = true) {l} (e : (List.range' 1 ρ.N).map (fun j => part b (68 + 4160 * (j - 1)) 4160) = l)
    (h₆ : (l.map (·.take 2592)).Nodup ∧ (l.map (·.drop 2592)).Nodup) :
    describe φ b = .ok ⟨b, ρ, fun j => part b (68 + 4160 * (j - 1)) 4160⟩ := by
  subst e
  rw [describe, need_pos h₀, h₁]
  simp only [must_some, bind, Except.bind]
  rw [need_pos h₂, need_pos h₃, need_pos h₄, blame_ok fun _ _ _ => h₅ _, need_pos h₆]
  rfl
theorem described : describe toy desc = .ok D := by
  obtain ⟨l, n0, n1, n2, n3, p, e, d1, d2, -⟩ := desc_facts
  exact describe_of toy (by omega) (n3 ▸ five_find) ⟨n0, five_facts.2.1, n1, n2⟩ (by rw [p, Row.digest, H_zero, Z_eq]) l (fun _ => rfl) e ⟨d1, d2⟩
theorem party {i : ℕ} (h : 1 ≤ i) (h' : i ≤ 10) : D.partyOf toy (seed i) = .ok i := by
  rw [Description.partyOf, enrol_seed h h']
  show must .fault (D.parties.find? (D.enrolment · = enr i)) = _
  rw [show D.parties.find? (D.enrolment · = enr i) = some i from by
    convert desc_facts.2.2.2.2.2.2.2.2.2 i (mem_parties h h') using 2 <;> rfl]; rfl
attribute [irreducible] desc
attribute [local irreducible] Row.held Row.dealt Row.holders
/-- The number of seeds that j deals. -/
def deals (j : ℕ) : ℕ := ((List.range' 1 10).map fun l => (five.dealt j l).length).sum

/-- All bodies are zero bytes of these lengths. -/
def len : ℕ → ℕ → ℕ
  | 1, _ => 14176 | 2, j => 32 * deals j | 3, j => 64 * (five.held j).length | 4, _ => 32 | 5, _ => 64 | 7, _ => 4448 | _, _ => 0
def board (k : ℕ) : Board := ⟨D, List.replicate k (Z 64), (List.range' 1 (k - 1)).map fun r => all fun j => Z (len r j)⟩
@[simp] theorem board_d (k : ℕ) : (board k).d = D := rfl
@[simp] theorem board_round (k : ℕ) : (board k).round = k := List.length_replicate
theorem board_start : Board.start toy D = board 1 := by simp only [Board.start, D_did, board]; rfl
theorem board_view {k r : ℕ} (h : r < k) : (board k).view r = Z 64 := by simp [Board.view, board, h]
theorem board_bodies {k r : ℕ} (h : r + 1 < k) : (board k).bodies[r]! = all fun j => Z (len (r + 1) j) := by
  rw [board, getElem!_pos _ _ (by simp; omega)]
  simp only [List.getElem_map, List.getElem_range', Nat.one_mul, Nat.add_comm 1 r]
theorem board_body {k r j : ℕ} (h : 1 ≤ r ∧ r < k) (a : 1 ≤ j) (b : j ≤ 10) : (board k).body r j = Z (len r j) := by
  rw [Board.body, board_bodies (by omega), all_at _ a b, Nat.sub_add_cancel h.1]
theorem sent_eq (k j l : ℕ) : (board k).sent j l = ((List.range' 1 (l - 1)).map fun l' => (five.dealt j l').length).sum := rfl
theorem body_len (k j : ℕ) : (board k).bodyLen j = len k j := by
  rw [Board.bodyLen]
  simp only [board_round, board_d, D_row, sent_eq, Nat.add_sub_cancel, five_N, five_k]
  unfold len deals
  split <;> simp_all
theorem passed (k : ℕ) {j : ℕ} (a : 1 ≤ j) (c : j ≤ 10) : (board k).Passes toy j (Z (len k j)) := by
  rw [Board.Passes]
  simp only [board_round, board_d, D_row, HW_coin, HW_contribution]
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> subst h <;> rw [board_body (by omega) a c]
  · simp [len]
  · exact ⟨rfl, fun p _ => by rw [unpacked_Z]; decide⟩
theorem closed {k : ℕ} (hk : 1 ≤ k) (b : Bytes) (e : ℕ → Bytes × Bytes) (he : ∀ j, 1 ≤ j → j ≤ 10 → (e j).1 = Z (len k j)) :
    (board k).close toy b e = .ok (board (k + 1)) := by
  rw [Board.close]
  simp only [board_round, board_d, D_row, HW_view, five_N]
  rw [blame_ok fun j a c => by rw [he j a c]; exact passed k a c]
  show Except.ok _ = _
  rw [D_parties, show (List.range' 1 10).map (e · |>.1) = all fun j => Z (len k j) from all_congr he]
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  simp [board, List.replicate_succ', List.range'_concat, Nat.add_comm 1 n]

/-- The entries of the parties, and the reply of the relay. -/
def sent (k j : ℕ) : Bytes := Z (len k j + 4627)
def reply (k : ℕ) : Bytes := (all (sent k)).flatten
theorem entered (k : ℕ) : ∃ e, (board k).entries (reply k) = .ok e ∧ ∀ j, 1 ≤ j → j ≤ 10 → (e j).1 = Z (len k j) := by
  have s : split (D.parties.map ((board k).bodyLen · + 4627)) (reply k) = some (all (sent k)) :=
    split_flatten _ (by
      rw [all, List.map_map, D_parties]
      exact all_congr fun j _ _ => by rw [body_len k]; exact Z_length _) rfl
  rw [Board.entries, board_d, s]
  exact ⟨_, rfl, fun j a b => by simp only [all_at _ a b, body_len k, List.splitAt_eq, sent, Z_take]; congr 1; omega⟩
theorem joined (k : ℕ) : (board k).join toy (all (sent k)) = .ok (reply k) := by
  rw [Board.join, need_pos (show (all (sent k)).length = (board k).d.ρ.N by rw [all_length, board_d, D_row, five_N]), need_pos fun j hj => by
    obtain ⟨a, b⟩ := List.mem_range'_1.1 (show j ∈ List.range' 1 10 from hj)
    exact ⟨hj, by rw [all_at _ a (by omega), body_len k]; exact Z_length _, verifies_toy ..⟩]
  rfl
theorem relayed {k : ℕ} (hk : 1 ≤ k ∧ k ≤ 7) : (board k).relay toy (all (sent k)) = .ok (reply k, board (k + 1)) := by
  obtain ⟨e, ee, he⟩ := entered k
  rw [Board.relay, need_pos (by simpa using hk.2)]
  simp only [bind, Except.bind, joined, ee, closed hk.1 _ e he]
  rfl

/-! ## The record -/
def record : Bytes := (board 8).record toy
theorem record_shape : ∃ t u : Bytes, t.length = 1920 ∧ u.length = 2496 ∧ record = desc.take 68 ++ (Z 32 ++ (t ++ (u ++ Z 768))) := by
  refine ⟨_, _, ?_, ?_, by
    rw [record, Board.record, board_bodies (by omega)]
    simp only [pkEncode, Board.rho, Board.salt, Board.toss, HW_salt, HW_opening, Z_take, Z_drop, board_d, D_did, flat_zero, all_length,
      List.append_assoc, Z_append, ← Nat.add_assoc]
    rfl⟩
  · rw [List.length_flatMap, List.map_congr_left (g := fun _ => 320) fun w _ => by rw [simpleBitPack_length]; rfl]
    simp
  · exact Sums.packed_length 13 6 _
theorem places : D.ρ.P.pkLen = 1952 ∧ D.saltAt = 4516 ∧ D.recordLen = 5284 := by decide +kernel
theorem record_facts : record.length = D.recordLen ∧ record.take 68 = desc.take 68 ∧ (part record 68 D.ρ.P.pkLen).take 32 = Z 32 ∧
    part record (D.saltAt + 64) 64 = Z 64 := by
  obtain ⟨t, u, lt, lu, e⟩ := record_shape
  have l : (desc.take 68).length = 68 := by rw [List.length_take, desc_facts.1]; omega
  rw [places.1, places.2.1, places.2.2]
  refine ⟨by simp only [e, List.length_append, l, lt, lu, Z_length], by rw [e, List.take_left' l], ?_, ?_⟩
  · rw [e, part, List.drop_left' l, List.take_take, show min 32 1952 = 32 from rfl, List.take_left' (Z_length _)]
  · rw [e, show 4516 + 64 = 68 + (32 + (1920 + (2496 + 64))) from rfl, part_right _ _ l, part_right _ _ (Z_length _), part_right _ _ lt,
      part_right _ _ lu, part_Z (by omega)]
theorem finished : (board 8).finish toy (all (sent 8)) = .ok (record, Z 64, reply 8) := by
  rw [Board.finish, need_pos (board_round 8)]
  simp only [bind, Except.bind, joined, board_view (k := 8) (r := 1) (by omega)]
  rfl
theorem record_eq : (board 8).record toy = record := rfl
attribute [irreducible] record
theorem group_of (φ : Fns) (d : Description) (r : Bytes) {M} (h : matrix d.ρ ((part r 68 d.ρ.P.pkLen).take 32) = .ok M) :
    ∃ g, d.group φ r = .ok g ∧ g.ρ = d.ρ := by
  rw [Description.group]
  simp only [h]
  exact ⟨_, rfl, rfl⟩
/-- The group of the run. -/
def grp : Group := (group_of toy D record (record_facts.2.2.1 ▸ matrix_A)).choose
theorem grouped : D.group toy record = .ok grp ∧ grp.ρ = five := (group_of toy D record (record_facts.2.2.1 ▸ matrix_A)).choose_spec
attribute [irreducible] grp
theorem check_of (φ : Fns) (d : Description) (r v s : Bytes) (h₁ : r.length = d.recordLen ∧ s.length = 4627 * d.ρ.N)
    (h₂ : r.take 68 = d.bytes.take 68 ∧ part r (d.saltAt + 64) 64 = d.did φ)
    (h₃ : ∀ j ∈ d.parties, d.Verifies φ (d.kid φ v r) 8 j [] (part s (4627 * (j - 1)) 4627)) : d.check φ r v s = d.group φ r := by
  rw [Description.check, need_pos h₁, need_pos h₂, need_pos h₃]; rfl
theorem checked (v : Bytes) : D.check toy record v (reply 8) = .ok grp := by
  have l : (reply 8).length = 4627 * 10 := by
    rw [reply, all, ← List.flatMap_def, show sent 8 = fun _ => Z 4627 from rfl, flat_zero]; simp
  rw [check_of toy D record v _ ⟨record_facts.1, l⟩ ⟨record_facts.2.1, record_facts.2.2.2.trans D_did.symm⟩ fun _ _ => verifies_toy ..,
    grouped.1]
end Refine.RimeEarned.Pieces.Toy
