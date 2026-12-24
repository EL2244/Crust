import Cost.Proof.Control.Size
import MoulinMajority.Counted.Witness.Proof.LibraryWinLift
import MoulinMajority.Proof.BytePack
import MoulinMajority.Witness.OnBytes.RunBytesKey
open Cost MoulinMajority.Check
noncomputable section
namespace MoulinMajority.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.ByteMove.Run MoulinMajority.ByteMove.Run.OnBytes
open Cost.Data (code)
open MoulinMajority.Byte (pack_length le_length)

theorem flat_le {β γ : Type} {f : β → List γ} {b : ℕ} : ∀ {l : List β}, (∀ x ∈ l, (f x).length ≤ b) → (l.flatMap f).length ≤ l.length * b
  | [], _ => Nat.zero_le _
  | x :: l, h => by
    have := flat_le (l := l) fun y hy => h y (List.mem_cons_of_mem _ hy); have := h x List.mem_cons_self
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]; omega
theorem flat_most {β γ : Type} {f : β → List γ} {b n : ℕ} {l : List β} (hl : l.length ≤ n) (h : ∀ x ∈ l, (f x).length ≤ b) :
    (l.flatMap f).length ≤ n * b := (flat_le h).trans (Nat.mul_le_mul_right _ hl)
theorem per_le (n c : ℕ) : ceilDiv n c ≤ n := by
  unfold ceilDiv
  rcases c with _ | c
  · simp
  · exact Nat.lt_succ_iff.1 (Nat.div_lt_of_lt_mul (by rw [Nat.succ_mul, Nat.mul_succ]; omega))
theorem k1_le (P : Plan) : P.k1 ≤ 2 ^ 16 := by
  unfold Plan.k1
  refine Nat.pow_le_pow_right two_pos ?_
  cases e : (List.range 17).argmin fun j => 2 ^ j + ceilDiv P.products (2 ^ j) with
  | none => exact Nat.zero_le _
  | some j => exact Nat.lt_succ_iff.1 (List.mem_range.1 (List.argmin_mem e))
theorem k2_le : tK.plan.k2 ≤ 44305 := per_le _ _
theorem sorted_le (s : Finset Sit) : (s.sort (· ≤ ·)).length ≤ 3 := by
  rw [length_sort]; exact (card_le_univ s).trans (Fintype.card_fin _).le
theorem olds_le : tK.partyList.length ≤ 3 := sorted_le tK.parties
theorem news_le : tK.receiverList.length ≤ 3 := sorted_le tK.receivers
theorem dealers_le : tK.dealers.length ≤ 3 := (List.length_take_le' ..).trans olds_le
theorem form_le {h : Bool} {n m : ℕ} (e : n ≤ m) : (n * MoulinMajority.width h + 7) / 8 ≤ 6 * m + 1 := by cases h <;> simp only [MoulinMajority.width] <;> simp <;> omega
theorem deal_le (d : Bool) : Form.size (dealForm tK d) ≤ 2 ^ 23 := by
  have : tK.plan.k1 ≤ 1024 := by decide +kernel
  have := k2_le
  have a : ceilDiv (tK.plan.count tK d).1 tK.width ≤ 933031 := (per_le ..).trans (by
    cases d
    · show 30984 + 6151 + 32 + 16 * tK.plan.k1 + 16 * tK.plan.k2 ≤ _; omega
    · show 10147 + 8 ≤ _; omega)
  have b : ceilDiv (tK.plan.count tK d).2 tK.width ≤ 1500 := (per_le ..).trans (by cases d <;> decide)
  have := form_le (h := false) a; have := form_le (h := true) b
  simp only [dealForm, Form.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega

def Light : Field Tri → Prop
  | .ciphertexts s s' => s.length ≤ 3 ∧ s'.Nodup | .sum _ f => f.size ≤ 2 ^ 23 | .list f => f.size ≤ 2 ^ 20
  | .echo _ s _ f more => s.length ≤ 3 ∧ f.size + more.size ≤ 2 ^ 20 | .batched _ x => x.2 ≤ 2 ^ 16
  | .word _ | .image _ | .toCoordinator .. | .octets _ | .packed _ | .clear _ => False | _ => True
theorem flights_light : ∀ F ∈ tK.rounds, F.length ≤ 2 ∧ ∀ f ∈ F, Light f := by
  have := k1_le tK.plan; have := k2_le
  have s := olds_le
  have n : tK.partyList.Nodup := sort_nodup ..
  have : tK.groups 1536 ≤ 1536 := per_le ..
  simp only [Task.rounds, checkRounds, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.forall_mem_cons,
    List.not_mem_nil, List.length_cons, List.length_nil, Light, Form.size, List.sum_cons, List.sum_nil, MoulinMajority.width, s, n, true_and, and_true,
    IsEmpty.forall_iff, implies_true, Bool.false_eq_true, if_false, if_true]
  omega
theorem at_light (n : ℕ) : (at' tK n).length ≤ 2 ∧ ∀ f ∈ at' tK n, Light f := by
  unfold at'
  rcases lt_or_ge n tK.rounds.length with h | h
  · rw [List.getD_eq_getElem _ _ h]; exact flights_light _ (List.getElem_mem h)
  · rw [List.getD_eq_default _ _ h]; simp
theorem size_append (f g : Form) : Form.size (f ++ g) = f.size + g.size := by simp [Form.size]
variable (n : ℕ) (b : Sit → Message Tri)
theorem common_le {ν : Sit → Bytes} (h : ∀ i, (ν i).length = 64) : (commonOf tK (at' tK n) b ν).length ≤ 2 * 2 ^ 23 := by
  refine flat_most (at_light n).1 fun f hf => ?_
  have l := (at_light n).2 f hf
  cases f with
  | nonces =>
    refine (flat_most (n := 6) (b := 64) ?_ fun j _ => (h j).le).trans (by norm_num)
    exact List.length_append.trans_le (add_le_add olds_le news_le)
  | sum s f => exact (pack_length _ _).trans_le l
  | list f => exact (flat_most (b := 2 ^ 20) dealers_le fun j _ => (pack_length _ _).trans_le l).trans (by norm_num)
  | echo name s s' f more =>
    refine (flat_most (b := 2 ^ 20) l.1 fun j _ => (pack_length _ _).trans_le (le_trans ?_ l.2)).trans (by norm_num)
    rw [Field.entry, size_append]; split_ifs <;> first | exact le_rfl | exact Nat.add_le_add_left (Nat.zero_le _) _
  | word | image | toCoordinator | octets | packed | clear => exact l.elim
  | _ => exact Nat.zero_le _
theorem private_le {ct : Sit → Sit → Bytes} (i : Sit) (h : ∀ j ≠ i, (ct j i).length = 1568) :
    (privateOf tK (at' tK n) b ct i).length ≤ 2 * (3 * 2 ^ 23) := by
  refine flat_most (at_light n).1 fun f hf => ?_
  have l := (at_light n).2 f hf
  cases f with
  | ciphertexts s s' =>
    refine flat_most ((List.length_filter_le ..).trans l.1) fun j hj => (h j ?_).trans_le (by norm_num)
    exact ((l.2.mem_erase_iff).1 (of_decide_eq_true (List.mem_filter.1 hj).2)).1.symm
  | deal d => exact flat_most ((List.length_filter_le ..).trans dealers_le) fun j _ => (pack_length _ _).trans_le (deal_le d)
  | echo name s s' f more => exact flat_most ((List.length_filter_le ..).trans l.1) fun j _ => (List.length_replicate ..).trans_le (by norm_num)
  | batched name x =>
    refine flat_most ((List.length_filter_le ..).trans olds_le) fun j _ => ?_
    have := form_le (h := x.1) ((per_le x.2 (tK.f + 1)).trans l)
    rw [List.length_append, pack_length, zeros, List.length_replicate]
    simp only [Field.piece, Task.groups, Form.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; omega
  | word | image | toCoordinator | octets | packed | clear => exact l.elim
  | nonces =>
    refine flat_most (b := 0) le_rfl (fun _ _ => le_rfl) |>.trans (Nat.zero_le _)
  | sum | list => exact flat_most (b := 0) le_rfl (fun _ _ => le_rfl) |>.trans (Nat.zero_le _)

def Short (m : Mv Tri) : Prop := (code m.call).size ≤ 2 ^ 30
theorem short_roster {pk : Sit → Bytes} (h : Keys pk) : Short (.roster 0 (rosterOf pk)) := by
  have := flat_most (f := pk) (sorted_le univ) fun j _ => (h.2 j).le
  show Nat.size 2 + 1 + (Nat.size 0 + 1 + (code (rosterOf pk)).size + 1) + 1 ≤ _
  rw [bytes_size, rosterOf, List.length_append, List.length_append, zeros, List.length_replicate, show Nat.size 2 = 2 from rfl, Nat.size_zero]
  simp only [List.length_cons, List.length_nil]; omega
theorem seat_size (j : Sit) : j.val.size ≤ 2 := Nat.size_le.2 (j.2.trans (by decide))
theorem short_start (j : Sit) {y : Bytes} (h : y.length = 64) : Short (.start j (encode (keyTask y))) := by
  have e : (encode (keyTask y)).length ≤ 6 * 320 := encode_form _ ▸ flat_most le_rfl fun p hp => by
    have l : p.length ≤ 64 := by
      simp only [keyTask, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact h.le | decide
    have : (8 * p.length).log2 ≤ 8 * p.length := Nat.log2_le_self _
    simp only [List.length_cons, List.length_append, List.length_reverse, le_length]; omega
  have := seat_size j
  show Nat.size 4 + 1 + (j.val.size + 1 + (code (encode (keyTask y))).size + 1) + 1 ≤ _
  rw [bytes_size, show Nat.size 4 = 3 from rfl]; omega
theorem short_reply (j : Sit) {u v : Bytes} (hu : u.length ≤ 2 * 2 ^ 23) (hv : v.length ≤ 2 * (3 * 2 ^ 23)) : Short (.reply j.val u v) := by
  have := seat_size j
  show Nat.size 5 + 1 + (j.val.size + 1 + ((code u).size + (code v).size + 1) + 1) + 1 ≤ _
  rw [bytes_size, bytes_size, show Nat.size 5 = 3 from rfl]; omega
end MoulinMajority.Counted.Witness
