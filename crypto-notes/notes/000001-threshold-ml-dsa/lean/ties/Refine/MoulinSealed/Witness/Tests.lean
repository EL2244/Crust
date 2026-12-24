import Refine.MoulinSealed.Statement.Party
import Rust.Std.Spec
/-! # Each outer test is met -/
noncomputable section
namespace Refine.MoulinSealed
open Rust hiding le
open Classical Common MoulinMajority MoulinMajority.Sealed Refine.Moulin Shared.Games Moulin.Proof Aeneas Aeneas.Std moulin_majority

/-- Each string meets one of the tests, in a reading that codes its private part. -/
def Covers : Prop := ∀ (G : Setup) (R : Reading G) i keys hedge due y, R.listed.Nodup → ∃ own o, Tested { R with own := own } i keys hedge due y o
theorem cut_blocks {α : Type} : ∀ (l : List α) (y : Bytes), l.Nodup → y.length = 64 * l.length → ∃ f : α → Dig, y = l.flatMap fun j => List.ofFn (f j)
  | [], y, _, h => ⟨0, List.eq_nil_of_length_eq_zero h⟩
  | a :: l, y, n, h => by
    obtain ⟨n₁, n₂⟩ := List.nodup_cons.1 n
    rw [List.length_cons] at h
    obtain ⟨f, e⟩ := cut_blocks l (y.drop 64) n₂ (by rw [List.length_drop]; omega)
    refine ⟨Function.update f a (fix 64 (y.take 64)), ?_⟩
    rw [List.flatMap_cons, Function.update_self, ofFn_fix _ _ (by rw [List.length_take]; omega),
      List.flatMap_congr (g := fun j => List.ofFn (f j)) fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj n₁)], ← e, List.take_append_drop]
theorem covers : Covers := by
  intro G R i keys hedge due y nd
  have d : (due.elim [] List.ofFn).length = if due.isSome then 48 else 0 := by cases due <;> simp
  by_cases c : y.length < 64 * R.listed.length + (due.elim [] List.ofFn).length
  · exact ⟨R.own, _, .short c⟩
  generalize e : (due.elim [] List.ofFn).length = n at c d
  obtain ⟨list, el⟩ := cut_blocks R.listed ((y.drop (y.length - 64 * R.listed.length - n)).drop n) nd (by simp only [List.length_drop]; omega)
  let mid := (y.drop (y.length - 64 * R.listed.length - n)).take n
  have lm : mid.length = n := by simp only [mid, List.length_take, List.length_drop]; omega
  refine ⟨fun _ _ => (unframe (y.take (y.length - 64 * R.listed.length - n))).2, _,
    .long (handed := 0) (tags := 0) (sum := due.map fun _ => fix 48 mid) (list := list) ⟨?_, rfl⟩ (by simp)⟩
  have : (due.map fun _ => fix 48 mid).elim [] List.ofFn = mid := by
    cases due
    · exact (List.eq_nil_of_length_eq_zero (lm.trans d)).symm
    · exact ofFn_fix _ _ (lm.trans d)
  rw [this, List.append_assoc]
  show y = _ ++ (mid ++ R.listed.flatMap _)
  rw [← el, List.take_append_drop, List.take_append_drop]

/-- Three parties with distinct numbers and keys, a channel in round 4, and a layer that waits for a sum. Some replies fail each test, and one with an
inner reply passes. -/
def Stands : Prop := ∃ (G : Setup) (R : Reading G) (i : Party G) (keys : Party G → Dig) (hedge : Dig) (ch : channel.Channel) (y : sealed.party.Layer) (due :
    Mark),
  R.listed.length = 3 ∧ Distinct R ∧ ch.round.val = 4 ∧ Seated R ch R.listed [] i keys ∧ Waits y (some due) ∧
  (∀ a ∈ [Abort.Malformed, .OwnEntryChanged, .FalseTag], ∃ b, Tested R i keys hedge (some due) b (.inl a)) ∧
  (∃ b inner list, inner ≠ [] ∧ Tested R i keys hedge (some due) b (.inr (inner, list)))
abbrev three : Setup := ⟨3, 1, 1, 1, 1, 1, ∅, fun _ => 0, fun j => j.val + 1, fun _ => 3, fun _ => .c32⟩
def tables : Tables := ⟨fun | .hash _ => 0 | .g .. => 0 | .prf .. => 0, fun z => z.law.support_nonempty.some,
  ⟨fun _ => ([], []), fun _ r => ([], r), fun _ _ => 0, fun _ => True, fun _ => True⟩, 0, fun _ => Classical.arbitrary _, 0, 0⟩
def reading : Reading three := ⟨tables, [2, 0], fun j => [.ofNat 256 j], fun j => j.val + 1, fun _ => [], fun _ _ => [7], [0, 1, 2],
  fun x => x.law.support_nonempty.some⟩
def octets (y : Bytes) (h : y.length ≤ 2 ^ 10 := by simp) : Octets := .from (unbytes y) (by rw [unbytes_length]; exact h.trans (by scalar_tac))
theorem octets_bytes (y h) : bytes (octets y h).val = y := by simp [octets]
def seat : channel.Channel := ⟨⟨.Plain, octets [1, 2, 3], 0#usize, 1#usize, 0#usize, 0#usize, .new _, .new _⟩, 0#usize, arr _ 0, arr _ 0, 4#usize,
  octets (List.replicate 192 0) (by decide +kernel), .new _, alloc.vec.Vec.new U8, .new _, .new _⟩
theorem seated : Seated reading seat reading.listed [] 0 0 :=
  ⟨by decide, by decide, by decide +kernel, ⟨rfl, rfl⟩, ⟨fun _ _ => rfl, nofun⟩, rfl, (octets_bytes _ (by decide +kernel)).trans (by decide +kernel)⟩
theorem stands : Stands := by
  let due := reading.due 0 0 (digest seat.view) Finset.univ
  let own (s : Mark) : Dig := reading.asks 0 0 0 (.hash (.part 0 0 (some s)))
  have waits : Waits ⟨true, octets (List.ofFn due), alloc.vec.Vec.new U8⟩ (some due) := ⟨rfl, octets_bytes _ (by simp)⟩
  have long (s : Mark) (x : Dig) := Tested.long (R := reading) (i := 0) (keys := 0) (hedge := 0) (due := some due) (inner := [0, 0, 0, 0, 7]) (handed := 0)
      (tags := 0)
    (sum := some s) (list := fun _ => x) ⟨rfl, by decide⟩ rfl
  have other {n} (v : Fin (n + 1) → Fin 256) : v + 1 ≠ v := fun e => by simpa using congrFun e 0
  refine ⟨three, reading, 0, 0, 0, seat, _, due, rfl, ⟨by decide, rfl, by decide⟩, rfl, seated, waits, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨⟨[], .short (by simp)⟩, ?_, ?_⟩
    · have := long due (own due + 1); rw [if_pos (other (n := 63) _)] at this; exact ⟨_, this⟩
    · have := long (due + 1) (own (due + 1)); rw [if_neg (not_not.2 rfl), if_pos fun e => other (n := 47) _ (Option.some.inj e)] at this; exact ⟨_, this⟩
  · have := long due (own due); rw [if_neg (not_not.2 rfl), if_neg (not_not.2 rfl)] at this; exact ⟨_, _, _, by simp, this⟩
end Refine.MoulinSealed
