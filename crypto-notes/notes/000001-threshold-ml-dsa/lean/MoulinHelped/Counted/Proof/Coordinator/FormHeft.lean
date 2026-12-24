import MoulinHelped.Counted.Proof.Coordinator.FormCut
import MoulinHelped.Counted.Proof.Coordinator.FormSize
open Cost MoulinMajority.Check MoulinHelped.Counted.Programs MoulinHelped.Packed
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option linter.unusedVariables false
set_option maxRecDepth 8000
namespace MoulinHelped.Counted.Cheaters.Form
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common MoulinHelped.Counted.Programs
open Cost.Data (code)
open Moulin.Engine (nth)
open MoulinHelped.ByteBlame (Parts sentForm)
variable {G : Setup} {X Y : Type} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β π : ℕ}
  {l : Link G} {t : Task G} {i j : Party G} {f : Field G}
open MoulinHelped.ByteBlame.Road (Fills Formed atN pieceAt fits_getD)

variable [Programs.Fair G]
omit [Programs.Fair G] in
theorem sum_count {L : List X} {p : X → ℕ → Bool} : ∀ D : ℕ,
    (L.map fun x => ((List.range D).filter (p x)).length).sum = ∑ g ∈ range D, (L.filter (p · g)).length
  | 0 => by simp
  | D + 1 => by
    rw [sum_range_succ, ← sum_count D]
    clear sum_count
    induction L with
    | nil => rfl
    | cons x L ih =>
      rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.range_succ, List.filter_append, List.filter_cons (xs := L)]
      cases q : p x D <;> simp [q] <;> omega
def tellings (t : Task G) (d : Bool) (i : Party G) : ℕ :=
  (dealtTo t d).length - degree t d - 1 - if i ∈ dealtTo t d then 1 else 0
omit [Programs.Fair G] in
theorem told_length (x : Bool × Bool × ℕ) : (toldAt t i x).length = ceilDiv x.2.2 (Packed.width t) * tellings t x.1 i := by
  simp only [toldAt, List.length_flatMap, List.length_map]
  rw [sum_count, ← smul_eq_mul, ← card_range (ceilDiv _ _), ← sum_const, card_range]
  refine sum_congr rfl fun g _ => ?_
  have O : (openParties t x.1 g).length = (dealtTo t x.1).length - degree t x.1 - 1 := by simp [openParties]; omega
  have N : (toldParties t x.1 i g).Nodup := by
    unfold toldParties; dsimp only; split_ifs
    exacts [(opened_nodup ..).erase _, (opened_nodup ..).tail, opened_nodup ..]
  rw [((List.perm_ext_iff_of_nodup (List.Nodup.filter _ (show (dealtTo t x.1).Nodup from sort_nodup ..)) N).2 fun a =>
    by simpa using fun q => opened_sub (told_sub q)).length_eq]
  unfold toldParties tellings; dsimp only; split_ifs with p q
  exacts [by rw [List.length_erase_of_mem q, O], by rw [List.length_tail, O], O]
theorem told_most (h : t.Ok) (x : Bool × Bool × ℕ) : (toldAt t i x).length ≤ x.2.2 + 127 := by
  have := Pk.width_most h; have := task_f h; have := mul_per x.2.2 (Packed.width t)
  have e : tellings t x.1 i ≤ Packed.width t := by
    have : (dealtTo t x.1).length ≤ #t.parties := by
      rw [dealtTo, length_sort]; split_ifs; exacts [card_le_card (holders_sub t), le_rfl]
    unfold tellings Packed.width degree deg; split_ifs <;> omega
  have := Nat.mul_le_mul_left (ceilDiv x.2.2 (Packed.width t)) e
  rw [told_length]; linarith [Nat.sub_le (x.2.2 + Packed.width t) 1, show x.2.2 + Packed.width t - 1 ≤ x.2.2 + 127 by omega]
def mostBy (a b c d : ℕ) : Field G → ℕ
  | .sum _ x | .toCoordinator _ x => x.size | .batched _ x => Form.size [x] + 4096 | .deal e => if e then a else b | .packed _ => c | _ => d
abbrev sentMost : Field G → ℕ := mostBy 124200000 24100000 12700000 270000
theorem kept_most (h : Fit l) : (dealForm l.task true).size ≤ 970000 := by
  have := (width_pos h.ok).2 (cap_batch h.batch); have := guard_count h.ok
  have := tries_le h.ok; have := task_f h.ok
  have w : l.task.width = 0 ∨ 2 ≤ l.task.width := by omega
  have := Pk.per_half (x := (l.task.plan.count l.task true).1) w; have := Pk.per_half (x := (l.task.plan.count l.task true).2) w
  obtain ⟨S, x, K, e⟩ := h.batch
  simp only [Byte.count_eq, Byte.counts, show l.task.cap.1 = 1 by rw [e]; rfl] at *
  simp [dealForm, Form.size, MoulinHelped.width, Byte.count_eq, Byte.counts, show l.task.cap.1 = 1 by rw [e]; rfl] at *; omega
theorem sent_heft (h : Fit l) (e : f ∈ l.fields) : heft (sentForm l j f) ≤ sentMost f := by
  have T := targets_le (i := j) h e; have := partners_le (i := j) h; have := cands_le h.ok; have := audits_le h.ok
  have := Wire.entry_le (j := j) ((Wire.neat_fields h.toFine).1 f e)
  unfold sentForm heft; dsimp only
  by_cases q : j ∉ f.senders l.task
  · simp [q]
  rw [if_neg q]; clear q e
  cases f with
  | deal b =>
    dsimp only [sentMost, mostBy]
    have D := deal_most h
    simp only [List.map_map, Function.comp_def, List.map_const', List.map_replicate, List.sum_replicate, smul_eq_mul, Field.piece, Nat.add_zero]
    cases b
    · exact (Nat.mul_le_mul_right _ (List.length_filter_le ..)).trans D.1
    · exact (Nat.mul_le_mul T (kept_most h)).trans (show 128 * 970000 ≤ 124200000 by decide)
  | packed o =>
    dsimp only [sentMost, mostBy]
    have := Pk.shown_le h.ok o; have := Pk.told_le h.ok; have := Pk.count_le h.ok false; have := Pk.count_le h.ok true
    have := told_most (i := j) h.ok (false, false, (count l.task false).1); have := told_most (i := j) h.ok (true, false, (count l.task true).1)
    have := told_most (i := j) h.ok (true, true, (count l.task true).2)
    unfold packing; split_ifs <;> simp [vectors, gives, Form.size, MoulinHelped.width] at * <;> omega
  | _ => dsimp only [sentMost, mostBy]; (try split_ifs) <;> simp [Form.size, Function.comp_def] at * <;> omega
theorem fields_heft (h : Fit l) {a b c d M : ℕ} (e : a + b + 2 * d < M ∧ c + 2 * d + 520000 < M ∧ 2 * d + 11600000 < M) :
    (l.fields.map (mostBy a b c d)).sum < M := by
  unfold Link.fields; split_ifs
  · refine Linking.Keep.mem_getD (P := fun F => (F.map (mostBy a b c d)).sum < M) ?_ (by simp; omega)
    have := Byte.lengths_le h.ok; have := tries_le h.ok; have := Pk.lengths_le h.ok; have := cands_le h.ok; have := guard_count h.ok
    obtain ⟨S, key, ⟨K, _ | o, u⟩, e⟩ := h.batch <;> generalize l.task = t at * <;> subst e <;>
    simp -implicitDefEqProofs only [Task.rounds, checkRounds, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil,
      mostBy, Form.size, MoulinHelped.width, List.sum_cons, List.sum_nil, IsEmpty.forall_iff, implies_true, and_true, Task.attempts, Nat.add_mul,
      Bool.false_eq_true, if_true, if_false] at * <;>
    (repeat' apply And.intro) <;> omega
  · refine Linking.Keep.mem_getD (P := fun F => (F.map (mostBy a b c d)).sum < M) ?_ (by simp; omega)
    have := h.tries; have := h.live; have := Nat.mul_le_mul (Nat.mul_le_mul_left 8 (card_signers' h.ok).2) h.live
    simp only [fastRounds, List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, mostBy, Form.size, MoulinHelped.width,
      List.sum_cons, List.sum_nil, IsEmpty.forall_iff, implies_true, and_true, Bool.false_eq_true, if_true, if_false]
    (repeat' apply And.intro) <;> omega
  · refine Linking.Keep.mem_getD (P := fun F => (F.map (mostBy a b c d)).sum < M) ?_ (by simp; omega)
    have := h.tries; have := h.taken
    simp only [onlineRounds, List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, mostBy, Form.size, MoulinHelped.width,
      List.sum_cons, List.sum_nil, IsEmpty.forall_iff, implies_true, and_true, Bool.false_eq_true, if_true, if_false]
    (repeat' apply And.intro) <;> omega
theorem message_heft (h : Fit l) : heft (l.fields.flatMap (sentForm l j)) < 9 * 2 ^ 24 := by
  have e : heft (l.fields.flatMap (sentForm l j)) = (l.fields.map fun f => heft (sentForm l j f)).sum := by
    unfold heft; induction l.fields <;> simp [*]
  exact e.trans_lt ((List.sum_le_sum fun f q => sent_heft h q).trans_lt (fields_heft h (by decide)))
end MoulinHelped.Counted.Cheaters.Form
