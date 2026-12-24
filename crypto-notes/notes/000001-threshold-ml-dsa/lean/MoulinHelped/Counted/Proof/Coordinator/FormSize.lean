import MoulinHelped.Counted.Proof.Coordinator.FormShape
import MoulinHelped.Counted.Proof.Programs.ByteFieldPlan
open Cost MoulinMajority MoulinMajority.Check MoulinHelped.ByteBlame MoulinHelped.Counted.Programs MoulinHelped.Packed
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
variable {y : Party G → ByteBlame.Parts G} {word : Bytes} {given : Bool → Party G → Vals}

theorem shaped_messages (u : Party G → Option Bytes) : Shaped l (messages l u) := fun j => by
  unfold messages
  rcases q : (u j).bind (ByteBlame.parts l j) with _ | p
  · exact .inl rfl
  · obtain ⟨d, -, q⟩ := Option.bind_eq_some_iff.1 q; exact .inr (Road.formed_of_parts q)
theorem fills_length {x : Form × ℕ} {d : Bytes} (h : Fills x d) : d.length = x.1.size + x.2 := by
  obtain ⟨v, e, rfl, h⟩ := h; rw [List.length_append, Byte.pack_len, h]
theorem at_cases (h : Shaped l y) (e : (f, n) ∈ l.fields.zipIdx) : atN y i n = [] ∨ List.Forall₂ Fills (sentForm l i f) (atN y i n) :=
  (h i).imp (fun g => by simp [atN, g]) fun F => F.2 _ (F.at e)
theorem sum_idx {L : List X} {g : X × ℕ → List Y} {u : X → ℕ} (h : ∀ x ∈ L.zipIdx, (g x).length ≤ u x.1) :
    (L.zipIdx.flatMap g).length ≤ (L.map u).sum := by
  conv_rhs => rw [← List.zipIdx_map_fst 0 L, List.map_map]
  rw [List.length_flatMap]; exact List.sum_le_sum h
theorem flat_most {L : List X} {g : X → List Y} (e : L.length ≤ a) (h : ∀ x ∈ L, (g x).length ≤ n) : (L.flatMap g).length ≤ a * n :=
  (Linking.Count.flat_le h).trans (Nat.mul_le_mul_right _ e)
def commonMost : Field G → ℕ
  | .sum _ x => x.size | .nonces => 128 * 64 | .list x => 128 * x.size | .echo _ _ _ x z => 128 * (x.size + z.size)
  | .word _ | .image _ | .clear _ => 2 ^ 18 | _ => 0
def ownMost (t : Task G) : Field G → ℕ
  | .deal b => t.dealers.length * (dealForm t b).size | .echo .. => 128 * 32 | .batched _ x => 128 * (Form.size [x] + 32)
  | .packed _ => 23068680 | _ => 0
variable [Programs.Fair G]
theorem got_le (x : Bool × Bool × ℕ) : (gotAt t j n x).length ≤ x.2.2 := (List.length_filter_le ..).trans (by simp)
def handed (t : Task G) (n : ℕ) (given : Bool → Party G → Vals) (j : Party G) : Bytes :=
  (vectors t n).flatMap fun x => pack [(x.2.1, (gotAt t j n x).length)] fun y => given x.1 j ((gotAt t j n x).getD y 0)
theorem given_bytes (h : t.Ok) (n : ℕ) (given : Bool → Party G → Vals) : (handed t n given j).length ≤ 23068680 := by
  have := Pk.reply_le h n
  have := got_le (t := t) (j := j) (n := n) (false, false, gives t false n)
  have := got_le (t := t) (j := j) (n := n) (true, false, gives t true n)
  have := got_le (t := t) (j := j) (n := n) (true, true, if n = 2 then (Packed.count t true).2 else 0)
  simp only [handed, vectors, List.flatMap_cons, List.flatMap_nil, List.length_append, Byte.pack_len, Form.size, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, MoulinHelped.width, List.length_nil, if_true, Bool.false_eq_true, if_false, long] at *
  split_ifs at * <;> omega
omit [Programs.Fair G] in
theorem cap_batch (B : Batch l) : l.task.cap.1 ≠ 2 := by obtain ⟨_, _, _, e⟩ := B; rw [e]; exact (by decide : 1 ≠ 2)
theorem guard_count (h : t.Ok) : (5640 + 8 * #t.signers) * t.attempts ≤ 6664 * 32 :=
  Nat.mul_le_mul (by have := (card_signers' h).2; omega) (tries_le h)
theorem deal_most (h : Fit l) : l.task.dealers.length * (dealForm l.task false).size ≤ 24100000 ∧ l.task.dealers.length * (dealForm l.task true).size ≤ 3900000 := by
  have key (b : Bool) : 8 * (l.task.dealers.length * (dealForm l.task b).size) ≤ 88 * (l.task.plan.count l.task b).1 + 46 * (l.task.plan.count l.task b).2 + 162 * 128 := by
    have := (width_pos h.ok).2 (cap_batch h.batch); have := length_dealers h.ok
    have e : l.task.dealers.length ≤ 2 * l.task.width ∧ l.task.width ≤ 128 := by unfold Task.width at *; omega
    have p (x : ℕ) : l.task.width * ceilDiv x l.task.width ≤ x + l.task.width := (Nat.mul_div_le ..).trans (by omega)
    have p₁ := p (l.task.plan.count l.task b).1; have p₂ := p (l.task.plan.count l.task b).2
    have s : 8 * (dealForm l.task b).size ≤ 44 * ceilDiv (l.task.plan.count l.task b).1 l.task.width + 23 * ceilDiv (l.task.plan.count l.task b).2 l.task.width + 14 := by
      simp [dealForm, Form.size, MoulinHelped.width]; omega
    have := Nat.mul_le_mul e.1 s
    nlinarith
  have := key false; have := key true; have := Byte.lengths_le h.ok; have := tries_le h.ok
  have := guard_count h.ok
  obtain ⟨S, x, K, e⟩ := h.batch
  simp only [Byte.count_eq, Byte.counts, show l.task.cap.1 = 1 by rw [e]; rfl] at *
  simp at *; omega
theorem fields_most (h : Fit l) : (l.fields.map commonMost).sum < 2 ^ 25 ∧ (l.fields.map (ownMost l.task)).sum < 2 ^ 25 := by
  have D := deal_most h
  unfold Link.fields; split_ifs
  · refine Linking.Keep.mem_getD (P := fun F => (F.map commonMost).sum < 2 ^ 25 ∧ (F.map (ownMost l.task)).sum < 2 ^ 25) ?_ (by simp)
    have := Byte.lengths_le h.ok; have := tries_le h.ok; have := Wire.groups_le (t := l.task) 2816
    have := Pk.lengths_le h.ok; have := guards_most h.ok; unfold Task.macCount at this
    obtain ⟨S, key, ⟨K, _ | o, u⟩, e⟩ := h.batch <;> generalize l.task = t at * <;> subst e <;>
    simp only [Task.rounds, checkRounds, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil,
      commonMost, ownMost, Form.size, MoulinHelped.width, List.sum_cons, List.sum_nil, IsEmpty.forall_iff, implies_true, and_true, Task.attempts,
      Bool.false_eq_true, if_true, if_false] at * <;>
    omega
  · refine Linking.Keep.mem_getD (P := fun F => (F.map commonMost).sum < 2 ^ 25 ∧ (F.map (ownMost l.task)).sum < 2 ^ 25) ?_ (by simp)
    have := h.tries; have := h.live; have := Nat.mul_le_mul (Nat.mul_le_mul_left 8 (card_signers' h.ok).2) h.live
    simp only [fastRounds, List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, commonMost, ownMost, Form.size, MoulinHelped.width,
      List.sum_cons, List.sum_nil, IsEmpty.forall_iff, implies_true, and_true, Bool.false_eq_true, if_true, if_false]
    omega
  · refine Linking.Keep.mem_getD (P := fun F => (F.map commonMost).sum < 2 ^ 25 ∧ (F.map (ownMost l.task)).sum < 2 ^ 25) ?_ (by simp)
    have := h.tries; have := h.live; have := Wire.groups_le (t := l.task) (1536 * l.attempts)
    simp only [onlineRounds, List.map_cons, List.map_nil, List.forall_mem_cons, List.not_mem_nil, commonMost, ownMost, Form.size, MoulinHelped.width,
      List.sum_cons, List.sum_nil, IsEmpty.forall_iff, implies_true, and_true, Bool.false_eq_true, if_true, if_false]
    omega
theorem common_bits (h : Fit l) (S : Shaped l y) (W : word.length ≤ 2 ^ 18) : 8 * (ByteBlame.formReply l y word given).common.length + 2 ≤ 2 ^ 28 := by
  have := (fields_most h).1
  have : (ByteBlame.formReply l y word given).common.length ≤ (l.fields.map commonMost).sum := sum_idx fun ⟨f, n⟩ e => by
    have head (j) (c : j ∈ f.senders l.task) {x L} (v : sentForm l j f = x :: L) : ((atN y j n).headD []).length ≤ x.1.size + x.2 := by
      rcases at_cases (i := j) S e with g | g
      · simp [g]
      · rw [v] at g; generalize atN y j n = z at g; cases g; exact (fills_length ‹_›).le
    have s := senders_le h (List.fst_mem_of_mem_zipIdx e)
    cases f <;> first | exact W | exact (Byte.pack_len ..).le | exact Nat.le_refl 0 | skip
    all_goals refine flat_most s fun j c => (head j c (if_neg (not_not.2 c))).trans ?_
    · rfl
    · rfl
    · simp only [Field.entry, Wire.form_append]; split_ifs <;> simp [Form.size]
  omega
theorem own_bits (h : Fit l) (S : Shaped l y) : 8 * ((ByteBlame.formReply l y word given).own j).length + 2 ≤ 2 ^ 28 := by
  have := (fields_most h).2
  have : ((ByteBlame.formReply l y word given).own j).length ≤ (l.fields.map (ownMost l.task)).sum := sum_idx fun ⟨f, n⟩ e => by
    by_cases pk : ∃ o, f = .packed o
    · obtain ⟨o, rfl⟩ := pk
      exact (congrArg List.length (List.flatMap_singleton ..)).trans_le (given_bytes h.ok o given)
    have q : f.sources l.task j = (f.senders l.task).filter (j ∈ f.targets l.task ·) := by cases f <;> first | rfl | exact (pk ⟨_, rfl⟩).elim
    dsimp only; rw [q]
    have s := (List.length_filter_le (fun i => decide (j ∈ f.targets l.task i)) _).trans (senders_le h (List.fst_mem_of_mem_zipIdx e))
    have tag (i) (c : i ∈ (f.senders l.task).filter (j ∈ f.targets l.task ·)) {x} (v : sentForm l i f = x :: (f.targets l.task i).map fun _ => ([], 32)) :
        ((atN y i n).getD ((f.targets l.task i).idxOf j + 1) []).length ≤ 32 := by
      rcases at_cases (i := i) S e with g | g
      · simp [g]
      · rw [v] at g; generalize atN y i n = z at g; cases g; rename_i g
        exact (fits_getD (List.forall₂_map_left_iff.1 g) (of_decide_eq_true (List.mem_filter.1 c).2)).bytes.le
    cases f <;> first | exact (pk ⟨_, rfl⟩).elim | exact (List.length_eq_zero_iff.2 (List.flatMap_eq_nil_iff.2 fun _ _ => rfl)).le | skip
    · refine flat_most (List.length_filter_le ..) fun i c => ?_
      rcases at_cases (i := i) S e with g | g
      · exact (congrArg (fun z : List Bytes => (z.getD _ []).length) g).trans_le (by simp)
      · rw [show sentForm l i _ = _ from if_neg (not_not.2 (List.mem_of_mem_filter c))] at g
        exact (fills_length (fits_getD (List.forall₂_map_left_iff.1 g) (of_decide_eq_true (List.mem_filter.1 c).2))).le
    · exact flat_most s fun i c => tag i c (if_neg (not_not.2 (List.mem_of_mem_filter c)))
    · refine flat_most s fun i c => ?_
      rename_i x
      have := tag i c (if_neg (not_not.2 (List.mem_of_mem_filter c)))
      have := Nat.mul_le_mul_right (MoulinHelped.width x.1) (Wire.groups_le (t := l.task) x.2)
      rw [List.length_append, Byte.pack_len]
      simp only [Field.piece, Form.size, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, atN] at *; omega
  omega
end MoulinHelped.Counted.Cheaters.Form
