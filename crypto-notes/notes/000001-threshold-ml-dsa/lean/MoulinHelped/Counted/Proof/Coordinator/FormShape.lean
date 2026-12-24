import MoulinHelped.Counted.Proof.Coordinator.FormDefs
import MoulinHelped.Counted.Proof.Coordinator.FormRep
import MoulinHelped.Counted.Proof.Programs.SeatPackLe
import MoulinHelped.Proof.CallFormAll
open MoulinHelped.ByteBlame MoulinHelped.Counted.Programs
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
variable {G : Setup} {v w : _root_.Cost.Val} {a b m m' m'' n s β π : ℕ}
  {l : Link G} {t : Task G} {i j : Party G} {f : Field G}
open MoulinHelped.Counted.Programs.Wire (Fine Neat neat_fields)

theorem news_nil (B : Batch l) : l.task.receiverList = [] := by obtain ⟨_, _, _, e⟩ := B; simp [e, Task.receiverList, Task.receivers]
theorem seats_eq (B : Batch l) : seats l.task = l.task.partyList := by rw [seats, news_nil B, List.append_nil]
theorem mem_olds : j ∈ t.partyList ↔ j ∈ t.parties := mem_sort _
theorem old_seats (h : j ∈ t.partyList) : j ∈ seats t := Wire.olds_sub h
def Slim : Field G → Prop
  | .ciphertexts a b | .echo _ a b .. => a.length ≤ 128 ∧ b.length ≤ 128 | .sum a _ | .toCoordinator a _ | .octets a => a.length ≤ 128 | _ => True
structure Fit (l : Link G) : Prop extends Fine l where (batch : Batch l) (taken : l.taken ≤ 32)
theorem fit_of (h : hl β l w) : Fit l := ⟨Wire.wl.fine h.1, h.2.1, h.1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2⟩
variable [Programs.Fair G]
theorem olds_le (h : t.Ok) : t.partyList.length ≤ 128 := by rw [Task.partyList, length_sort]; exact card_old h
theorem slim_fields (h : Fit l) : l.fields.length ≤ 4 ∧ ∀ f ∈ l.fields, Slim f := by
  have hO := olds_le h.ok; have hD := length_dealers h.ok
  have hR : (l.task.rounders.sort (· ≤ ·)).length ≤ 128 := by
    rw [length_sort]; exact (card_le_card (rounders_sub _)).trans (card_old h.ok)
  unfold Link.fields; split_ifs
  · refine Linking.Keep.mem_getD (P := fun F => F.length ≤ 4 ∧ ∀ f ∈ F, Slim f) ?_ (by simp)
    have hW := length_packSeats h.ok true
    have hH := (List.length_filter_le (fun x => decide (x ∉ l.task.signers)) l.task.partyList).trans hO
    obtain ⟨S, key, ⟨K, _ | o, u⟩, e⟩ := h.batch <;> rw [e] at hO hD hR hW hH ⊢ <;>
    simp only [Task.rounds, checkRounds, List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.forall_mem_cons,
      List.not_mem_nil, List.length_cons, List.length_nil, Slim, hO, hD, hR, hW, hH, and_self, IsEmpty.forall_iff, implies_true, and_true] <;>
    omega
  · refine Linking.Keep.mem_getD (P := fun F => F.length ≤ 4 ∧ ∀ f ∈ F, Slim f) ?_ (by simp)
    have := (card_signers' h.ok).2
    simp [fastRounds, Slim, this]
  · refine Linking.Keep.mem_getD (P := fun F => F.length ≤ 4 ∧ ∀ f ∈ F, Slim f) ?_ (by simp)
    simp only [onlineRounds, List.forall_mem_cons, List.not_mem_nil, List.length_cons, List.length_nil, Slim, hO, and_self, IsEmpty.forall_iff,
      implies_true, and_true]; omega
theorem senders_le (h : Fit l) (e : f ∈ l.fields) : (f.senders l.task).length ≤ 128 := by
  have u := (slim_fields h).2 f e; have := olds_le h.ok; have := length_dealers h.ok
  cases f <;> simp only [Field.senders, Slim, news_nil h.batch, List.append_nil, List.length_nil] at u ⊢ <;> omega
theorem targets_le (h : Fit l) (e : f ∈ l.fields) : (f.targets l.task i).length ≤ 128 := by
  have u := (slim_fields h).2 f e; have := olds_le h.ok
  cases f <;> simp only [Field.targets, Slim, List.length_nil] at u ⊢ <;> try omega
  exacts [List.length_erase_le.trans u.2, (List.length_filter_le ..).trans (length_deal h.ok _), List.length_erase_le.trans u.2,
    List.length_erase_le.trans this]
theorem partners_le (h : Fit l) : (l.task.partners i).length ≤ 128 := by
  have := olds_le h.ok; have := length_dealers h.ok
  unfold Task.partners; rw [news_nil h.batch, List.append_nil]; split_ifs <;> exact List.length_erase_le.trans (by omega)
theorem sent_le (h : Fit l) (e : f ∈ l.fields) : (sentForm l j f).length ≤ 129 := by
  have := targets_le (i := j) h e; have := partners_le (i := j) h; have := cands_le h.ok; have := audits_le h.ok
  unfold sentForm; cases f <;> dsimp only [packing] <;> split_ifs <;> simp [vectors] <;> omega
theorem sources_le (h : Fit l) (e : f ∈ l.fields) : (f.sources l.task j).length ≤ 128 := by
  unfold Field.sources; split; exacts [by simp, (List.length_filter_le ..).trans (senders_le h e)]
omit [Programs.Fair G]
theorem senders_seats (h : Fit l) (e : f ∈ l.fields) : f.senders l.task ⊆ seats l.task := Wire.senders_sub ((neat_fields h.toFine).1 f e)
theorem sources_seats (h : Fit l) (e : f ∈ l.fields) (u : j ∈ seats l.task) : f.sources l.task j ⊆ seats l.task := by
  unfold Field.sources; split; exacts [by simpa, List.Subset.trans (List.filter_subset_self _) (senders_seats h e)]
theorem sent_off (h : Fit l) (e : f ∈ l.fields) (u : j ∉ seats l.task) : sentForm l j f = [] := if_pos fun g => u (senders_seats h e g)
theorem sent_short (u : f matches .nonces ∨ f matches .octets _) : ∀ x ∈ sentForm l j f, x.1 = [] ∧ x.2 ≤ 192 := by
  intro x e
  cases f <;> simp at u <;> simp only [sentForm] at e <;> split_ifs at e <;> simp at e <;> aesop
theorem parts_off (h : Fit l) (u : j ∉ seats l.task) (y : Party G → Option Bytes) : ∀ x ∈ messages l y j, x.2 = [] := by
  intro x e
  unfold messages at e
  rcases q : (y j).bind (ByteBlame.parts l j) with _ | p <;> rw [q] at e
  · cases e
  · obtain ⟨d, -, q⟩ := Option.bind_eq_some_iff.1 q
    have F := Road.formed_of_parts q
    have := F.2 x e
    rw [sent_off h (F.1 ▸ List.mem_map_of_mem e) u] at this
    exact List.forall₂_nil_left_iff.1 this
theorem parts_short {d : Bytes} {p : ByteBlame.Parts G} (q : ByteBlame.parts l j d = some p) :
    ∀ x ∈ p, (x.1 matches .nonces ∨ x.1 matches .octets _) → ∀ y ∈ x.2, y.length ≤ 192 := by
  intro x e u y g
  have F := (Road.formed_of_parts q).2 x e
  obtain ⟨o, ho, rfl⟩ := List.mem_iff_getElem.1 g
  have p := F.get (F.length_eq ▸ ho) ho
  have := sent_short u _ (List.get_mem _ ⟨o, F.length_eq ▸ ho⟩)
  generalize (sentForm l j x.1).get _ = z at p this
  obtain ⟨z, z'⟩ := z; obtain ⟨rfl, _⟩ := this
  exact p.bytes.trans_le ‹_›
theorem first_messages (h : Fit l) (e : l.n = 0) (y : Party G → Option Bytes) : ∀ x ∈ (messages l y j)[0]?, x.1 = .nonces := by
  intro x u
  unfold messages at u
  rcases q : (y j).bind (ByteBlame.parts l j) with _ | p <;> rw [q] at u
  · cases u
  · obtain ⟨d, -, q⟩ := Option.bind_eq_some_iff.1 q
    have F := congrArg (·[0]?) (Road.formed_of_parts q).1
    obtain ⟨S, key, ⟨K, _ | o, z⟩, g⟩ := h.batch <;>
    simp only [List.getElem?_map, show p[0]? = some x from u, Link.fields, h.zero e, e, g, Task.rounds] at F <;>
    simpa using F
theorem got_off (u : j ∉ seats t) (x : Bool × Bool × ℕ) : gotAt t j n x = [] := List.filter_eq_nil_iff.2 fun g _ q => by
  refine u (old_seats (mem_olds.2 (packSeats_sub (x := x.1) ?_)))
  have q := of_decide_eq_true q
  split_ifs at q; exacts [opened_sub q, List.mem_rotate.1 (List.mem_of_mem_drop q)]
theorem formed_off (h : Fit l) (u : j ∉ seats l.task) (y : Party G → ByteBlame.Parts G) (word : Bytes) (given : Bool → Party G → MoulinMajority.Vals) :
    (ByteBlame.formReply l y word given).own j = [] := by
  refine List.flatMap_eq_nil_iff.2 fun ⟨f, n⟩ e => List.flatMap_eq_nil_iff.2 fun i g => ?_
  by_cases pk : ∃ o, f = .packed o
  · obtain ⟨o, rfl⟩ := pk
    exact List.flatMap_eq_nil_iff.2 fun x _ => by simp [got_off u, pack, Form.size, le]
  · exact (u (Wire.targets_sub ((neat_fields h.toFine).1 _ (List.fst_mem_of_mem_zipIdx e)) i
      ((Road.mem_sources fun o q => pk ⟨o, q⟩).1 g).2)).elim
theorem packed_at (h : Fit l) (e : .packed n ∈ l.fields) : (n = l.n + 1 ∧ l.n < 11) ∧ l.task.slots ≠ 0 := by
  refine ⟨?_, (neat_fields h.toFine).1 _ e⟩
  unfold Link.fields at e; split_ifs at e
  · obtain ⟨S, key, ⟨K, _ | o, z⟩, g⟩ := h.batch <;> rw [g] at e
    · exact (Linking.Keep.mem_getD (P := fun F => Field.packed n ∉ F) (by simp [Task.rounds, checkRounds]) (by simp) e).elim
    · generalize l.n = a at e
      by_cases q : a < 11
      · interval_cases a <;> simpa [Task.rounds] using e
      · obtain ⟨b, rfl⟩ : ∃ b, a = b + 11 := ⟨a - 11, by omega⟩
        simp only [Task.rounds, List.getD_cons_succ] at e
        exact (Linking.Keep.mem_getD (P := fun F => Field.packed n ∉ F) (by simp) (by simp) e).elim
  · exact (Linking.Keep.mem_getD (P := fun F => Field.packed n ∉ F) (by simp [fastRounds]) (by simp) e).elim
  · exact (Linking.Keep.mem_getD (P := fun F => Field.packed n ∉ F) (by simp [onlineRounds]) (by simp) e).elim
theorem spread_at (h : Fit l) {y x} (e : .batched y x ∈ l.fields) : l.fields = [.batched y x] ∧ x.2 ≤ 49152 := by
  revert y x
  unfold Link.fields; split_ifs
  · refine Linking.Keep.mem_getD (P := fun F => ∀ {y x}, Field.batched y x ∈ F → F = [.batched y x] ∧ x.2 ≤ 49152) ?_ (by simp)
    obtain ⟨S, key, ⟨K, _ | o, z⟩, g⟩ := h.batch <;> simp [g, Task.rounds, checkRounds]
  · exact Linking.Keep.mem_getD (P := fun F => ∀ {y x}, Field.batched y x ∈ F → F = [.batched y x] ∧ x.2 ≤ 49152) (by simp [fastRounds]) (by simp)
  · refine Linking.Keep.mem_getD (P := fun F => ∀ {y x}, Field.batched y x ∈ F → F = [.batched y x] ∧ x.2 ≤ 49152) ?_ (by simp)
    have := h.tries
    simp [onlineRounds]; omega
theorem values_off {p : ByteBlame.Parts G} (h : ∀ x ∈ p, x.2 = []) (q : Field G → Option Form) : p.values q = 0 := by
  unfold Parts.values
  rcases e : p.findSome? _ with _ | y
  · rfl
  · obtain ⟨x, g, e⟩ := List.exists_of_findSome?_eq_some e
    obtain ⟨z, -, rfl⟩ := Option.map_eq_some_iff.1 e
    rw [h x g]; exact Road.unpack_nil z
end MoulinHelped.Counted.Cheaters.Form
