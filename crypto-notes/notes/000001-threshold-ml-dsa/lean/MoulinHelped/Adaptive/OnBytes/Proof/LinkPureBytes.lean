-- Counterpart under static corruption: `MoulinHelped.Proof.LinkPureBytes`.
import MoulinHelped.Adaptive.OnBytes.Proof.ByteApart
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepInv
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Pure
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte MoulinHelped.Adaptive.OnBytes.Byte MoulinHelped.Adaptive.OnBytes.Linking.Keep
attribute [local instance] noBad
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ : Mach G}

abbrev Small (p : Bytes) : Prop := p.length < 2 ^ 100
theorem big {n : ℕ} (h : n < 2 ^ 200) : n < 2 ^ 2037 := h.trans_le (Nat.pow_le_pow_right (by decide) (by decide))
theorem enc_cons' {a a' : Bytes} {l l' : List Bytes} (h : a.length < 2 ^ 200) (h' : a'.length < 2 ^ 200)
    (e : encode (a :: l) = encode (a' :: l')) : a = a' ∧ encode l = encode l' := by
  have hp := big h; have hp' := big h'
  rw [encode_cons, encode_cons] at e
  simp only [List.cons_append, List.cons.injEq, List.append_assoc] at e
  obtain ⟨e1, e2⟩ := e
  have n1 : lenBytes a.length = lenBytes a'.length := by
    have := congrArg Fin.val e1
    simpa [Fin.val_ofNat, Nat.mod_eq_of_lt (lenBytes_lt hp), Nat.mod_eq_of_lt (lenBytes_lt hp')] using this
  rw [n1] at e2
  obtain ⟨e3, e4⟩ := List.append_inj e2 (by simp [le_length])
  have e5 := le_inj (n1 ▸ lt_lenBytes a.length) (lt_lenBytes a'.length) (List.reverse_injective e3)
  exact List.append_inj e4 (by omega)
theorem enc_cons {a a' : Bytes} {l l' : List Bytes} (h : Small a) (h' : Small a') (e : encode (a :: l) = encode (a' :: l')) :
    a = a' ∧ encode l = encode l' := enc_cons' (h.trans (by norm_num)) (h'.trans (by norm_num)) e
theorem lenBytes_mono {a b : ℕ} (h : a ≤ b) : lenBytes a ≤ lenBytes b := by
  unfold lenBytes
  have : (8 * a).log2 ≤ (8 * b).log2 := by rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right (by omega)
  omega
theorem enc_one {a a' : Bytes} (e : encode [a] = encode [a']) : a = a' := by
  rw [encode_cons, encode_cons, encode_nil, List.append_nil, List.append_nil] at e
  have l := congrArg List.length e
  simp only [List.length_cons, List.length_append, List.length_reverse, le_length, List.cons_append] at l
  have n : a.length = a'.length := by
    rcases le_total a.length a'.length with h | h <;> have := lenBytes_mono h <;> omega
  exact (List.append_inj' e n).2
theorem enc_len : ∀ {l : List Bytes}, (∀ p ∈ l, Small p) → (encode l).length ≤ l.length * 2 ^ 101
  | [], _ => by simp [encode_nil]
  | p :: l, h => by
    have a := lenBytes_lt (big ((h p (by simp)).trans (by norm_num)))
    have b := enc_len (l := l) fun q hq => h q (by simp [hq])
    have c : p.length < 2 ^ 100 := h p (by simp)
    rw [encode_cons]; simp only [List.length_cons, List.length_append, List.length_reverse, le_length]; omega
theorem enc_inj {l l' : List Bytes} (h : ∀ p ∈ l, Small p) (n : (encode l).length < 2 ^ 150 ∨ l.length < 2 ^ 40) (e : encode l = encode l') : l = l' := by
  refine encode_inj l l' (big ?_) e
  have := enc_len h
  omega
theorem small_of {p : Bytes} {n : ℕ} (h : p.length = n) (hn : n < 2 ^ 100 := by norm_num) : Small p := by rw [Small, h]; exact hn
theorem label_inj {w w' : String} (h : w ∈ labels) (h' : w' ∈ labels) (e : label w = label w') : w = w' :=
  List.inj_on_of_nodup_map labels_apart h h' e
theorem label_small : ∀ w ∈ labels, Small (label w) := by decide +kernel

variable (F : Firm k g s σ) (ne : ¬ Excused σ)
include F in
theorem hashed_length {w p y} (h : Hashed σ w p y) : y.length = 64 := by have := F.hashes _ h; simp only at this; rw [this]; simp
include F in
theorem hashed_fun {w p y y'} (h : Hashed σ w p y) (h' : Hashed σ w p y') : y = y' := (F.hashes _ h).trans (F.hashes _ h').symm
include ne in
theorem hashed_inj {w w' p p' y} (h : Hashed σ w p y) (h' : Hashed σ w' p' y) (hw : w ∈ labels := by decide) (hw' : w' ∈ labels := by decide) :
    w = w' ∧ encode p = encode p' := by
  have e : encode (label w :: p) = encode (label w' :: p') := by
    by_contra n; exact ne (.inr (.inl ⟨_, h, _, h', n, rfl⟩))
  obtain ⟨a, b⟩ := enc_cons (label_small w hw) (label_small w' hw') e
  exact ⟨label_inj hw hw' a, b⟩

variable {t : Task G} {i j : Party G}
theorem mem_on {ρ : ℕ} : j ∈ G.members ρ ↔ G.committee j = ρ := by simp [Setup.members]
theorem new_home (ht : t.Ok) (h : j ∈ t.receivers) : j ∉ t.parties := fun m => by
  cases t with
  | reshare S key ρ => exact ht.2.2.2.1 ((mem_on.1 h).symm.trans (mem_on.1 (ht.1 m)))
  | _ => simp [Task.receivers] at h
theorem new_on : t.receivers = ∅ ∨ ∃ ρ, t.receivers = G.members ρ := by cases t <;> simp [Task.receivers]
theorem mem_all : j ∈ t.partyList ++ t.receiverList ↔ j ∈ t.parties ∪ t.receivers := by simp [Task.partyList, Task.receiverList]
theorem all_nodup (ht : t.Ok) : (t.partyList ++ t.receiverList).Nodup := List.nodup_append.2 ⟨sort_nodup .., sort_nodup .., fun a m b m' e =>
  new_home ht (by simpa [Task.receiverList] using m') (by simpa [Task.partyList, e] using m)⟩
theorem number_inj (h : G.Fit) (ht : t.Ok) (hi : i ∈ t.parties ∪ t.receivers) (hj : j ∈ t.parties ∪ t.receivers) (e : t.number i = t.number j) : i = j := by
  have a := h.1 i; have b := h.1 j
  unfold Task.number at e
  split_ifs at e with c c' c'
  · rcases new_on (t := t) with n | ⟨ρ, n⟩
    · simp [n] at c
    · exact (h.2 ρ).1.injOn (by simpa [n] using c) (by simpa [n] using c') (by omega)
  · omega
  · omega
  · exact (h.2 _).1.injOn (ht.1 (by simpa [c] using hi)) (ht.1 (by simpa [c'] using hj)) e
theorem part_inj (h : G.Fit) (ht : t.Ok) (hi : i ∈ t.parties ∪ t.receivers) (hj : j ∈ t.parties ∪ t.receivers) (e : t.part i = t.part j) : i = j := by
  refine number_inj h ht hi hj ?_
  have a := h.1 i; have b := h.1 j
  unfold Task.part at e
  split_ifs at e with c
  · refine le_inj ?_ ?_ e <;> simp only [Task.number, c, notMem_empty, if_false] <;> omega
  · refine le_inj ?_ ?_ e <;> unfold Task.number <;> split_ifs <;> omega
theorem part_small : Small (t.part j) := by unfold Task.part Small; rw [le_length]; split_ifs <;> norm_num
variable {l : Link G}
theorem mem_others (ht : l.task.Ok) : j ∈ others l ↔ j ∈ l.task.parties ∪ l.task.receivers ∧ j ≠ l.party := by
  rw [others, Link.others, (all_nodup ht).mem_erase_iff, mem_all, and_comm]
theorem mem_targets (ht : l.task.Ok) : j ∈ targets l ↔ j ≠ l.party ∧ match l.task with
    | .keygen _ => l.party ∈ l.task.parties ∧ j ∈ l.task.parties | .batch .. => False
    | .reshare .. => l.party ∈ l.task.parties ∧ j ∈ l.task.receivers ∨ l.party ∈ l.task.receivers ∧ j ∈ l.task.parties ∪ l.task.receivers := by
  have n1 : l.task.partyList.Nodup := sort_nodup ..
  have n2 : l.task.receiverList.Nodup := sort_nodup ..
  have n3 := all_nodup ht
  have m1 (x) : x ∈ l.task.partyList ↔ x ∈ l.task.parties := by simp [Task.partyList]
  have m2 (x) : x ∈ l.task.receiverList ↔ x ∈ l.task.receivers := by simp [Task.receiverList]
  unfold targets; generalize l.task = t at *; rcases t with ρ | ⟨S, key, K, _ | k, w⟩ | ⟨S, key, ρ⟩ <;>
    simp only [Task.rounds, List.cons_append, List.getD_cons_zero, List.mem_flatMap, List.mem_filter, List.mem_cons, List.not_mem_nil,
      or_false, decide_eq_true_eq] <;> constructor
  · rintro ⟨f, ⟨rfl | rfl, a⟩, b⟩
    · simp [Field.targets] at b
    · simp only [Field.targets, Field.senders, n1.mem_erase_iff, m1] at a b; exact ⟨b.1, a, b.2⟩
  · rintro ⟨a, b, c⟩; exact ⟨_, ⟨.inr rfl, (m1 _).2 b⟩, n1.mem_erase_iff.2 ⟨a, (m1 _).2 c⟩⟩
  iterate 2
    · rintro ⟨f, ⟨rfl | rfl, a⟩, b⟩ <;> simp [Field.targets] at b
    · exact fun h => h.2.elim
  · rintro ⟨f, ⟨rfl | rfl | rfl, a⟩, b⟩
    · simp [Field.targets] at b
    · simp only [Field.targets, Field.senders, n2.mem_erase_iff, m1, m2] at a b; exact ⟨b.1, .inl ⟨a, b.2⟩⟩
    · simp only [Field.targets, Field.senders, n3.mem_erase_iff, mem_all, m2] at a b; exact ⟨b.1, .inr ⟨a, b.2⟩⟩
  · rintro ⟨a, ⟨b, c⟩ | ⟨b, c⟩⟩
    · exact ⟨_, ⟨.inr (.inl rfl), (m1 _).2 b⟩, n2.mem_erase_iff.2 ⟨a, (m2 _).2 c⟩⟩
    · exact ⟨_, ⟨.inr (.inr rfl), (m2 _).2 b⟩, n3.mem_erase_iff.2 ⟨a, mem_all.2 c⟩⟩
theorem target_mem (ht : l.task.Ok) (h : j ∈ targets l) : j ∈ l.task.parties ∪ l.task.receivers ∧ j ≠ l.party ∧ l.party ∈ l.task.parties ∪ l.task.receivers ∧ ¬ l.task matches .batch .. := by
  rw [mem_targets ht] at h
  rcases hl : l.task with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩ <;> rw [hl] at h <;> simp_all <;> tauto
theorem target_symm {l' : Link G} (ht : l.task.Ok) (e : l'.task = l.task) (h : l'.party ∈ targets l) : l.party ∈ targets l' := by
  rw [mem_targets ht] at h; rw [mem_targets (e ▸ ht), e]
  have n := new_home (j := l'.party) ht
  rcases hl : l.task with ρ | ⟨S, key, K⟩ | ⟨S, key, ρ⟩ <;> rw [hl] at h n <;> simp only [mem_union] at h ⊢ <;> tauto
end MoulinHelped.Adaptive.OnBytes.Linking.Pure
