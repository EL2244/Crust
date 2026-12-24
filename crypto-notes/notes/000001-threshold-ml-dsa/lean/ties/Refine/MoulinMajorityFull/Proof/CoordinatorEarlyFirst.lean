import Refine.MoulinMajorityFull.Proof.CoordinatorEarlyEval
import Refine.MoulinMajorityFull.Proof.CoordinatorEarlyPlain
import MoulinMajority.Proof.CallFormAll
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Early
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.ByteBlame (sentForm)
open MoulinMajority.ByteBlame.Road (Batch Fitted WordFits Fills atN at_fits cut_formed csOf' psOf)
open MoulinMajority.Linking.Keep (mem_olds)
variable {G : Setup} {l : Link G} {m : Party G → ByteBlame.Parts G} {i j : Party G} {word : Bytes}

theorem piece_of_flatten {n : ℕ} : ∀ {L : List Bytes}, (∀ y ∈ L, y.length = n) → ∀ c, (L.flatten.drop (n * c)).take n = L.getD c []
  | [], _, _ => by simp
  | a :: L, h, 0 => by simp [List.take_left' (h a (by simp))]
  | a :: L, h, c + 1 => by
    rw [List.flatten_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (h a (by simp))]
    exact piece_of_flatten (fun y u => h y (by simp [u])) c
theorem pieces_of_flatten {n : ℕ} {L : List Bytes} (h : ∀ y ∈ L, y.length = n) : pieces (.replicate L.length n) L.flatten = L :=
  Byte.pieces_flatten _ _ (by
    induction L with
    | nil => exact .nil
    | cons a L ih => exact .cons (h a (by simp)) (ih fun y u => h y (by simp [u])))
theorem sixties_flatten {L : List Bytes} (h : ∀ y ∈ L, y.length = 64) : sixties L.flatten = L := by
  have : L.flatten.length = 64 * L.length := by
    induction L with
    | nil => rfl
    | cons a L ih => rw [List.flatten_cons, List.length_append, h a (by simp), ih fun y u => h y (by simp [u]), List.length_cons]; omega
  rw [sixties, this, show (64 * L.length + 63) / 64 = L.length by omega, pieces_of_flatten h]
theorem fills_all {n k : ℕ} {x : List Bytes} (h : List.Forall₂ Fills (.replicate k ([], n)) x) : x.length = k ∧ ∀ y ∈ x, y.length = n := by
  refine ⟨by simpa using h.length_eq.symm, fun y u => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.getElem_of_mem u
  have := h.get (by rwa [h.length_eq]) hc
  simp only [List.get_eq_getElem, List.getElem_replicate] at this
  exact this.bytes
theorem getD_idxOf {β : Type} (f : Party G → β) (d : β) {L : List (Party G)} (u : j ∈ L) : (L.map f).getD (L.idxOf j) d = f j := by
  have k := List.idxOf_lt_length_of_mem u
  rw [List.getD_eq_getElem _ _ (by simpa using k)]; simp

theorem formed_eq (h : Road.Formed l j (m j)) : m j = l.fields.zipIdx.map fun y => (y.1, atN m j y.2) := by
  refine List.ext_getElem? fun n => ?_
  rw [List.getElem?_map, List.getElem?_zipIdx, ← h.1, List.getElem?_map, Option.map_map, Option.map_map]
  simp only [Function.comp_def, zero_add, atN]
  cases (m j)[n]? <;> rfl
theorem not_sent (h : Fitted l m) (u : j ∈ l.task.parties) {f n} (e : (f, n) ∈ l.fields.zipIdx) (c : j ∉ f.senders l.task) : atN m j n = [] := by
  have F := h.formed u
  have := F.2 _ (F.at e)
  unfold sentForm at this
  rw [if_pos c] at this
  exact List.forall₂_nil_left_iff.1 this
variable (hb : Plain l.task) (tr : l.attempts = 0) (h : Fitted l m)
include hb tr
theorem fields_first : let t := l.task; let R := t.rounders.sort (· ≤ ·); let K := t.attempts
    (l.n = 0 → l.fields = [.nonces, .octets R]) ∧ (l.n = 1 → l.fields = [.deal false, .deal true, .octets t.partyList, .word 64]) ∧
    (l.n = 2 → l.fields = [.sum t.dealers [(false, 62716 * K)], .echo "dealt" t.partyList t.partyList, .toCoordinator R [(true, 5632 * K)], .word 64]) ∧
    (l.n = 3 → l.fields = [.sum t.dealers [(false, 3136 * K)], .octets R, .toCoordinator t.partyList [(false, 40), (true, 40)], .image (1536 * K)]) := by
  obtain ⟨S, key, K, e⟩ := hb.form
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_⟩ <;> rw [Link.fields, if_pos tr, n, e] <;> rfl
include h
theorem octets_eq (u : j ∈ l.task.parties) : (l.n = 0 → (m j).octets = atN m j 1) ∧ (l.n = 1 → (m j).octets = atN m j 2) ∧
    (l.n = 3 → (m j).octets = atN m j 1) := by
  have e := formed_eq (h.formed u)
  obtain ⟨a, b, -, c⟩ := fields_first hb tr
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_⟩ <;> rw [e] <;> simp [a, b, c, n, Parts.octets, List.zipIdx_cons]
theorem told_eq (u : j ∈ l.task.parties) : (l.n = 2 → (m j).toCoordinator = MoulinMajority.unpack [(true, 5632 * l.task.attempts)] ((atN m j 2).headD [])) ∧
    (l.n = 3 → (m j).toCoordinator = MoulinMajority.unpack [(false, 40), (true, 40)] (atN m j 2).flatten) := by
  have e := formed_eq (h.formed u)
  obtain ⟨-, -, b, c⟩ := fields_first hb tr
  refine ⟨fun n => ?_, fun n => ?_⟩
  · rw [e]; simp [b n, Parts.toCoordinator, Parts.values, List.zipIdx_cons]
  · have v := at_fits (f := .toCoordinator l.task.partyList [(false, 40), (true, 40)]) (n := 2) hb.batch h (by simp [c n, List.zipIdx_cons]) (mem_olds.2 u)
    rw [sentForm, if_neg (not_not.2 (show j ∈ Field.senders l.task (.toCoordinator l.task.partyList _) from mem_olds.2 u))] at v
    rw [e]
    obtain ⟨y, ey⟩ : ∃ y, atN m j 2 = [y] := List.length_eq_one_iff.1 v.length_eq.symm
    simp [c n, Parts.toCoordinator, Parts.values, List.zipIdx_cons, ey]
theorem octets_size (u : j ∈ l.task.parties) : (l.n = 0 → ∀ y ∈ atN m j 1, y.length = 192) ∧
    (l.n = 3 → j ∈ l.task.rounders → (atN m j 1).length = l.task.attempts ∧ ∀ y ∈ atN m j 1, y.length = 64) := by
  obtain ⟨a, -, -, c⟩ := fields_first hb tr
  refine ⟨fun n => ?_, fun n r => ?_⟩
  · have e : (Field.octets (l.task.rounders.sort (· ≤ ·)), 1) ∈ l.fields.zipIdx := by simp [a n, List.zipIdx_cons]
    by_cases r : j ∈ (Field.octets (l.task.rounders.sort (· ≤ ·))).senders l.task
    · have v := at_fits hb.batch h e r
      rw [sentForm, if_neg (not_not.2 r)] at v
      simp only [n, if_true] at v
      exact (fills_all v).2
    · rw [not_sent h u e r]; nofun
  · have r' : j ∈ (Field.octets (l.task.rounders.sort (· ≤ ·))).senders l.task := (mem_sort _).2 r
    have v := at_fits (n := 1) hb.batch h (by simp [c n, List.zipIdx_cons]) r'
    rw [sentForm, if_neg (not_not.2 r')] at v
    simp only [n, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false] at v
    exact hb.audits ▸ fills_all v
theorem nonces_eq (n : l.n = 0) : (ByteBlame.formReply l m word).common = (l.task.partyList.map fun j => (atN m j 0).headD []).flatten ∧
    ∀ y ∈ l.task.partyList.map fun j => (atN m j 0).headD [], y.length = 64 := by
  have a := (fields_first hb tr).1 n
  refine ⟨by simp [ByteBlame.formReply, a, List.zipIdx_cons, Field.senders, hb.batch.news, List.flatMap_def, atN], fun y u => ?_⟩
  obtain ⟨j, u', rfl⟩ := List.mem_map.1 u
  have c : j ∈ (Field.nonces (G := G)).senders l.task := List.mem_append_left _ u'
  have v := at_fits (n := 0) hb.batch h (by simp [a, List.zipIdx_cons]) c
  rw [sentForm, if_neg (not_not.2 c)] at v
  generalize atN m j 0 = x at v ⊢
  obtain _ | ⟨v, _⟩ := v
  exact v.bytes
theorem bytes_first (n : l.n = 0) (w : WordFits l word) (u : j ∈ l.task.parties) : let v := ByteBlame.formReply l m word
    ((l.cut v.common (v.own l.party)).getD ⟨[], []⟩).bytes j = (atN m j 0).headD [] := by
  have a := (fields_first hb tr).1 n
  intro v
  rw [cut_formed hb.batch h w rfl rfl, Option.getD_some]
  obtain ⟨y, e⟩ := Road.listed_some (l := l) (m := m) (word := word) (ps := psOf l m 0 l.party) (f := .nonces) (j := j) (by simp [a]) trivial
    (List.mem_append_left _ (mem_olds.2 u))
  obtain ⟨k, b, -, -, rfl⟩ := Road.listed_spec e
  rw [Cut.bytes, e]
  obtain rfl : k = 0 := by simpa [a, List.zipIdx_cons] using b
  rfl
theorem word_fourth (n : l.n = 3) (w : WordFits l word) (X : Tables) : let v := ByteBlame.formReply l m word
    (took X l v).2.1.word = MoulinMajority.unpack [(true, 1536 * l.task.attempts)] (v.common.drop (Form.size [(false, 3136 * l.task.attempts)])) := by
  have a := (fields_first hb tr).2.2.2 n
  intro v
  have e : v.common.drop (Form.size [(false, 3136 * l.task.attempts)]) = word := by
    simp only [v, ByteBlame.formReply, a, List.zipIdx_cons, List.flatMap_cons, List.nil_append, List.zipIdx_nil, List.flatMap_nil, List.append_nil]
    exact List.drop_left' (Byte.pack_length _ _)
  rw [e]
  simp only [took, Link.common, v, cut_formed hb.batch h w rfl rfl, Option.getD_some]
  simp [Cut.find, csOf', a, List.zipIdx_cons, Road.csAt]
end Refine.MoulinMajorityFull.Coordinator.Early
