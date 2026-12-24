import Refine.MoulinMajorityFull.Proof.CoordinatorBothRead
import Refine.MoulinMajorityFull.Proof.CoordinatorEarlyFirst
open MoulinMajority MoulinMajority.ByteBlame MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Both
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.ByteBlame.Road (Batch Fitted WordFits atN typed viewOf gots seedsAt lockAt)
open MoulinMajority.Linking.Keep (mem_olds)
open MoulinMajority.ByteBlame (sentForm)
open MoulinMajority.ByteBlame.Road (Fills at_fits cut_formed csOf' psOf)
open Refine.MoulinMajorityFull.Coordinator.Early (formed_eq not_sent fills_all)
variable {G : Setup} {t : MoulinMajority.Task G} {h : ByteBlame.RoundLog G} {l : Link G} {m : Party G → ByteBlame.Parts G} {i j : Party G} {word : Bytes}
  {given : Bool → Party G → Vals}

variable (hb : Packed l.task) (tr : l.attempts = 0) (hm : Fitted l m)
include hb tr
theorem fields_at : let t := l.task; let R := t.rounders.sort (· ≤ ·); let W := holders t true
    (l.n = 0 → l.fields = [.nonces, .octets R]) ∧ (l.n = 1 → l.fields = [.packed 2, .octets t.partyList, .word 64]) ∧
    (l.n = 2 → l.fields = [.packed 3, .echo "dealt" t.partyList W, .toCoordinator R [(true, 2816 * t.candidates)], .word 64]) ∧
    (l.n = 3 → l.fields = [.packed 4, .octets R, .toCoordinator W [(false, 40), (true, 40)]]) ∧ (l.n = 5 → l.fields = [.packed 6]) ∧
    (l.n = 6 → l.fields = [.sum t.dealers [(false, 256 * t.attempts)], .packed 7, .image (1536 * t.attempts)]) := by
  obtain ⟨S, key, K, k, w, e⟩ := hb.form
  refine ⟨fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_⟩ <;> rw [Link.fields, if_pos tr, n, e] <;> rfl
theorem packed_at {e} (u : Field.packed e ∈ l.fields) : e = l.n + 1 ∧ 1 ≤ l.n ∧ l.n ≤ 10 := by
  obtain ⟨S, key, K, k, w, ht⟩ := hb.form
  rw [Link.fields, if_pos tr, ht] at u
  generalize l.n = n at u ⊢
  rcases lt_or_ge n 18 with lt | ge
  · interval_cases n <;> simp [Task.rounds] at u <;> omega
  · rw [List.getD_eq_default _ _ (by simpa [Task.rounds] using ge)] at u; cases u
theorem piece_eq (len : l.n = h.length) {f} (u : f ∈ l.fields) (n) : Road.pieceAt l m ((boardAt l.task h l word).gives l.task m) j f n i =
    Road.pieceAt l m ((typed l.task h).gives l.task (l.n + 1) (bodies l.task m)) j f n i := by
  cases f <;> try rfl
  obtain ⟨rfl, a, b⟩ := packed_at hb tr u
  refine List.flatMap_congr fun x hx => ?_
  have one (y) (hy : y < (gotAt l.task j (l.n + 1) x).length) : (boardAt l.task h l word).gives l.task m x.1 j ((gotAt l.task j (l.n + 1) x).getD y 0) =
      (typed l.task h).gives l.task (l.n + 1) (bodies l.task m) x.1 j ((gotAt l.task j (l.n + 1) x).getD y 0) := by
    refine gives_eq hb a b len _ _ ?_
    have := List.mem_range.1 (List.mem_of_mem_filter (List.getElem_mem hy))
    rw [List.getD_eq_getElem _ _ hy]
    simp only [vectors, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    exacts [.inl this, .inl this, .inr (by dsimp only at this; split_ifs at this <;> omega)]
  refine Byte.pack_congr _ _ _ (fun y hy => ?_) fun y hy => ?_ <;> rw [Road.span_one] at hy <;> rw [one y] <;>
    (unfold span at hy; split_ifs at hy <;> simp_all)
theorem view_eq (len : l.n = h.length) (w) : ByteBlame.formReply l m word ((boardAt l.task h l w).gives l.task m) = viewOf l h m word := by
  unfold viewOf ByteBlame.formReply
  dsimp only
  congr 1
  funext j
  exact List.flatMap_congr fun ⟨f, n⟩ u => List.flatMap_congr fun i _ => piece_eq hb tr len (List.fst_mem_of_mem_zipIdx u) n
theorem bare_eq (len : l.n = h.length) : (boardAt l.task h l word).own l.task m j (fun f => !(f matches .echo ..)) =
    bareOwn l m ((typed l.task h).gives l.task (l.n + 1) (bodies l.task m)) j := by
  refine List.flatMap_congr fun ⟨f, n⟩ u => ?_
  have := fun i => piece_eq (i := i) (j := j) (m := m) (word := word) hb tr len (List.fst_mem_of_mem_zipIdx u) n
  cases f <;> first | rfl | exact List.flatMap_congr fun i _ => this i
include hm
theorem octets_eq (u : j ∈ l.task.parties) (n : l.n = 0 ∨ l.n = 1 ∨ l.n = 3) : (m j).octets = atN m j 1 := by
  have e := formed_eq (hm.formed u)
  obtain ⟨a, b, -, c, -⟩ := fields_at hb tr
  rcases n with n | n | n <;> rw [e] <;> simp [a, b, c, n, Parts.octets, List.zipIdx_cons]
theorem told_three (u : j ∈ l.task.parties) (n : l.n = 2) : ((m j).body l.task j).toCoordinator = MoulinMajority.unpack [(true, 2816 * l.task.candidates)] ((atN m j 2).headD []) := by
  rw [formed_eq (hm.formed u)]
  simp [(fields_at hb tr).2.2.1 n, Parts.body, Parts.toCoordinator, Parts.values, List.zipIdx_cons]
theorem told_four (u : j ∈ l.task.signers) (n : l.n = 3) : (m j).toCoordinator = MoulinMajority.unpack [(false, 40), (true, 40)] (atN m j 2).flatten := by
  have e := formed_eq (hm.formed (l.task.keepers_subset u))
  have c := (fields_at hb tr).2.2.2.1 n
  have s : j ∈ Field.senders l.task (.toCoordinator (holders l.task true) [(false, 40), (true, 40)]) := (mem_sort _).2 u
  have v := at_fits (n := 2) hb.batch hm (by simp [c, List.zipIdx_cons]) s
  rw [sentForm, if_neg (not_not.2 s)] at v
  rw [e]
  obtain ⟨y, ey⟩ : ∃ y, atN m j 2 = [y] := List.length_eq_one_iff.1 v.length_eq.symm
  simp [c, Parts.toCoordinator, Parts.values, List.zipIdx_cons, ey]
theorem octets_size (u : j ∈ l.task.parties) : (l.n = 0 → ∀ y ∈ atN m j 1, y.length = 192) ∧
    (l.n = 3 → j ∈ l.task.rounders → (atN m j 1).length = l.task.audits ∧ ∀ y ∈ atN m j 1, y.length = 64) := by
  obtain ⟨a, -, -, c, -⟩ := fields_at hb tr
  refine ⟨fun n => ?_, fun n r => ?_⟩
  · have e : (Field.octets (l.task.rounders.sort (· ≤ ·)), 1) ∈ l.fields.zipIdx := by simp [a n, List.zipIdx_cons]
    by_cases r : j ∈ (Field.octets (l.task.rounders.sort (· ≤ ·))).senders l.task
    · have v := at_fits hb.batch hm e r
      rw [sentForm, if_neg (not_not.2 r)] at v
      simp only [n, if_true] at v
      exact (fills_all v).2
    · rw [not_sent hm u e r]; nofun
  · have r' : j ∈ (Field.octets (l.task.rounders.sort (· ≤ ·))).senders l.task := (mem_sort _).2 r
    have v := at_fits (n := 1) hb.batch hm (by simp [c n, List.zipIdx_cons]) r'
    rw [sentForm, if_neg (not_not.2 r')] at v
    simp only [n, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false] at v
    exact fills_all v
theorem nonces_eq (n : l.n = 0) : (ByteBlame.formReply l m word given).common = (l.task.partyList.map fun j => (atN m j 0).headD []).flatten ∧
    ∀ y ∈ l.task.partyList.map fun j => (atN m j 0).headD [], y.length = 64 := by
  have a := (fields_at hb tr).1 n
  refine ⟨by simp [ByteBlame.formReply, a, List.zipIdx_cons, Field.senders, hb.batch.news, List.flatMap_def, atN], fun y u => ?_⟩
  obtain ⟨j, u', rfl⟩ := List.mem_map.1 u
  have c : j ∈ (Field.nonces (G := G)).senders l.task := List.mem_append_left _ u'
  have v := at_fits (n := 0) hb.batch hm (by simp [a, List.zipIdx_cons]) c
  rw [sentForm, if_neg (not_not.2 c)] at v
  generalize atN m j 0 = x at v ⊢
  obtain _ | ⟨v, _⟩ := v
  exact v.bytes
theorem bytes_first (n : l.n = 0) (w : WordFits l word) (u : j ∈ l.task.parties) : let v := ByteBlame.formReply l m word given
    ((l.cut v.common (v.own l.party)).getD ⟨[], []⟩).bytes j = (atN m j 0).headD [] := by
  have a := (fields_at hb tr).1 n
  intro v
  rw [cut_formed hb.batch hm w rfl rfl, Option.getD_some]
  obtain ⟨y, e⟩ := Road.listed_some (l := l) (m := m) (word := word) (ps := psOf l m given l.party) (f := .nonces) (j := j) (by simp [a]) trivial
    (List.mem_append_left _ (mem_olds.2 u))
  obtain ⟨k, b, -, -, rfl⟩ := Road.listed_spec e
  rw [Cut.bytes, e]
  obtain rfl : k = 0 := by simpa [a, List.zipIdx_cons] using b
  rfl
theorem word_seventh (n : l.n = 6) (w : WordFits l word) (X : Tables) : let v := ByteBlame.formReply l m word given
    (Early.took X l v).2.1.word = MoulinMajority.unpack [(true, 1536 * l.task.attempts)] (v.common.drop (Form.size [(false, 256 * l.task.attempts)])) := by
  have a := (fields_at hb tr).2.2.2.2.2 n
  intro v
  have e : v.common.drop (Form.size [(false, 256 * l.task.attempts)]) = word := by
    simp only [v, ByteBlame.formReply, a, List.zipIdx_cons, List.flatMap_cons, List.nil_append, List.zipIdx_nil, List.flatMap_nil, List.append_nil]
    exact List.drop_left' (Byte.pack_length _ _)
  rw [e]
  simp only [Early.took, Link.common, v, cut_formed hb.batch hm w rfl rfl, Option.getD_some]
  simp [Cut.find, csOf', a, List.zipIdx_cons, Road.csAt]
end Refine.MoulinMajorityFull.Coordinator.Both
