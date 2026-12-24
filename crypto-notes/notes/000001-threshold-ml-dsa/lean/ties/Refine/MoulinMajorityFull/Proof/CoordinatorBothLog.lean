import Refine.MoulinMajorityFull.Proof.CoordinatorBothRunState
import Refine.MoulinMajorityFull.Proof.CoordinatorEarlyLog
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Both
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinMajority.ByteBlame.Road (Batch Fitted WordFits atN typed viewOf gots seedsAt lockAt)
open MoulinMajority.Linking.Keep (mem_olds)
open Refine.MoulinMajorityFull.Coordinator.Early (first hashed_mono modify_last)
variable {G : Setup} {X : Tables} {t : MoulinMajority.Task G} {i : Party G} {parts : List Bytes} {h : ByteBlame.RoundLog G} {l l' : Link G}
  {p p' : PreCommit G (PrepResult G)} {log log' : List Point} {L L' : Log G}

abbrev Sent' (X : Tables) (log : List Point) (t : MoulinMajority.Task G) (h : ByteBlame.RoundLog G) (L : Log G) : Prop :=
  List.Forall₂ (fun y e => ∀ j, if j ∈ t.parties ∧ ∃ f ∈ e.1.fields, j ∈ f.senders t then
    ∃ d ∈ y j, Hashed X log (untagged (e.2.1 j)) d else y j = none) L.sent h
theorem Sent'.mono (K : Sent' X log t h L) (u : log ⊆ log') : Sent' X log' t h L := K.imp fun _ _ w j => by
  have := w j
  split_ifs at this ⊢
  exacts [this.imp fun _ v => ⟨v.1, hashed_mono v.2 u⟩, this]
structure Keeps (X : Tables) (log : List Point) (t : MoulinMajority.Task G) (parts : List Bytes) (h : ByteBlame.RoundLog G) (n : ℕ) (L : Log G) : Prop where
  (parts' : L.parts = parts) (privates : L.privates = privatesOf t (h.take n)) (commons : L.commons = (h.take n).map (·.2.2.1.common))
  (deal : 2 ≤ h.length → L.deal = t.rounds.getD 1 [])
  told : L.told = ([0, 1].take n).map fun n => t.partyList.map fun j => (h.octets n j).flatten
  sent : Sent' X log t h L
theorem Keeps.logged {n} (hb : Packed t) (K : Keeps X log t parts h n L) (two : 2 ≤ h.length) (u : n = h.length ∨ n = 2 ∧ h.length = 3) :
    Logged X log (Early.first t i parts) h L :=
  ⟨K.parts', K.deal two, ⟨n, u.imp_right fun u => ⟨hb.ok.packed, u⟩, K.commons, K.privates⟩,
    by rw [K.told, List.take_of_length_le (by simp; omega)]; rfl, K.sent⟩
theorem Keeps.mono {n} (K : Keeps X log t parts h n L) (u : log ⊆ log') : Keeps X log' t parts h n L :=
  ⟨K.parts', K.privates, K.commons, K.deal, K.told, K.sent.mono u⟩
theorem keeps_first : Keeps X log t parts [] 0 { parts := parts } := ⟨rfl, rfl, rfl, by simp, rfl, .nil⟩
theorem Keeps.noted {m v r b} (K : Keeps X log t parts h h.length L) (S : Stood X t i parts h l p) (F : b.fields = l.fields)
    (N : Noted X log t b m (L.open l.fields) L') : Keeps X log t parts (h ++ [(l, m, v, r)]) h.length L' := by
  obtain ⟨d, hd, rfl⟩ := N
  have len := K.sent.length_eq
  refine ⟨K.parts', by rw [List.take_left' rfl]; simpa [Log.open] using K.privates, by rw [List.take_left' rfl]; simpa [Log.open] using K.commons, fun two => ?_, ?_, ?_⟩
  · show (if L.sent.length = 1 then l.fields else L.deal) = _
    split_ifs with c
    · rw [Link.fields, if_pos S.attempts, S.n, S.task, ← len, c]
    · exact K.deal (by simp at two; omega)
  · refine K.told.trans (List.map_congr_left fun k u => ?_)
    have : k < h.length := by rcases h with _ | ⟨_, _ | _⟩ <;> simp at u ⊢ <;> omega
    simp only [RoundLog.octets, List.getElem?_append_left this]
  · show List.Forall₂ _ ((L.sent ++ [fun _ => none]).modify ((L.sent ++ [fun _ => none]).length - 1) _) _
    rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, modify_last]
    refine List.rel_append K.sent (.cons (fun j => ?_) .nil)
    simp only [Board.Awaits, F] at hd ⊢
    split_ifs with c
    exacts [⟨d j, rfl, hd j c.1 c.2⟩, rfl]
theorem Keeps.landed (hb : Packed t) {m v r word} (K : Keeps X log t parts (h ++ [(l, m, v, r)]) h.length L)
    (S' : Stood X t i parts (h ++ [(l, m, v, r)]) l' p') : Keeps X log t parts (h ++ [(l, m, v, r)]) (h ++ [(l, m, v, r)]).length
      (L.landed (cargoAt t h (l, m, v, r)) (boardAt t h l word).told fun j => if t.slots ≠ 0 ∧ 2 ≤ L.commons.length ∧ j ∈ t.parties then
        some ((boardAt t h l word).own t m j fun f => !(f matches .echo ..)) else none) := by
  obtain ⟨rfl, n, tr, fit', -⟩ := S'.at List.getElem?_concat_length
  dsimp only at n tr fit'
  have cm := K.commons; have pv := K.privates
  rw [List.take_left' rfl] at cm pv
  refine ⟨K.parts', ?_, by simp [Log.landed, cm, cargoAt], K.deal, ?_, K.sent⟩
  · rw [List.take_length, privatesOf, map_prefix fun h e n j => if l.task.slots ≠ 0 ∧ 2 ≤ n ∧ j ∈ l.task.parties then
      some (bareOwn e.1 e.2.1 ((typed l.task h).gives l.task (n + 1) (bodies l.task e.2.1)) j) else none]
    have be (j) := bare_eq (l := l) (m := m) (j := j) (word := word) hb tr n
    rw [n] at be
    simp only [Log.landed, pv, cm, List.length_map]
    exact congrArg₂ (· ++ [·]) rfl (funext fun j => by rw [← be j]; rfl)
  · obtain ⟨a, b, -⟩ := fields_at hb tr
    have new (j) : RoundLog.octets (h ++ [(l, m, v, r)]) h.length j = (m j).octets := by
      rw [RoundLog.octets, List.getElem?_concat_length]; rfl
    have told := K.told
    rcases h with _ | ⟨e₀, _ | ⟨e₁, h⟩⟩
    · simp only [List.length_nil] at new
      simp only [Log.landed, told, Board.told, boardAt, cargoAt, Board.held, a n, List.length_append]
      simp [List.findIdx?_cons, List.zipIdx_cons, List.filter_cons]
      exact fun j u => congrArg _ (octets_eq hb tr fit' (mem_olds.1 u) (.inl n)).symm
    · simp only [List.length_singleton] at new
      simp only [Log.landed, told, Board.told, boardAt, cargoAt, Board.held, b n, List.length_append]
      simp [List.findIdx?_cons, List.zipIdx_cons, List.filter_cons]
      exact fun j u => congrArg _ ((octets_eq hb tr fit' (mem_olds.1 u) (.inr (.inl n))).symm.trans (new j).symm)
    · have : (L'' : Log G) → L''.told.length = 2 → ∀ c o w, (L''.landed c o w).told = L''.told := fun L'' e c o w => by
        cases o <;> simp [Log.landed, e]
      rw [this _ (by simp [told]), told, List.take_of_length_le (by simp), List.take_of_length_le (by simp)]
theorem Keeps.whole {n} (hb : Packed t) (S : Stood X t i parts h l p) (two : 2 ≤ n) (u : n = h.length ∨ n + 1 = h.length) (K : Keeps X log t parts h n L) :
    L.Whole t := by
  have len := K.sent.length_eq
  obtain ⟨e, he⟩ : ∃ e, h[0]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have cl : L.commons.length = n := by rw [K.commons, List.length_map, List.length_take]; omega
  refine ⟨by omega, by omega, by rw [cl, K.privates, privatesOf]; simp; omega, ?_, by
    rw [K.told, List.take_of_length_le (by simpa using two)]; simp [Task.partyList], K.deal (by omega)⟩
  obtain ⟨rfl, n0, tr, fit', word, -, ev, -⟩ := S.at he
  obtain ⟨a, b⟩ := nonces_eq (word := word) (given := (typed e.1.task (h.take 0)).gives e.1.task (e.1.n + 1) (bodies e.1.task e.2.1)) hb tr fit' n0
  rw [K.commons, List.headD_eq_head?_getD, List.head?_map, List.head?_eq_getElem?, List.getElem?_take_of_lt (by omega), he, Option.map_some,
    Option.getD_some, ev, viewOf, a, List.length_flatten, List.map_congr_left b]
  simp [Task.partyList, mul_comm, Function.comp_def]
end Refine.MoulinMajorityFull.Coordinator.Both
