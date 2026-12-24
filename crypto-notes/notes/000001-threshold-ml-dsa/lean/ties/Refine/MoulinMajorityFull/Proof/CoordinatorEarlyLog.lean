import Refine.MoulinMajorityFull.Proof.CoordinatorEarlyLand
import Refine.MoulinMajorityFull.Proof.CoordinatorEarlyRunState
open MoulinMajority MoulinMajority.ByteBlame
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Early
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.ByteBlame.Road (Batch Fitted WordFits atN)
open MoulinMajority.Linking.Keep (mem_olds)
variable {G : Setup} {X : Tables} {t : MoulinMajority.Task G} {i : Party G} {parts : List Bytes} {h : ByteBlame.RoundLog G} {l l' : Link G}
  {p p' : PreCommit G (PrepResult G)} {log log' : List Point} {L L' : Log G}

structure Keeps (X : Tables) (log : List Point) (t : MoulinMajority.Task G) (parts : List Bytes) (h : ByteBlame.RoundLog G) (L : Log G) : Prop where
  (parts' : L.parts = parts) (privates : L.privates = h.map fun _ _ => none) (commons : L.commons = h.map (·.2.2.1.common)) (deal : 2 ≤ h.length → L.deal = t.rounds.getD 1 [])
  told : L.told = ([0, 1].take h.length).map fun n => t.partyList.map fun j => (h.octets n j).flatten
  sent : List.Forall₂ (fun y e => ∀ j, if j ∈ t.parties ∧ ∃ f ∈ e.1.fields, j ∈ f.senders t then
    ∃ d ∈ y j, Hashed X log (untagged (e.2.1 j)) d else y j = none) L.sent h
theorem Keeps.records (K : Keeps X log t parts h L) (two : 2 ≤ h.length) : Records X log (first t i parts) h L :=
  ⟨K.parts', K.privates, K.commons, K.deal two, by rw [K.told, List.take_of_length_le (by simpa using two)]; rfl, K.sent⟩
theorem Keeps.mono (K : Keeps X log t parts h L) (u : log ⊆ log') : Keeps X log' t parts h L :=
  ⟨K.parts', K.privates, K.commons, K.deal, K.told, K.sent.imp fun _ _ w j => by
    have := w j
    split_ifs at this ⊢
    exacts [this.imp fun _ v => ⟨v.1, hashed_mono v.2 u⟩, this]⟩
theorem keeps_first : Keeps X log t parts [] { parts := parts } := ⟨rfl, rfl, rfl, by simp, rfl, .nil⟩
theorem modify_last {α : Type} (f : α → α) (a : α) : ∀ L : List α, (L ++ [a]).modify L.length f = L ++ [f a]
  | [] => rfl
  | b :: L => congrArg (b :: ·) (modify_last f a L)
theorem Keeps.step (hb : Plain t) {m v r word} (K : Keeps X log t parts h L) (S : Stood X t i parts h l p)
    (S' : Stood X t i parts (h ++ [(l, m, v, r)]) l' p') (N : Noted X log t (boardAt l word) m (L.open l.fields) L') :
    Keeps X log t parts (h ++ [(l, m, v, r)]) (L'.landed (cargoAt t (l, m, v, r)) (boardAt l word).told) := by
  obtain ⟨d, hd, rfl⟩ := N
  have len := K.sent.length_eq
  obtain ⟨rfl, -, tr, fit', -⟩ := S'.each _ _ List.getElem?_concat_length
  dsimp only at tr fit'
  have n := S.n
  refine ⟨K.parts', by simp [Log.landed, Log.open, K.privates], by simp [Log.landed, Log.open, K.commons, cargoAt], fun two => ?_, ?_, ?_⟩
  · show (if L.sent.length = 1 then l.fields else L.deal) = _
    split_ifs with c
    · rw [Link.fields, if_pos tr, n, ← len, c]
    · exact K.deal (by simp at two; omega)
  · obtain ⟨a, b, -⟩ := fields_first hb tr
    have old (k) (u : k < h.length) (j) : RoundLog.octets (h ++ [(l, m, v, r)]) k j = h.octets k j := by
      rw [RoundLog.octets, List.getElem?_append_left u]; rfl
    have new (j) : RoundLog.octets (h ++ [(l, m, v, r)]) h.length j = (m j).octets := by
      rw [RoundLog.octets, List.getElem?_concat_length]; rfl
    have told := K.told
    rcases h with _ | ⟨e₀, _ | ⟨e₁, h⟩⟩
    · simp only [List.length_nil] at new
      simp only [Log.landed, Log.open, told, Board.told, boardAt, cargoAt, Board.held, a n, List.length_append]
      simp [List.findIdx?_cons, List.zipIdx_cons, List.filter_cons]
      exact fun j u => congrArg _ ((octets_eq hb tr fit' (mem_olds.1 u)).1 n).symm
    · simp only [List.length_singleton] at new old
      simp only [Log.landed, Log.open, told, Board.told, boardAt, cargoAt, Board.held, b n, List.length_append]
      simp [List.findIdx?_cons, List.zipIdx_cons, List.filter_cons]
      exact ⟨fun j _ => congrArg _ (old 0 (by omega) j).symm,
        fun j u => congrArg _ (((octets_eq hb tr fit' (mem_olds.1 u)).2.1 n).symm.trans (new j).symm)⟩
    · have : (L'' : Log G) → L''.told.length = 2 → ∀ c o, (L''.landed c o).told = L''.told := fun L'' e c o => by
        cases o <;> simp [Log.landed, e]
      rw [this _ (by show L.told.length = 2; simp [told])]
      show L.told = _
      rw [told, List.take_of_length_le (by simp), List.take_of_length_le (by simp)]
      simp only [List.map_cons, List.map_nil, old 0 (by simp), old 1 (by simp)]
  · show List.Forall₂ _ ((L.sent ++ [fun _ => none]).modify ((L.sent ++ [fun _ => none]).length - 1) _) _
    rw [List.length_append, List.length_singleton, Nat.add_sub_cancel, modify_last]
    refine List.rel_append K.sent (.cons (fun j => ?_) .nil)
    split_ifs with c c' c'
    · exact ⟨d j, rfl, hd j c.1 c.2⟩
    · exact (c' c).elim
    · exact (c c').elim
    · rfl
end Refine.MoulinMajorityFull.Coordinator.Early
