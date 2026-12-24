import Refine.MoulinMajorityFull.Proof.LinkIs
import Refine.MoulinMajorityFull.Proof.LinkPadsStream
import Refine.MoulinMajorityFull.Proof.QuorumLoops
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

omit X in
theorem secret_default_vec (w : secret.Wipe (alloc.vec.Vec U8)) :
    secret.Secret.Insts.CoreDefaultDefault.default (alloc.vec.Vec.Insts.CoreDefaultDefault U8) w = ok (alloc.vec.Vec.new U8) := by
  simp [secret.Secret.Insts.CoreDefaultDefault.default, alloc.vec.Vec.Insts.CoreDefaultDefault.default]
omit X in
theorem new_eq (l : link.line.Line) (c : alloc.sync.Arc quorum.Quorum) (p : Usize)
    (keys : alloc.sync.Arc (secret.Secret (alloc.vec.Vec U8))) :
    link.Link.new l c p keys = ok (link.Link.mk l c p keys (Array.repeat 64#usize 0#u8) (Array.repeat 64#usize 0#u8)
      1#usize (alloc.vec.Vec.new U8) (alloc.vec.Vec.new U8) link.CLOSED 0#u64 none) := by
  unfold link.Link.new Pair.Insts.CoreDefaultDefault.default
  simp only [secret_default_vec, bind_tc_ok]
  rfl

omit X in
theorem dealer_of_partner {t : MoulinMajority.Task G} (ht : t.Ok) {p q : ℕ} {i j : Party G} (hp : partyOfPlace t p = some j)
    (hq : partyOfPlace t q = some i) (hj : j ∈ t.partners i) : q < dealersEnd t ∨ p < dealersEnd t ∨ t.slots ≠ 0 := by
  unfold partyOfPlace at hp hq
  rw [List.getElem?_eq_some_iff] at hp hq
  obtain ⟨hp', rfl⟩ := hp
  obtain ⟨hq', rfl⟩ := hq
  unfold Task.partners at hj
  split_ifs at hj with hi
  · exact hi.imp (dealersEnd_parties ht hq').2 .inr
  · exact .inr (.inl ((dealersEnd_parties ht hp').2 (List.mem_of_mem_erase hj)))

omit X in
theorem placeParty_eq {t : MoulinMajority.Task G} {p : ℕ} (d : Party G) (hp : p < (allParties t).length) :
    placeParty t p d = (allParties t)[p] := by
  simp [placeParty, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]
omit X in
theorem partyOfPlace_get {t : MoulinMajority.Task G} {p : ℕ} (hp : p < (allParties t).length) :
    partyOfPlace t p = some (allParties t)[p] := by
  simp [partyOfPlace, allParties] at hp ⊢
omit X in
theorem place_of {x : link.Link} {H : Here G} {s : Stage} (hx : LinkIs x H s) :
    ∃ h : x.place.val < (allParties H.l.task).length, (allParties H.l.task)[x.place.val] = H.l.party := by
  have := hx.place
  unfold partyOfPlace at this
  rw [List.getElem?_eq_some_iff] at this
  exact this

structure LinkFits (t : MoulinMajority.Task G) : Prop where
  (ok : G.Ok) (task : t.Ok) (points : NewPoints t) (small : Small t)

def keyRuns (H : Here G) (j : Party G) : Bytes :=
  if j ∈ H.l.task.partners H.l.party then (X.prfOf (H.keys j) "run" (H.l.sid :: (H.l.ends j).map H.l.task.part)).read 0 64 else []

def toldOf (H : Here G) (j : Party G) : Bytes :=
  (X.gOf "key" (H.runs j :: H.l.sid :: (H.l.ends j).map (le 2 ∘ H.l.task.number))).read 0 192

omit X in
theorem olds_not_new {t : MoulinMajority.Task G} (ht : t.Ok) {j : Party G} (hj : j ∈ t.parties) : j ∉ t.receivers := by
  intro hn
  cases t with
  | keygen ρ => simp [Task.receivers] at hn
  | batch S k K => simp [Task.receivers] at hn
  | reshare S k ρ =>
    have h1 : G.committee j = k.committee := by
      have := ht.1 hj
      exact (Finset.mem_filter.1 this).2
    have h2 : G.committee j = ρ := by simpa [Task.receivers, Setup.members] using hn
    exact ht.2.2.2.1 (h2.symm.trans h1)
omit X in
theorem new_on {t : MoulinMajority.Task G} {j : Party G} (hj : j ∈ t.receivers) : ∃ ρ, j ∈ G.members ρ ∧ t.receivers ⊆ G.members ρ := by
  cases t with
  | keygen ρ => simp [Task.receivers] at hj
  | batch S k K => simp [Task.receivers] at hj
  | reshare S k ρ => exact ⟨ρ, by simpa [Task.receivers] using hj, by simp [Task.receivers]⟩
omit X in
theorem number_strictMono (ok : G.Ok) {t : MoulinMajority.Task G} (ht : t.Ok) {p q : ℕ} (hp : p < (allParties t).length)
    (hq : q < (allParties t).length) (hpq : p < q) : t.number (allParties t)[p] < t.number (allParties t)[q] := by
  have so : t.partyList.Pairwise (· < ·) := (Finset.sortedLT_sort t.parties).pairwise
  have sn : t.receiverList.Pairwise (· < ·) := (Finset.sortedLT_sort t.receivers).pairwise
  have mo : ∀ k (hk : k < t.partyList.length), t.partyList[k] ∈ t.parties := fun k hk => (Finset.mem_sort _).1 (List.getElem_mem hk)
  have mn : ∀ k (hk : k < t.receiverList.length), t.receiverList[k] ∈ t.receivers := fun k hk => (Finset.mem_sort _).1 (List.getElem_mem hk)
  have hl : (allParties t).length = t.partyList.length + t.receiverList.length := by simp [allParties]
  unfold allParties at *
  rw [List.length_append] at hp hq
  by_cases a : q < t.partyList.length
  · rw [List.getElem_append_left (i := p) (by omega), List.getElem_append_left (i := q) a]
    have ip := mo p (by omega); have iq := mo q a
    simp only [Task.number, if_neg (olds_not_new ht ip), if_neg (olds_not_new ht iq)]
    exact (ok.2 t.committee).1 (ht.1 ip) (ht.1 iq) (List.pairwise_iff_getElem.1 so _ _ _ _ hpq)
  · rw [List.getElem_append_right (i := q) (by omega)]
    have iq := mn (q - t.partyList.length) (by omega)
    by_cases b : p < t.partyList.length
    · rw [List.getElem_append_left (i := p) b]
      have ip := mo p b
      simp only [Task.number, if_neg (olds_not_new ht ip), if_pos iq]
      have := (ok.1 t.partyList[p]).2
      have := (ok.1 t.receiverList[q - t.partyList.length]).1
      omega
    · rw [List.getElem_append_right (i := p) (by omega)]
      have ip := mn (p - t.partyList.length) (by omega)
      simp only [Task.number, if_pos ip, if_pos iq]
      obtain ⟨ρ, hρ, hs⟩ := new_on iq
      have := (ok.2 ρ).1 (hs ip) (hs iq) (List.pairwise_iff_getElem.1 sn _ _ _ _ (by omega))
      omega
omit X in
theorem number_lt_iff (ok : G.Ok) {t : MoulinMajority.Task G} (ht : t.Ok) {p q : ℕ} (hp : p < (allParties t).length)
    (hq : q < (allParties t).length) : t.number (allParties t)[p] < t.number (allParties t)[q] ↔ p < q := by
  refine ⟨fun h => ?_, number_strictMono ok ht hp hq⟩
  by_contra c
  rcases (not_lt.1 c).lt_or_eq with d | d
  · exact lt_asymm h (number_strictMono ok ht hq hp d)
  · subst d; exact lt_irrefl _ h

end Refine.MoulinMajorityFull
