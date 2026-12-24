import Refine.ChainRelay.Proof.Codes
/-! An invariant on offers, votes, kept certificates and actions, for any grounds, and the small steps that keep it. -/
namespace Refine.ChainRelay.Spec.Src

/-- What no step changes in a remembered vote: message, subject, part and digest. -/
abbrev Core := Bytes × Bytes × Bytes × Bytes
def core (v : Vote) : Core := (v.message, v.subject, v.part, v.digest)
def cores (y : Peer) : List Core := y.votes.map core

/-- What is to hold of offers (by their fixed fields), of a peer's votes, of announcements and of actions. -/
structure Grounds where
  O : ℕ → Bytes → Bytes → Bytes → Shape → Prop
  V : ℕ → List Core → Prop
  K : Bytes → Bytes → Prop
  A : Action → Prop
  send : ∀ p m, A (.send p m)
  replay : ∀ p l c, V p l → c ∈ l → A (.replay p c.1)
  broadcast : ∀ a m, K a m → A (.broadcast a)

def Grounds.offer (G : Grounds) (o : Offer) : Prop := G.O o.peer o.subject o.frame o.digest o.shape
def Grounds.want (G : Grounds) (x : Want) : Prop := ∀ o ∈ x.offers, G.offer o
/-- The grounds on votes pass to fewer votes. -/
def Grounds.Loose (G : Grounds) : Prop := ∀ p l l', l' ⊆ l → G.V p l → G.V p l'

structure From (G : Grounds) (s : State) : Prop where
  wants : ∀ x ∈ s.wants, G.want x
  peers : ∀ p, G.V p (cores (s.peer p))
  kept : ∀ k ∈ s.kept, G.K k.announce k.message
  actions : ∀ a ∈ s.actions, G.A a

variable {C : Conf} {G : Grounds} {s : State} {now : ℕ}

theorem mem_modify {α : Type} {l : List α} {i : ℕ} {f : α → α} {x : α} (h : x ∈ l.modify i f) :
    x ∈ l ∨ ∃ y, l[i]? = some y ∧ x = f y := by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 h
  rw [List.getElem?_modify] at hj
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hj
  split
  · subst i; exact .inr ⟨y, hy, rfl⟩
  · exact .inl (List.mem_of_getElem? hy)
theorem mem_insertIdx {α : Type} {l : List α} {i : ℕ} {a x : α} (h : x ∈ l.insertIdx i a) : x = a ∨ x ∈ l := by
  by_cases hi : i ≤ l.length
  · exact (List.mem_insertIdx hi).1 h
  · rw [List.insertIdx_of_length_lt (by omega)] at h; exact .inr h
theorem map_modify {α β : Type} (g : α → β) (l : List α) (i : ℕ) {f : α → α} (hf : ∀ x, g (f x) = g x) :
    (l.modify i f).map g = l.map g := by
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_map, List.getElem?_modify]
  cases l[j]? with
  | none => rfl
  | some x => simp only [Option.map_eq_map, Option.map_some]; split <;> simp [hf]
theorem cores_onVote (y : Peer) (k : ℕ) {f : Vote → Vote} (hf : ∀ v, core (f v) = core v) :
    cores (y.onVote k f) = cores y := map_modify core _ k hf

theorem peer_onPeer (p q : ℕ) (f : Peer → Peer) :
    (s.onPeer p f).peer q = s.peer q ∨ (p = q ∧ (s.onPeer p f).peer q = f (s.peer q)) := by
  simp only [State.peer, State.onPeer, List.getD_eq_getElem?_getD, List.getElem?_modify]
  cases s.peers[q]? with
  | none => exact .inl rfl
  | some y => by_cases h : p = q <;> simp [h]
theorem peer_mapIdx (f : ℕ → Peer → Peer) (q : ℕ) : (s.peers.mapIdx f).getD q {} = s.peer q ∨
    (s.peers.mapIdx f).getD q {} = f q (s.peer q) := by
  simp only [State.peer, List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  cases s.peers[q]? <;> simp
theorem peer_map (f : Peer → Peer) (q : ℕ) : (s.peers.map f).getD q {} = s.peer q ∨
    (s.peers.map f).getD q {} = f (s.peer q) := by
  simp only [State.peer, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s.peers[q]? <;> simp
theorem peer_admit (p q : ℕ) : (s.admit p).peer q = s.peer q := by
  simp only [State.peer, State.admit, List.getD_eq_getElem?_getD, List.getElem?_append]
  split
  · rfl
  · rw [List.getElem?_eq_none (l := s.peers) (by omega), List.getElem?_replicate]; split <;> rfl
/-- The remembered parts depend on the cores alone. -/
theorem part_congr {t : State} {j : ℕ} (h : cores (t.peer j) = cores (s.peer j)) (subject : Bytes) :
    part t subject j = part s subject j := by
  have key : ∀ u : State, part u subject j = ((cores (u.peer j)).find? (·.2.1 = subject)).map (·.2.2) := fun u => by
    simp only [part, cores, List.find?_map, Option.map_map]; rfl
  rw [key, key, h]

namespace From
theorem want (h : From G s) (w : ℕ) : G.want (s.want w) := by
  unfold State.want
  rw [List.getD_eq_getElem?_getD]
  cases e : s.wants[w]? with
  | none => intro v hv; cases hv
  | some y => exact h.wants y (List.mem_of_getElem? e)
theorem onPeer (h : From G s) (p : ℕ) {f : Peer → Peer} (hf : ∀ y, G.V p (cores y) → G.V p (cores (f y))) :
    From G (s.onPeer p f) := by
  refine ⟨h.wants, fun q => ?_, h.kept, h.actions⟩
  rcases peer_onPeer (s := s) p q f with e | ⟨rfl, e⟩ <;> rw [e]
  exacts [h.peers q, hf _ (h.peers _)]
theorem onWant (h : From G s) (w : ℕ) {f : Want → Want} (hf : ∀ y, G.want y → G.want (f y)) : From G (s.onWant w f) := by
  refine ⟨fun x hx => ?_, h.peers, h.kept, h.actions⟩
  rcases mem_modify hx with hx | ⟨y, hy, rfl⟩
  · exact h.wants x hx
  · exact hf y (h.wants y (List.mem_of_getElem? hy))
theorem setWant (h : From G s) (w : ℕ) {x : Want} (hx : G.want x) : From G { s with wants := s.wants.set w x } := by
  refine ⟨fun y hy => ?_, h.peers, h.kept, h.actions⟩
  rcases List.mem_or_eq_of_mem_set hy with hy | rfl
  exacts [h.wants y hy, hx]
theorem setKept (h : From G s) {l : List Kept} (hl : ∀ k ∈ l, G.K k.announce k.message) : From G { s with kept := l } :=
  ⟨h.wants, h.peers, hl, h.actions⟩
theorem mapIdx (h : From G s) {f : ℕ → Peer → Peer} (hf : ∀ p y, G.V p (cores y) → G.V p (cores (f p y))) (p : ℕ) :
    G.V p (cores ((s.peers.mapIdx f).getD p {})) := by
  rcases peer_mapIdx (s := s) f p with e | e <;> rw [e]
  exacts [h.peers p, hf _ _ (h.peers p)]
theorem map (h : From G s) {f : Peer → Peer} (hf : ∀ p y, G.V p (cores y) → G.V p (cores (f y))) (p : ℕ) :
    G.V p (cores ((s.peers.map f).getD p {})) := by
  rcases peer_map (s := s) f p with e | e <;> rw [e]
  exacts [h.peers p, hf _ _ (h.peers p)]
theorem emit (h : From G s) {a : Action} (ha : G.A a) : From G (s.emit a) :=
  ⟨h.wants, h.peers, h.kept, fun b hb => by
    rcases List.mem_append.1 hb with hb | hb
    exacts [h.actions b hb, List.mem_singleton.1 hb ▸ ha]⟩
theorem count (h : From G s) (f : Counts → Counts) : From G (s.count f) := ⟨h.wants, h.peers, h.kept, h.actions⟩
theorem admit (h : From G s) (p : ℕ) : From G (s.admit p) :=
  ⟨h.wants, fun q => by rw [peer_admit]; exact h.peers q, h.kept, h.actions⟩
theorem mark (h : From G s) (p k : ℕ) : From G (s.mark p k) := h.onPeer p fun _ hy => hy
theorem turn (h : From G s) (x : Option ℕ) : From G { s with turn := x } := ⟨h.wants, h.peers, h.kept, h.actions⟩
theorem stepped (h : From G s) : From G s.stepped := ⟨h.wants, h.peers, h.kept, h.actions⟩
theorem refuse (h : From G s) (p : ℕ) (d : Bytes) : From G (refuse s p d) := (h.emit (G.send _ _)).count _
theorem drained (h : From G s) : From G (drained C s now) := by
  unfold Spec.drained; split
  exacts [h, ⟨h.wants, h.peers, h.kept, h.actions⟩]
theorem waiting (h : From G s) (l : List Waiting) : From G { s with waiting := l } :=
  ⟨h.wants, h.peers, h.kept, h.actions⟩
theorem foldl {α : Type} {f : State → α → State} (hf : ∀ t a, From G t → From G (f t a)) (l : List α)
    (h : From G s) : From G (l.foldl f s) := by
  induction l generalizing s with
  | nil => exact h
  | cons a l ih => exact ih (hf _ _ h)
end From

theorem Grounds.onOffer {k : ℕ} {x : Want} (h : G.want x) {f : Offer → Offer} (hf : ∀ o, G.offer o → G.offer (f o)) :
    G.want (x.onOffer k f) := by
  intro v hv
  rcases mem_modify hv with hv | ⟨u, hu, rfl⟩
  exacts [h v hv, hf u (h u (List.mem_of_getElem? hu))]
theorem offer_mem {x : Want} {k : ℕ} (hk : k < x.offers.length) : x.offer k ∈ x.offers := by
  simp [Want.offer, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]

end Refine.ChainRelay.Spec.Src
