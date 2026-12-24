import Refine.ChainRelay.Proof.Codes
/-! Lists that are changed at one place, and the smallest steps on states. -/
namespace Refine.ChainRelay.Spec
variable {C : Conf} {s : State} {now : ℕ}

theorem of_mem_modify {α : Type} {l : List α} {i : ℕ} {f : α → α} {x : α} (h : x ∈ l.modify i f) :
    x ∈ l ∨ ∃ y, l[i]? = some y ∧ x = f y := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  rw [List.length_modify] at hj
  by_cases e : i = j
  · subst e; exact .inr ⟨l[i], by simp [hj], by simp⟩
  · exact .inl (by simp [e])
theorem forall_modify {α : Type} {l : List α} {i : ℕ} {f : α → α} {P : α → Prop} (h : ∀ x ∈ l, P x)
    (hf : ∀ y, l[i]? = some y → P y → P (f y)) : ∀ x ∈ l.modify i f, P x := by
  intro x hx
  rcases of_mem_modify hx with hx | ⟨y, hy, rfl⟩
  · exact h x hx
  · exact hf y hy (h y (List.mem_of_getElem? hy))
theorem modify_map_same {α β : Type} {l : List α} {i : ℕ} {f : α → α} {g : α → β}
    (h : ∀ y, l[i]? = some y → g (f y) = g y) : (l.modify i f).map g = l.map g := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.length_map, List.length_modify] at h1
  by_cases e : i = j
  · subst e; simpa using h l[i] (by simp [h1])
  · simp [e]
theorem forall_set {α : Type} {l : List α} {i : ℕ} {y : α} {P : α → Prop} (h : ∀ x ∈ l, P x) (hy : P y) :
    ∀ x ∈ l.set i y, P x := fun x hx => (List.mem_or_eq_of_mem_set hx).elim (h x) (· ▸ hy)
theorem forall_getD {α : Type} {l : List α} {d : α} {P : α → Prop} (h : ∀ x ∈ l, P x) (hd : P d) (i : ℕ) :
    P (l.getD i d) := by
  rw [List.getD_eq_getElem?_getD]
  cases e : l[i]? with
  | none => exact hd
  | some y => exact h y (List.mem_of_getElem? e)
theorem mem_insertBy {α : Type} {b : α → α → Bool} {x y : α} {l : List α} : y ∈ insertBy b x l ↔ y = x ∨ y ∈ l :=
  List.mem_insertIdx List.findIdx_le_length
theorem foldl_keeps {α β : Type} {P : β → Prop} {f : β → α → β} {l : List α} (h : ∀ b, ∀ a ∈ l, P b → P (f b a)) :
    ∀ b, P b → P (l.foldl f b) := by
  induction l with
  | nil => exact fun _ hb => hb
  | cons a l ih => exact fun b hb => ih (fun b x hx => h b x (by simp [hx])) _ (h b a (by simp) hb)
theorem iterate_keeps {β : Type} {P : β → Prop} {f : β → β} (h : ∀ b, P b → P (f b)) : ∀ k b, P b → P (f^[k] b)
  | 0, _, hb => hb
  | k + 1, b, hb => iterate_keeps h k _ (h b hb)
theorem nodup_add {l : List ℕ} (h : l.Nodup) (p : ℕ) : (add l p).Nodup := by
  unfold add; split
  · exact h
  · exact List.nodup_append.2 ⟨h, by simp, fun a ha b hb e => ‹p ∉ l› (by simp at hb; exact hb ▸ e ▸ ha)⟩
theorem mem_add {l : List ℕ} {p q : ℕ} : q ∈ add l p ↔ q ∈ l ∨ q = p := by
  unfold add; split
  · exact ⟨.inl, fun h => h.elim id (· ▸ ‹p ∈ l›)⟩
  · simp
/-- Distinct numbers below n are at most n. -/
theorem length_le_of_nodup {l : List ℕ} {n : ℕ} (h : l.Nodup) (hl : ∀ x ∈ l, x < n) : l.length ≤ n := by
  simpa using (List.subperm_of_subset h (l₂ := List.range n) fun x hx => List.mem_range.2 (hl x hx)).length_le
theorem findIdx?_getElem {α : Type} {l : List α} {p : α → Bool} {k : ℕ} (h : l.findIdx? p = some k) :
    ∃ y, l[k]? = some y ∧ p y = true := by
  obtain ⟨hk, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  exact ⟨l[k], by simp [hk], hp⟩

/-- The invariant reads only these parts of the state. -/
theorem Ok.of {t : State} (h : Ok C s) (hp : t.peers = s.peers) (he : t.earned = s.earned)
    (hw : ∀ x ∈ t.wants, x.Ok C) (hk : ∀ k ∈ t.kept, k.Ok C) (ha : ∀ x ∈ t.waiting, x ∈ s.waiting) : Ok C t :=
  ⟨hp ▸ h.peers, hw, hk, fun x hx => hp ▸ h.waiting x (ha x hx), hp ▸ h.votes,
    fun y hy => he ▸ h.marks y (hp ▸ hy), he ▸ h.earned⟩
/-- A change of the peers that keeps their number. -/
theorem Ok.withPeers (h : Ok C s) {l : List Peer} (hl : l.length = s.peers.length)
    (hv : ∀ y ∈ l, (∀ v ∈ y.votes, v.Ok C) ∧ y.mark ≤ s.earned) : Ok C { s with peers := l } :=
  ⟨hl ▸ h.peers, h.wants, h.kept, fun x hx => hl ▸ h.waiting x hx, fun y hy => (hv y hy).1, fun y hy => (hv y hy).2,
    h.earned⟩
theorem Ok.each (h : Ok C s) : ∀ y ∈ s.peers, (∀ v ∈ y.votes, v.Ok C) ∧ y.mark ≤ s.earned :=
  fun y hy => ⟨h.votes y hy, h.marks y hy⟩
theorem Ok.onPeer (h : Ok C s) (p : ℕ) {f : Peer → Peer}
    (hf : ∀ y, (∀ v ∈ y.votes, v.Ok C) ∧ y.mark ≤ s.earned → (∀ v ∈ (f y).votes, v.Ok C) ∧ (f y).mark ≤ s.earned) :
    Ok C (s.onPeer p f) := h.withPeers (by simp) (forall_modify h.each fun y _ => hf y)
theorem Ok.withWants (h : Ok C s) {l : List Want} (hl : ∀ x ∈ l, x.Ok C) : Ok C { s with wants := l } :=
  h.of rfl rfl hl h.kept fun _ => id
theorem Ok.onWant (h : Ok C s) (w : ℕ) {f : Want → Want} (hf : ∀ x, s.wants[w]? = some x → x.Ok C → (f x).Ok C) :
    Ok C (s.onWant w f) := h.withWants (forall_modify h.wants hf)
theorem Want.ok_new (slot : Slot) : ({ slot } : Want).Ok C := by simp [Want.Ok]
theorem Ok.want (h : Ok C s) (w : ℕ) : (s.want w).Ok C := forall_getD h.wants (Want.ok_new _) w
theorem Ok.peer (h : Ok C s) (p : ℕ) : ∀ v ∈ (s.peer p).votes, v.Ok C :=
  forall_getD (P := fun y : Peer => ∀ v ∈ y.votes, v.Ok C) h.votes (by simp) p
theorem Want.Ok.onOffer {x : Want} (h : x.Ok C) (k : ℕ) {f : Offer → Offer}
    (hf : ∀ o, x.offers[k]? = some o → o.Ok C → (f o).Ok C ∧ (f o).peer = o.peer) : (x.onOffer k f).Ok C := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨forall_modify h1 fun o e ho => (hf o e ho).1, ?_, h3⟩
  show ((x.offers.modify k f).map (·.peer)).Nodup
  rwa [modify_map_same fun o e => (hf o e (h1 o (List.mem_of_getElem? e))).2]
/-- The announcer of an offer is a validator, and the empty offer names peer 0. -/
theorem Want.Ok.offer_lt {x : Want} (f : C.Fits) (h : x.Ok C) (k : ℕ) : (x.offer k).peer < C.n :=
  forall_getD (P := fun o : Offer => o.peer < C.n) (fun o ho => (h.1 o ho).1) (by exact f.n.1) k
theorem want_eq {w : ℕ} {x : Want} (h : s.wants[w]? = some x) : s.want w = x := by
  simp [State.want, List.getD_eq_getElem?_getD, h]
theorem peer_of_get {p : ℕ} {x : Peer} (h : s.peers[p]? = some x) : s.peer p = x := by
  simp [State.peer, List.getD_eq_getElem?_getD, h]

end Refine.ChainRelay.Spec
