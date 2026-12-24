import Refine.ChainRelay.Proof.Bounded
/-! Steps that send no Fill and no announcement, and leave credit, waiting asks and fresh offers no greater. -/
namespace Refine.ChainRelay.Spec.Tally
variable {C : Conf} {s t u : State} {now : ℕ}

/-- Neither an announcement nor a Fill nor a refusal. -/
def plain : Action → Bool
  | .broadcast _ => false
  | .send _ m => !Tagged 0x82 [] m && !Tagged 0x83 [] m
  | _ => true
def purse (y : Peer) : ℕ × ℕ × ℕ := (y.credit, y.mark, y.cycle)

structure Calm (s t : State) : Prop where
  actions : ∃ a, t.actions = s.actions ++ a ∧ ∀ x ∈ a, plain x
  money : ∀ p, purse (t.peer p) = purse (s.peer p)
  earned : t.earned = s.earned
  kept : t.kept ⊆ s.kept
  waiting : t.waiting.Sublist s.waiting

def freshIn (p : ℕ) (x : Want) : ℕ := x.offers.countP fun o => o.peer = p ∧ o.fresh
def asks (p : ℕ) (l : List Action) : ℕ := l.countP (·.sendsTo p 0x81 [])
/-- The asks that went to p, and those that its fresh offers may still draw. -/
def pot (s : State) (p : ℕ) : ℕ := asks p s.actions + (s.wants.map (freshIn p)).sum
/-- What stays fixed of an offer: slot, peer, digest and shape. -/
abbrev Card := Slot × ℕ × Bytes × Shape
def cardsOf (x : Want) : List Card := x.offers.map fun o => (x.slot, o.peer, o.digest, o.shape)
def cards (l : List Want) : List Card := l.flatMap cardsOf
/-- Each Ask among the actions l' stands among l, or has the length that one of the offers c allows. -/
def Short (c : List Card) (l l' : List Action) : Prop := ∀ p a, .send p a ∈ l' → Tagged 0x81 [] a → .send p a ∈ l ∨
  ∃ x ∈ c, a.length ≤ 17 + x.2.2.1.length + (x.2.2.2.signers.length + 7) / 8 + 8 * x.2.2.2.signers.length
structure Quiet (s t : State) : Prop extends Calm s t where
  down : ∀ p, pot t p ≤ pot s p
  cards : cards t.wants ⊆ cards s.wants
  short : Short (Tally.cards s.wants) s.actions t.actions

theorem Short.trans {c d : List Card} {l m n : List Action} (a : Short c l m) (b : Short d m n) (h : d ⊆ c) :
    Short c l n := fun p x hx ht => (b p x hx ht).elim (fun h => a p x h ht) fun ⟨y, hy, e⟩ => .inr ⟨y, h hy, e⟩
theorem Calm.refl (s : State) : Calm s s := ⟨⟨[], by simp⟩, fun _ => rfl, rfl, fun _ h => h, .refl _⟩
theorem Calm.trans (a : Calm s t) (b : Calm t u) : Calm s u := by
  obtain ⟨x, e, h⟩ := a.actions
  obtain ⟨y, e', h'⟩ := b.actions
  exact ⟨⟨x ++ y, by rw [e', e, List.append_assoc], fun z hz => (List.mem_append.1 hz).elim (h z) (h' z)⟩,
    fun p => (b.money p).trans (a.money p), b.earned.trans a.earned, fun _ h => a.kept (b.kept h), b.waiting.trans a.waiting⟩
theorem Quiet.refl (s : State) : Quiet s s := ⟨.refl s, fun _ => le_rfl, fun _ h => h, fun _ _ h _ => .inl h⟩
theorem Quiet.trans (a : Quiet s t) (b : Quiet t u) : Quiet s u :=
  ⟨a.toCalm.trans b.toCalm, fun p => (b.down p).trans (a.down p), fun _ h => a.cards (b.cards h), a.short.trans b.short a.cards⟩

/-- The slot y has no more fresh offers than x, and no other offers. -/
def Thin (y x : Want) : Prop := (∀ p, freshIn p y ≤ freshIn p x) ∧ cardsOf y ⊆ cardsOf x
def Less (l m : List Want) : Prop := (∀ p, (l.map (freshIn p)).sum ≤ (m.map (freshIn p)).sum) ∧ cards l ⊆ cards m
theorem Thin.refl (x : Want) : Thin x x := ⟨fun _ => le_rfl, fun _ h => h⟩
theorem Less.refl (l : List Want) : Less l l := ⟨fun _ => le_rfl, fun _ h => h⟩

theorem purse_peer (s : State) (p : ℕ) : purse (s.peer p) = (s.peers.map purse).getD p (purse {}) := by
  simp only [State.peer, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s.peers[p]? <;> rfl

/-- A step that adds the plain actions a. -/
theorem Calm.of {a : List Action} (ha : t.actions = s.actions ++ a) (hp : ∀ x ∈ a, plain x)
    (hm : t.peers.map purse = s.peers.map purse) (he : t.earned = s.earned) (hk : t.kept ⊆ s.kept)
    (hw : t.waiting.Sublist s.waiting) : Calm s t :=
  ⟨⟨a, ha, hp⟩, fun p => by rw [purse_peer, purse_peer, hm], he, hk, hw⟩
/-- A step that adds no action. -/
theorem Quiet.of (ha : t.actions = s.actions) (hm : t.peers.map purse = s.peers.map purse) (he : t.earned = s.earned)
    (hk : t.kept ⊆ s.kept) (hw : t.waiting.Sublist s.waiting) (hf : Less t.wants s.wants) : Quiet s t :=
  ⟨.of (a := []) (by simp [ha]) (by simp) hm he hk hw, fun p => by have := hf.1 p; simp only [pot, ha]; omega, hf.2,
    fun _ _ h _ => .inl (ha ▸ h)⟩

theorem map_modify {α β : Type} (g : α → β) (f : α → α) (h : ∀ x, g (f x) = g x) (l : List α) (i : ℕ) :
    (l.modify i f).map g = l.map g := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih => cases i <;> simp [h, ih]
theorem sum_modify {α : Type} (g : α → ℕ) (f : α → α) (c : ℕ) (h : ∀ x, g (f x) ≤ g x + c) (l : List α) (i : ℕ) :
    ((l.modify i f).map g).sum ≤ (l.map g).sum + c := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
    cases i with
    | zero => have := h x; simp; omega
    | succ i => have := ih i; simp at this ⊢; omega
theorem sum_map_le {α : Type} (g : α → ℕ) (f : α → α) (h : ∀ x, g (f x) ≤ g x) (l : List α) :
    ((l.map f).map g).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih => have := h x; simp only [List.map_cons, List.sum_cons]; omega
theorem sum_sublist {α : Type} (g : α → ℕ) {l m : List α} (h : l.Sublist m) : (l.map g).sum ≤ (m.map g).sum := by
  induction h with
  | slnil => simp
  | cons x _ ih => simp only [List.map_cons, List.sum_cons]; omega
  | cons_cons x _ ih => simp only [List.map_cons, List.sum_cons]; omega
theorem countP_modify {α : Type} (g : α → Bool) (f : α → α) (h : ∀ x, g (f x) → g x) (l : List α) (i : ℕ) :
    (l.modify i f).countP g ≤ l.countP g := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
    cases i with
    | zero => have := h x; simp only [List.modify_zero_cons, List.countP_cons]; split <;> simp_all
    | succ i => have := ih i; simp only [List.modify_succ_cons, List.countP_cons]; omega

theorem mem_modify {α : Type} {f : α → α} {l : List α} {i : ℕ} {y : α} (h : y ∈ l.modify i f) :
    y ∈ l ∨ ∃ x, l[i]? = some x ∧ y = f x := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  have hj' : j < l.length := by simpa using hj
  rw [List.getElem_modify]; split
  · rename_i c; subst c; exact .inr ⟨l[i], List.getElem?_eq_getElem hj', rfl⟩
  · exact .inl (List.getElem_mem _)
theorem Less.sublist {l m : List Want} (h : l.Sublist m) : Less l m :=
  ⟨fun _ => sum_sublist _ h, fun _ hc => let ⟨x, hx, e⟩ := List.mem_flatMap.1 hc; List.mem_flatMap.2 ⟨x, h.subset hx, e⟩⟩
theorem Less.map {f : Want → Want} (h : ∀ x, Thin (f x) x) (l : List Want) : Less (l.map f) l :=
  ⟨fun p => sum_map_le _ f (fun x => (h x).1 p) l, fun _ hc => by
    obtain ⟨y, hy, e⟩ := List.mem_flatMap.1 hc
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact List.mem_flatMap.2 ⟨x, hx, (h x).2 e⟩⟩
theorem Less.modify {f : Want → Want} (l : List Want) (w : ℕ) (h : ∀ x, l[w]? = some x → Thin (f x) x) :
    Less (l.modify w f) l := by
  refine ⟨fun p => ?_, fun _ hc => ?_⟩
  · induction l generalizing w with
    | nil => simp
    | cons y l ih =>
      cases w with
      | zero => have := (h y rfl).1 p; simpa using this
      | succ w => have := ih w h; simpa using this
  · obtain ⟨y, hy, e⟩ := List.mem_flatMap.1 hc
    rcases mem_modify hy with hy | ⟨x, hx, rfl⟩
    · exact List.mem_flatMap.2 ⟨y, hy, e⟩
    · exact List.mem_flatMap.2 ⟨x, List.mem_of_getElem? hx, (h x hx).2 e⟩
theorem thin_onOffer (x : Want) (k : ℕ) {f : Offer → Offer}
    (h : ∀ o, (f o).peer = o.peer ∧ (f o).digest = o.digest ∧ (f o).shape = o.shape ∧ ((f o).fresh → o.fresh)) :
    Thin (x.onOffer k f) x :=
  ⟨fun p => countP_modify _ f (fun o => by
      have := h o; simp only [this.1, decide_eq_true_eq]; exact fun c => ⟨c.1, this.2.2.2 c.2⟩) ..,
    by rw [show cardsOf (x.onOffer k f) = cardsOf x from map_modify _ f (fun o => by
      obtain ⟨a, b, c, -⟩ := h o; rw [a, b, c]) ..]⟩

theorem Quiet.onPeer (s : State) (p : ℕ) {f : Peer → Peer} (h : ∀ y, purse (f y) = purse y) : Quiet s (s.onPeer p f) :=
  .of rfl (map_modify _ _ h ..) rfl (fun _ h => h) (.refl _) (.refl _)
theorem Quiet.onWant (s : State) (w : ℕ) {f : Want → Want} (h : ∀ x, Thin (f x) x) : Quiet s (s.onWant w f) :=
  .of rfl rfl rfl (fun _ h => h) (.refl _) (.modify _ _ fun x _ => h x)
theorem Quiet.count (s : State) (f : Counts → Counts) : Quiet s (s.count f) :=
  .of rfl rfl rfl (fun _ h => h) (.refl _) (.refl _)
theorem Quiet.mark (s : State) (p k : ℕ) : Quiet s (s.mark p k) := .onPeer s p fun _ => rfl
theorem Quiet.stepped (s : State) : Quiet s s.stepped := .of rfl rfl rfl (fun _ h => h) (.refl _) (.refl _)
theorem Quiet.deliver (s : State) (p : ℕ) (m : Bytes) : Quiet s (s.emit (.deliver p m)) :=
  ⟨.of (a := [_]) rfl (by simp [plain]) rfl rfl (fun _ h => h) (.refl _),
    fun q => by simp [pot, asks, State.emit, Action.sendsTo], fun _ h => h, fun _ _ h _ => .inl (by simpa [State.emit] using h)⟩
theorem admit_peer (s : State) (p q : ℕ) : (s.admit p).peer q = s.peer q := by
  simp only [State.admit, State.peer, List.getD_eq_getElem?_getD, List.getElem?_append, List.getElem?_replicate]
  split
  · rfl
  · rw [List.getElem?_eq_none (by omega)]; split <;> rfl
theorem Quiet.admit (s : State) (p : ℕ) : Quiet s (s.admit p) :=
  ⟨⟨⟨[], by simp [State.admit]⟩, fun q => by rw [admit_peer], rfl, fun _ h => h, .refl _⟩, fun _ => le_rfl,
    fun _ h => h, fun _ _ h _ => .inl h⟩
theorem tagged_cons {a b : ℕ} {l : Bytes} : Tagged a [] (byte b :: l) = (byte a == byte b) := by
  simp [Tagged, List.isPrefixOf]
theorem Quiet.drained (s : State) : Quiet s (drained C s now) := by
  unfold Spec.drained; split
  · exact .refl s
  · exact .of rfl rfl rfl (fun _ h => h) (.refl _) (.refl _)
theorem Quiet.fewer {l : List Waiting} (h : l.Sublist s.waiting) : Quiet s { s with waiting := l } :=
  .of rfl rfl rfl (fun _ h => h) h (.refl _)
theorem Quiet.foldl {α : Type} {f : State → α → State} (h : ∀ s x, Quiet s (f s x)) (l : List α) (s : State) :
    Quiet s (l.foldl f s) := by
  induction l generalizing s with
  | nil => exact .refl s
  | cons x l ih => exact (h s x).trans (ih _)

end Refine.ChainRelay.Spec.Tally
