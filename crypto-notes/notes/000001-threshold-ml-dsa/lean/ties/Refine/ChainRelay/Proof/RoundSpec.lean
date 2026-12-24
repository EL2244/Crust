import Refine.ChainRelay.Proof.Ok
/-! What the steps of a round leave as it was, in the specification. -/
namespace Refine.ChainRelay.Round
open Spec
variable {C : Conf} {s t u : State} {now : ℕ}

theorem take_fold {α β : Type} (g : β → α → β) (l : List α) (b : β) {i : ℕ} (hi : i < l.length) :
    (l.take (i + 1)).foldl g b = g ((l.take i).foldl g b) l[i] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.foldl_append]; rfl

theorem map_modify {α β : Type} (g : α → β) (f : α → α) (l : List α) (i : ℕ) (h : ∀ x, g (f x) = g x) :
    (l.modify i f).map g = l.map g := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_map, List.getElem_modify]; split <;> simp [h]

/-- The wanted slots, the waiting asks, the number of votes of each peer and the counter are as they were. -/
structure Keeps (s t : State) : Prop where
  wants : t.wants = s.wants
  waiting : t.waiting = s.waiting
  votes : t.peers.map (·.votes.length) = s.peers.map (·.votes.length)
  step : t.step = s.step

theorem Keeps.refl (s : State) : Keeps s s := ⟨rfl, rfl, rfl, rfl⟩
theorem Keeps.trans (a : Keeps s t) (b : Keeps t u) : Keeps s u :=
  ⟨b.wants.trans a.wants, b.waiting.trans a.waiting, b.votes.trans a.votes, b.step.trans a.step⟩
theorem Keeps.peers (a : Keeps s t) : t.peers.length = s.peers.length := by simpa using congrArg List.length a.votes
theorem keeps_onPeer (s : State) (p : ℕ) (f : Peer → Peer) (h : ∀ y, (f y).votes.length = y.votes.length) :
    Keeps s (s.onPeer p f) := ⟨rfl, rfl, map_modify _ _ _ _ h, rfl⟩
theorem keeps_mark (s : State) (p k : ℕ) : Keeps s (s.mark p k) := keeps_onPeer s p _ fun _ => rfl
/-- Each peer has fewer than 2^62 votes. -/
def Few (s : State) : Prop := ∀ y ∈ s.peers, y.votes.length < 2 ^ 62
theorem few_of {s t : State} (e : t.peers.map (·.votes.length) = s.peers.map (·.votes.length)) (h : Few s) : Few t := by
  intro y hy
  have : y.votes.length ∈ s.peers.map (·.votes.length) := e ▸ List.mem_map_of_mem hy
  obtain ⟨z, hz, e'⟩ := List.mem_map.1 this
  exact e' ▸ h z hz
theorem Keeps.few (a : Keeps s t) (h : Few s) : Few t := few_of a.votes h

theorem keeps_pin (subject : Bytes) (j : ℕ) : Keeps s (pin C s now subject j) ∧ (pin C s now subject j).actions = s.actions := by
  unfold pin
  split
  · split
    · exact ⟨keeps_onPeer _ _ _ fun y => by simp [Peer.onVote], rfl⟩
    · exact ⟨.refl _, rfl⟩
  · exact ⟨.refl _, rfl⟩

theorem find_modify {α : Type} (p : α → Bool) {β : Type} (g : α → β) (f : α → α) (hp : ∀ x, p (f x) = p x)
    (hg : ∀ x, g (f x) = g x) (l : List α) (i : ℕ) : ((l.modify i f).find? p).map g = (l.find? p).map g := by
  induction l generalizing i with
  | nil => simp
  | cons x l ih =>
    cases i with
    | zero => simp only [List.modify_zero_cons, List.find?_cons, hp]; split <;> simp [hg]
    | succ i => simp only [List.modify_succ_cons, List.find?_cons]; split <;> simp [ih]

theorem peer_onPeer (s : State) (p q : ℕ) (f : Peer → Peer) :
    (s.onPeer p f).peer q = if p = q ∧ q < s.peers.length then f (s.peer q) else s.peer q := by
  simp only [State.peer, State.onPeer, List.getD_eq_getElem?_getD, List.getElem?_modify]
  by_cases hq : q < s.peers.length
  · by_cases e : p = q <;> simp [hq, e]
  · simp [hq]

/-- A pin changes no part. -/
theorem part_pin (subject x : Bytes) (i j : ℕ) : part (pin C s now subject i) x j = part s x j := by
  unfold pin
  split
  · split
    · simp only [part, peer_onPeer]
      split
      · exact find_modify _ _ (fun v : Vote => { v with pinned := after now C.keep }) (fun _ => rfl) (fun _ => rfl) _ _
      · rfl
    · rfl
  · rfl

theorem claim_facts (subject salt : Bytes) (l : List ℕ) (s : State) :
    Keeps s (claim C now subject salt l s).2.2 ∧ (claim C now subject salt l s).2.2.actions = s.actions ∧
    (claim C now subject salt l s).1.length = l.length ∧ (claim C now subject salt l s).2.1.length ≤ 8 * l.length := by
  induction l generalizing s with
  | nil => exact ⟨.refl _, rfl, rfl, by simp [claim]⟩
  | cons j l ih =>
    obtain ⟨a, b, c, d⟩ := ih (pin C s now subject j)
    obtain ⟨e, f⟩ := @keeps_pin C s now subject j
    refine ⟨e.trans a, b.trans f, by simp [claim, c], ?_⟩
    simp only [claim, List.length_append, List.length_cons]
    have : (if canPin C s now subject j then ((part s subject j).map (C.print salt ·.2)).getD [] else []).length ≤ 8 := by
      split
      · cases part s subject j <;> simp [Conf.print]
      · simp
    exact (Nat.add_le_add this d).trans (by omega)

/-- A change of an offer that leaves its announcement as it was. -/
def Marks (f : Offer → Offer) : Prop := ∀ o, (f o).peer = o.peer ∧ (f o).subject = o.subject ∧ (f o).frame = o.frame ∧
  (f o).digest = o.digest ∧ (f o).shape = o.shape

theorem ok_onOffer {x : Want} (h : x.Ok C) (k : ℕ) {f : Offer → Offer} (hf : Marks f) : (x.onOffer k f).Ok C := by
  obtain ⟨a, b, c⟩ := h
  refine ⟨fun o ho => ?_, by simpa only [Want.onOffer, map_modify _ f _ _ fun o => (hf o).1] using b, c⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
  simp only [Want.onOffer, List.getElem_modify]
  have hi' : i < x.offers.length := by simpa [Want.onOffer] using hi
  have := a _ (List.getElem_mem hi')
  split
  · obtain ⟨e1, e2, e3, e4, e5⟩ := hf x.offers[i]
    simpa only [Offer.Ok, e1, e2, e3, e4, e5] using this
  · exact this

theorem offer_ok {x : Want} (h : x.Ok C) {k : ℕ} (hk : k < x.offers.length) : (x.offer k).Ok C := by
  have := h.1 _ (List.getElem_mem hk)
  simpa [Want.offer, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk] using this

theorem add_nodup {l : List ℕ} (h : l.Nodup) (p : ℕ) : (add l p).Nodup := by
  unfold add; split
  · exact h
  · exact List.nodup_append.2 ⟨h, by simp, fun a ha b hb => by simp at hb; subst hb; rintro rfl; contradiction⟩

theorem ask_eq (salt : Bytes) (x : Want) (k : ℕ) {bits prints t}
    (e : claim C now (x.offer k).subject salt (x.offer k).shape.signers s = (bits, prints, t)) : ask C s now salt x k =
    (((t.emit (.send (x.offer k).peer (Message.ask (x.offer k).digest salt (writeBits bits ++ prints)).encode)).count
        fun c => { c with asked := plus c.asked 1 }).onPeer (x.offer k).peer fun y => { y with since := 0, asked := s.step },
      { x.onOffer k fun y => { y with fresh := false, opened := some now, running := true } with
        asked := add x.asked (x.offer k).peer, reach := if (x.offer k).peer ∈ x.asked then x.reach else plus x.reach 1 }) := by
  simp only [ask, e]

theorem ask_facts (salt : Bytes) (x : Want) (k : ℕ) : Keeps s (ask C s now salt x k).1 ∧
    (ask C s now salt x k).1.actions.length = s.actions.length + 1 ∧
    (ask C s now salt x k).2.offers.length = x.offers.length ∧ (x.Ok C → (ask C s now salt x k).2.Ok C) := by
  obtain ⟨a, b, -⟩ := @claim_facts C now (x.offer k).subject salt (x.offer k).shape.signers s
  rcases e : claim C now (x.offer k).subject salt (x.offer k).shape.signers s with ⟨bits, prints, t⟩
  rw [e] at a b
  rw [ask_eq salt x k e]
  refine ⟨a.trans ⟨rfl, rfl, map_modify _ _ _ _ fun _ => rfl, rfl⟩, ?_, by simp [Want.onOffer], fun h => ?_⟩
  · simp only [State.onPeer, State.count, State.emit, List.length_append]; rw [b]; rfl
  · obtain ⟨h1, h2, -, h4⟩ := ok_onOffer h k (f := fun y => { y with fresh := false, opened := some now, running := true })
      fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨h1, h2, add_nodup h.2.2.1 _, h4⟩

theorem round_facts (salt : Bytes) (width : ℕ) (l : List ℕ) (count gap most : ℕ) (s : State) (x : Want) :
    Keeps s (Spec.round C now salt width l count gap most (s, x)).1 ∧
    (Spec.round C now salt width l count gap most (s, x)).1.actions.length ≤ s.actions.length + l.length := by
  induction l generalizing count gap most s x with
  | nil => exact ⟨.refl _, le_rfl⟩
  | cons k l ih =>
    simp only [Spec.round]
    split
    · exact ⟨.refl _, by simp⟩
    · obtain ⟨a, b, -⟩ := @ask_facts C s now salt x k
      obtain ⟨c, d⟩ := ih _ _ _ (ask C s now salt x k).1 (ask C s now salt x k).2
      exact ⟨a.trans c, by simp only [List.length_cons]; exact d.trans (by omega)⟩

theorem again_facts (l : List (ℕ × Bytes)) (s : State) (x : Want) :
    Keeps s (l.foldl giveAgain (s, x)).1 ∧ (l.foldl giveAgain (s, x)).1.actions.length = s.actions.length + l.length ∧
    (l.foldl giveAgain (s, x)).2.offers.length = x.offers.length ∧
    (x.Ok C → (l.foldl giveAgain (s, x)).2.Ok C) ∧ (Ok C s → Ok C (l.foldl giveAgain (s, x)).1) := by
  induction l generalizing s x with
  | nil => exact ⟨.refl _, rfl, rfl, id, id⟩
  | cons a l ih =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (giveAgain (s, x) a).1 (giveAgain (s, x) a).2
    refine ⟨Keeps.trans (t := (giveAgain (s, x) a).1) ⟨rfl, rfl, (keeps_mark s _ _).votes, rfl⟩ h1, ?_, ?_,
      fun h => h4 (ok_onOffer h _ fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩), fun h => h5 (((h.mark _ _).count _).emit _)⟩
    · rw [List.foldl_cons, h2]; simp [giveAgain, State.emit, State.count, State.mark, State.onPeer]; omega
    · rw [List.foldl_cons, h3]; simp [giveAgain, Want.onOffer]

/-- The survey names offers below k, each once at most. -/
structure Within (v : Survey) (k : ℕ) : Prop where
  count : v.order.length + v.again.length ≤ k
  order : ∀ e ∈ v.order, e.2 < k
  again : ∀ e ∈ v.again, e.1 < k
  rebuilt : ∀ e ∈ v.rebuilt, e.1 < k

theorem Within.succ {v : Survey} {k : ℕ} (h : Within v k) : Within v (k + 1) :=
  ⟨h.count.trans (by omega), fun e he => (h.order e he).trans (by omega), fun e he => (h.again e he).trans (by omega),
    fun e he => (h.rebuilt e he).trans (by omega)⟩

theorem Within.look {v : Survey} {k : ℕ} (h : Within v k) (x : Want) (secret : ℕ) (b : Bool) :
    Within (look C s x secret b v k) (k + 1) := by
  have h' := h.succ
  unfold Spec.look
  dsimp only
  split
  · split
    · exact ⟨by have := h.count; simp; omega, h'.order, fun e he => by
        rcases List.mem_append.1 he with he | he
        · exact h'.again e he
        · simp at he; simp [he], h'.rebuilt⟩
    · exact ⟨h'.count, h'.order, h'.again, fun e he => by simp at he; simp [← he]⟩
  · split
    · exact h'
    · refine ⟨?_, fun e he => ?_, h'.again, h'.rebuilt⟩
      · have := h.count
        simp only [insertBy, List.length_insertIdx_of_le_length List.findIdx_le_length]; omega
      · rcases (List.mem_insertIdx List.findIdx_le_length).1 he with he | he
        · simp [he]
        · exact h'.order e he

/-- The survey of the first k offers. -/
def surveyTo (C : Conf) (s : State) (x : Want) (secret k : ℕ) : Survey :=
  (List.range k).foldl (fun v k =>
    if v.rebuilt = none ∧ (x.offer k).fresh ∧ ¬(s.peer (x.offer k).peer).blocked
    then look C s x secret (busy s (x.offer k).peer) v k else v) {}
theorem surveyTo_succ (x : Want) (secret k : ℕ) : surveyTo C s x secret (k + 1) =
    if (surveyTo C s x secret k).rebuilt = none ∧ (x.offer k).fresh ∧ ¬(s.peer (x.offer k).peer).blocked
    then look C s x secret (busy s (x.offer k).peer) (surveyTo C s x secret k) k else surveyTo C s x secret k := by
  rw [surveyTo, List.range_succ, List.foldl_append]; rfl
theorem within_surveyTo (x : Want) (secret k : ℕ) : Within (surveyTo C s x secret k) k := by
  induction k with
  | zero => exact ⟨le_rfl, by simp [surveyTo], by simp [surveyTo], by simp [surveyTo]⟩
  | succ k ih => rw [surveyTo_succ]; split; exacts [ih.look _ _ _, ih.succ]
theorem within_survey (x : Want) (secret : ℕ) : Within (survey C s x secret) x.offers.length := within_surveyTo x secret _

theorem ok_setWant (h : Ok C s) (w : ℕ) {x : Want} (hx : x.Ok C) : Ok C { s with wants := s.wants.set w x } :=
  { h with wants := fun y hy => (List.mem_or_eq_of_mem_set hy).elim (h.wants y) (· ▸ hx) }
theorem ok_empty (slot : Slot) : ({ slot } : Want).Ok C := by simp [Want.Ok]
theorem want_ok (h : Ok C s) (w : ℕ) : (s.want w).Ok C := by
  unfold State.want
  by_cases hw : w < s.wants.length
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw] using h.wants _ (List.getElem_mem hw)
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_none (not_lt.1 hw)] using ok_empty _

theorem marks_facts (l : List (ℕ × ℕ)) (k : ℕ) (s : State) :
    Keeps s (l.foldl (fun t g => t.mark g.1 k) s) ∧ (l.foldl (fun t g => t.mark g.1 k) s).actions = s.actions := by
  induction l generalizing s with
  | nil => exact ⟨.refl _, rfl⟩
  | cons g l ih => exact ⟨(keeps_mark s _ _).trans (ih _).1, (ih _).2⟩

end Refine.ChainRelay.Round
