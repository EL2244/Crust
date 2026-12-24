import MoulinMajority.Adaptive.OnBytes.Witness.Run.WireBase
import MoulinMajority.Adaptive.OnBytes.Witness.Run.WireField
/-! # The parts of a round, on both wires -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Witness.Run
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.Adaptive.Witness (three)
open MoulinMajority.ByteMove.Run (Tri Sit)
variable {σ : Type} {o : MoulinMajority.Oracles} {h : Bytes → Dig} {L : MoulinMajority.ByteMove.Run.Low σ o h} {act : (x : Vault three) → σ → x.Reply → σ → Prop}
  {I : σ → Prop} {mover : σ → Sit} {armed : σ → Prop} {l : MoulinMajority.Link Tri} {rid : Option (SessionId three)} {wide : Option ℕ}

abbrev upM (b : MoulinMajority.Message Tri) : Message three := MoulinMajority.Message.up (G := three) (C := ∅) b
abbrev upR (b : MoulinMajority.Response Tri) : Response three := MoulinMajority.Response.up (G := three) (C := ∅) b
abbrev upB (b : MoulinMajority.Broadcast Tri) : Broadcast three := MoulinMajority.Broadcast.up (G := three) (C := ∅) b
abbrev upP (b : MoulinMajority.Private Tri) : Private three := MoulinMajority.Private.up (G := three) (C := ∅) b
theorem forall₂_set {A B : Type} {R : A → B → Prop} {a b} (u : R a b) : ∀ {l l'}, List.Forall₂ R l l' → ∀ c, List.Forall₂ R (l.set c a) (l'.set c b)
  | _, _, .nil, _ => .nil
  | _, _, .cons _ v, 0 => .cons u v
  | _, _, .cons x v, c + 1 => .cons x (forall₂_set u v c)
theorem forall₂_get {A B : Type} {R : A → B → Prop} : ∀ {l l'}, List.Forall₂ R l l' → ∀ (c : ℕ) a, l[c]? = some a → ∃ b, l'[c]? = some b ∧ R a b
  | _, _, .nil, _, _, e => by cases e
  | _, _, .cons x _, 0, _, e => by cases e; exact ⟨_, rfl, x⟩
  | _, _, .cons _ v, c + 1, a, e => forall₂_get v c a e
theorem forall₂_find {A B : Type} {R : A → B → Prop} {p : A → Bool} {q : B → Bool} (e : ∀ a b, R a b → q b = p a) :
    ∀ {l l'}, List.Forall₂ R l l' → Option.Rel R (l.find? p) (l'.find? q)
  | _, _, .nil => .none
  | a :: _, b :: _, .cons x v => by
    rw [List.find?_cons, List.find?_cons, e a b x]
    cases p a
    exacts [forall₂_find e v, .some x]
theorem Rel.set {w w'} (e : Rel w w') (c : ℕ) {a b} (u : LinkRel a b) : Rel { w with links := w.links.set c a } { w' with links := w'.links.set c b } :=
  ⟨e.pk, forall₂_set u e.links c, e.committees, e.barred, e.stored, e.fallen⟩
theorem LinkRel.mk' (t : l.task = tS) (a : l.attempts = 0) (w : l.n < 23 → wide = none) : LinkRel l (upLink l rid wide) := ⟨rfl, t, a, w⟩
theorem up_tagged (t : l.task = tS) (name i j y) : (upLink l rid wide).tagged name i j y = l.tagged name i j y := by
  obtain ⟨⟩ := l; cases t; rfl
theorem up_ends (t : l.task = tS) (j) : (upLink l rid wide).ends j = l.ends j := by obtain ⟨⟩ := l; cases t; rfl

theorem al_entry (t : l.task = tS) (b : MoulinMajority.Message Tri) (f : MoulinMajority.Field Tri) (k : Keyish f) :
    Al L act I I Eq (l.entry b f) ((upLink l rid wide).entry (upM b) (upField f)) := by
  obtain ⟨⟩ := l; cases t
  cases f with
  | octets _ => exact k.elim
  | packed _ => exact k.elim
  | deal d => cases d <;> exact .pure rfl
  | _ => exact .pure rfl
variable (T : Secs L act mover armed) (st : Steady mover armed I)
include T st
theorem al_message (e : LinkRel l (upLink l rid wide)) (b : MoulinMajority.Message Tri) : Al L act I I Eq (l.message b) ((upLink l rid wide).message (upM b)) := by
  unfold MoulinMajority.Link.message Link.message
  have t := e.task.1
  refine Al.map (Al.mapM_eq' upField ?_ fun f m => (al_entry t b f (e.fields.2 f (List.mem_of_mem_filter m))).bind fun x x' r => ?_) fun _ _ r => r ▸ rfl
  · rw [e.fields.1, List.filter_map, e.task.2, t]
    exact congrArg _ (List.filter_congr fun f _ => decide_eq_decide.2 (by rw [up_senders]; rfl))
  subst r
  rw [e.task.2, t]
  cases f with
  | echo name a b' f m => exact (Al.mapM_same _ fun j _ => al_tag T st _ (up_tagged t ..).symm).map fun _ _ r => r ▸ rfl
  | batched name x => exact (Al.mapM_same _ fun j _ => al_tag T st _ (up_tagged t ..).symm).map fun _ _ r => r ▸ rfl
  | _ => exact .pure rfl
theorem al_put (e : LinkRel l (upLink l rid wide)) (c : ℕ) (y : MoulinMajority.Response Tri) : Al L act I I Eq (l.put c y) ((upLink l rid wide).put c (upR y)) := by
  have shut : ∀ w w', Rel w w' → Rel { w with links := w.links.set c { l with isOpen := false } }
      { w' with links := w'.links.set c { upLink l rid wide with isOpen := false } } := fun w w' r => r.set c ⟨rfl, e.2⟩
  cases y with
  | sent b =>
    refine Al.bind (Al.modify fun w w' r => ?_) fun _ _ _ => al_message T st e b
    refine r.set c ⟨?_, e.2.1, e.2.2.1, e.2.2.2⟩
    refine congrArg (fun x : Bool => ({ upLink l rid wide with last := upM b, isOpen := !x } : Link three)) ?_
    rw [e.fields.1, List.any_map, e.task.2, e.task.1]
    congr 1; funext f; cases f <;> rfl
  | complaint j => exact (Al.modify shut).bind fun _ _ _ => .pure (by rw [e.task.2, e.task.1]; rfl)
  | quiet => exact (Al.modify shut).bind fun _ _ _ => .pure rfl
  | disclosed k d => exact (Al.modify shut).bind fun _ _ _ => .pure rfl
theorem al_spoiled (t : l.task = tS) (x : MoulinMajority.Cut Tri) : Al L act I I Eq (l.spoiled x) ((upLink l rid wide).spoiled (upCut x)) := by
  unfold MoulinMajority.Link.spoiled Link.spoiled
  refine (Al.filterM (fun y : (MoulinMajority.Field Tri × Sit) × Bytes => ((upField y.1.1, y.1.2), y.2)) x.ps fun ⟨⟨f, j⟩, y⟩ _ => ?_).map fun a a' r => ?_
  · cases f with
    | echo name a b' f m => exact (al_check T st _ ((up_tagged t ..).symm.trans (congrArg _ (up_bytes j x).symm)) _).map fun _ _ r => r ▸ rfl
    | batched name x => exact (al_check T st _ (up_tagged t ..).symm _).map fun _ _ r => r ▸ rfl
    | _ => exact .pure rfl
  · subst r; exact congrArg List.toFinset (by erw [List.map_map]; rfl)
omit T st in
theorem up_peer (x : MoulinMajority.Cut Tri) {s s'} (r : Rel s s') (j : Sit) : Option.Rel LinkRel (x.peerLink s j) ((upCut x).peerLink s' j) :=
  forall₂_find (fun a b e => by rw [e.1, up_bytes]; rfl) r.links
theorem al_keyed (t : l.task = tS) (x : MoulinMajority.Cut Tri) {s s'} (r : Rel s s') :
    Al L act I I (fun a a' => a' = upLink a rid wide ∧ a.task = tS ∧ a.attempts = l.attempts ∧ a.n = l.n)
      (l.keyed MoulinMajority.ByteMove.Run.kit x s) ((upLink l rid wide).keyed kit (upCut x) s') := by
  have ch (j : Sit) (ct : Bytes) : (∃ b ∈ (upCut x).peerLink s' j, b.parts = l.parts ∧ (b.sent l.party).1 = ct) ↔
      ∃ b ∈ x.peerLink s j, b.parts = l.parts ∧ (b.sent l.party).1 = ct := by
    have := up_peer x r j
    generalize x.peerLink s j = p at this
    generalize (upCut x).peerLink s' j = p' at this
    cases this with
    | none => simp
    | some e => rw [e.1]; simp [upLink]
  obtain ⟨⟩ := l; cases t
  unfold MoulinMajority.Link.keyed Link.keyed
  refine Al.join (R := Eq) Iff.rfl (fun _ => .pure rfl) (fun n => (n rfl).elim) fun y y' e => ?_
  subst e
  refine Al.skip (.inl rfl) ?_
  refine (Al.mapM_eq (fun y : (MoulinMajority.Field Tri × Sit) × Bytes => ((upField y.1.1, y.1.2), y.2)) x.ps fun ⟨⟨f, j⟩, ct⟩ _ =>
    (Al.need id).bind fun _ _ _ => (al_pair T st _ _ _ _ _).map fun _ _ r => r ▸ rfl).bind fun got got' e => ?_
  subst e
  refine (Al.mapM_same _ fun j _ => (al_run T st _ _).map fun _ _ r => r ▸ rfl).bind fun runs runs' e => .pure ⟨?_, rfl, rfl, rfl⟩
  subst e
  simp only [upLink, r.fallen]
  congr 1
  refine Eq.trans (congrArg₂ (· ++ ·) ?_ (List.filter_eq_nil_iff.2 fun _ _ => by simp)) (List.append_nil _)
  simp only [upCut]
  rw [List.filter_map, List.map_map]
  exact congrArg₂ List.map rfl (List.filter_congr fun ⟨⟨f, j⟩, ct⟩ _ => decide_eq_decide.2 (not_congr (ch j ct)))
end MoulinMajority.Adaptive.OnBytes.Witness.Run
