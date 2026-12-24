import Graupel.Adaptive.Quantum.Proof.Strong.JoinRecord
/-! # The strong forms, the join: what one request does to the record, the streams and the commitments -/
noncomputable section
namespace Graupel.Falls.Wide.Pointed
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Scene Judge
open Graupel.Falls.Wide.Steady (eagerExtra gather points toss pieces message serve_message Agree Cache)
attribute [local irreducible] each behind
set_option maxRecDepth 8000
variable {E : Evaluator} {α β : Type} {N : Sign.Name → Fin P4 → Prop} (P : Setting E)

theorem free_cell (z : Wide.Cell) : Free (Allowed N) (cell z) := ⟨trivial, fun _ => trivial⟩
theorem free_top (z) : Free (Allowed N) (Wide.top z) := ⟨trivial, fun _ => trivial⟩
theorem free_looked (z) : Free (Allowed N) (looked z) := ⟨trivial, fun _ => trivial⟩
theorem free_read (c : Seals') (st o) : Free (Allowed N) (c.read sealed st o) := by
  unfold Commit.State.read; cases c.place st o; exacts [trivial, ⟨trivial, fun _ => ⟨trivial, fun _ => trivial⟩⟩]
theorem free_behind {Q : Type} {R : Q → Type} {A : Q → Prop} {r : Stem × Digest → Prog Q R (Digest × Rounded)} (h : ∀ z, Free A (r z))
    (c st x) : Free A (behind c r st x) :=
  Only.mono (Steady.still_behind (j := only A) (T := fun _ _ => True) (c := 0) (fun _ _ _ _ => id)
    (fun z _ _ _ => (h z).mono fun a _ => ⟨a, rfl, trivial⟩) c st x 0 () trivial) fun _ _ => trivial
theorem free_ask (c : Falls.Gate.State) (a i κ x) : Free (Allowed N) (c.ask (fun z => cell (.gate z)) a i κ x) :=
  free_ite (free_elim (free_cell (.gate _)) fun _ => trivial) (free_cell (.gate _))
theorem free_send (c : Falls.Gate.State) (a i S I) : Free (Allowed N) (c.send (fun z => cell (.gate z)) a i S I) := by
  unfold Falls.Gate.State.send; dsimp only
  split_ifs
  · exact free_bind (free_map (free_sample _)) fun _ => free_map (free_sample _)
  · exact free_bind (free_map (free_each fun _ => free_ite (free_map (free_ask c _ _ _ _)) trivial)) fun _ => free_map (free_sample _)
theorem free_lot (c : Seals') (d h st b) : Free (Allowed N) (c.lot d h st b : Wide.Below _) := by
  unfold Commit.State.lot; split; swap; · trivial
  split_ifs <;> first | trivial | exact fun _ _ _ _ => trivial
theorem free_opens (c : Seals') (h x) : Free (Allowed N) (c.opens h x : Wide.Below _) := by
  unfold Commit.State.opens; split; exacts [free_map (free_sample _), trivial]
theorem free_nonce (u : At E) (v) : Free (Allowed N) (u.nonce P looked v) :=
  free_bind (free_looked _) fun _ => free_bind (free_looked _) fun _ => trivial
variable (s : Store E) (m : Memory E)
theorem free_pad (z) : Free (Allowed N) (s.pad z) := free_elim (free_cell (.pad z)) fun _ => trivial
theorem free_toward (x D j) : Free (Allowed N) (s.toward P x D j) := free_map (free_each fun _ => free_ite (free_pad s _) trivial)
theorem free_worth (v x i) : Free (Allowed N) (m.worth P looked Wide.top v x i) := by
  cases x <;> refine free_elim trivial fun _ => free_map ?_
  · exact free_nonce ..
  · exact free_map (free_looked _)
  · exact free_bind (free_each fun _ => free_top _) fun _ => free_bind (free_looked _) fun _ => free_bind (free_looked _) fun _ => trivial
  · exact free_bind (free_nonce ..) fun _ => free_bind (free_looked _) fun _ => free_bind (free_looked _) fun _ =>
      free_bind (free_top _) fun _ => trivial
theorem free_total (x : Input E) (H) (h : ∀ W o v' a ct hs, x = .lock W o v' a ct hs → N (W.rid P, a) ((v' a).getD 0)) :
    Free (Allowed N) (s.total P m x H) := by
  cases x
  · trivial
  · exact ⟨trivial, fun _ => trivial⟩
  · exact ⟨h _ _ _ _ _ _ rfl, fun _ => trivial⟩
  · refine free_bind (p := below (.seal ..)) ⟨trivial, fun _ => trivial⟩ fun _ => free_bind (free_each fun _ => ?_) fun _ => free_pure _
    split; exacts [free_ite (free_map (free_nonce ..)) (free_pure _), free_pure _]
/-- Opened commitments and fixed streams stay. -/
def Same (s s' : Store E) : Prop := Commit.Keeps s.seals s'.seals ∧ s'.stream = s.stream
theorem Same.refl : Same s s := ⟨.refl _, rfl⟩
variable {s} in
theorem Same.trans {s' s'' : Store E} (a : Same s s') (b : Same s' s'') : Same s s'' :=
  ⟨⟨fun h st y e => b.1.opened h st y (a.1.opened h st y e), b.1.stray ∘ a.1.stray, b.1.clash ∘ a.1.clash⟩, b.2.trans a.2⟩
theorem only_send (x : Input E) (j) (h : (m.book.touch (Input.name P) Input.set x).Last Input.set x j →
    ∀ W o v' a ct hs, x = .lock W o v' a ct hs → N (W.rid P, a) ((v' a).getD 0)) :
    Only (Allowed N) (fun r => Same s r.2) (s.send P m x j) := by
  unfold Store.send; dsimp only
  split_ifs with c
  · exact (free_map (free_total P s m x _ (h c))).bind fun _ _ => (free_toward ..).map fun _ _ => ⟨.refl _, rfl⟩
  · exact (free_sample _).bind fun _ _ => (free_toward ..).map fun _ _ => ⟨.refl _, rfl⟩
/-- The code with no step that fixes w or asks for a lock. -/
def calm : Wide.Code (Two Sums.Call.Reply Wide.Cell.Ans) E (Store E) := { imitating P with
  settle := fun _ _ _ => pure, close := fun _ _ _ _ s => pure ((0, 0), s), sync := fun _ _ _ => pure }
attribute [local irreducible] Falls.Gate.State.send in
theorem calm_follows : Follows (only (Allowed N)) (calm P) (calm P) (fun _ _ t _ _ => Same s t) .zero := by
  have still {α : Type} {t : Store E} {c} {p : Wide.Below α} (h : Free (Allowed N) p) :
      (only (Allowed N)).Still (fun _ _ => Same s t) c p p := fun _ _ r => h.mono fun a _ => ⟨a, rfl, r⟩
  have moves {α : Type} {v n} {p : Store E → Wide.Below (α × Store E)} (h : ∀ t, Only (Allowed N) (fun r => Same t r.2) (p t)) :
      Moves (only (Allowed N)) (fun _ _ t _ _ => Same s t) v n p p := fun _ t _ _ r => (h t).mono fun a u => ⟨a, rfl, r.trans u⟩
  have mapped {α β : Type} {t : Store E} {p : Wide.Below α} {f : α → β × Store E} (h : Free (Allowed N) p) (k : ∀ a, Same t (f a).2) :
      Only (Allowed N) (fun r => Same t r.2) (f <$> p) := h.map fun a _ => k a
  have sealing {α β : Type} {t : Store E} {p : Wide.Below (α × Seals')} {f : α × Seals' → β × Store E} (h : Free (Allowed N) p)
      (l : Leaves (fun r => Commit.Keeps t.seals r.2) p) (k : ∀ a, (f a).2.seals = a.2 ∧ (f a).2.stream = t.stream) :
      Only (Allowed N) (fun r => Same t r.2) (f <$> p) := (h.leaves l).map fun a u => ⟨(k a).1 ▸ u, (k a).2⟩
  refine {
    less := fun _ _ _ _ _ _ _ => id, low := le_rfl, low' := le_rfl
    up := fun _ _ _ _ => still (free_top _), commit := fun _ _ _ _ _ => fun _ _ r => (free_read ..).mono fun a _ => ⟨a, rfl, r⟩
    gate := fun _ t _ a b c x => fun _ _ r => (free_ask t.gate a b c x).mono fun a _ => ⟨a, rfl, r⟩
    other := fun _ _ _ k x _ => still (free_cell (.prf k x))
    edge := fun _ _ _ _ _ => moves fun t => mapped (free_pad t _) fun _ => .refl _
    value := fun _ _ => moves fun t => mapped (free_sample _) fun _ => ⟨.refl _, rfl⟩
    look := fun _ _ _ _ => still (free_looked _)
    lot := fun _ _ _ _ _ => moves fun _ => sealing (free_lot ..) (Commit.lot_keeps ..) fun _ => ⟨rfl, rfl⟩
    fix := fun _ _ _ => moves fun _ => sealing (free_lot ..) (Commit.lot_keeps ..) fun _ => ⟨rfl, rfl⟩
    bare := fun _ _ _ _ _ => moves fun _ => (free_sample _).bind fun _ _ => sealing (free_opens ..) (Commit.opens_keeps ..) fun _ => ⟨rfl, rfl⟩
    «unseal» := fun _ _ _ => moves fun t => (free_elim (free_bind (free_nonce ..) fun _ => free_bind (free_toward ..) fun _ => free_pure _)
      fun _ => free_pure _).bind fun _ _ => sealing (free_opens ..) (Commit.opens_keeps ..) fun _ => ⟨rfl, rfl⟩
    test := fun _ _ _ _ => moves fun _ => sealing (free_ite trivial (free_map (free_read ..))) (Commit.test_keeps ..) fun _ => ⟨rfl, rfl⟩
    settle := fun _ _ _ _ t _ _ r => ⟨t, r⟩, free := fun _ _ _ _ _ _ t _ _ r => ⟨t, r⟩
    emit := fun _ _ _ _ => moves fun t => mapped (free_send ..) fun _ => ⟨.refl _, rfl⟩
    tell := fun m y => moves fun t => (only_send P t m _ _ fun _ => nofun).map fun _ => id
    close := fun _ _ _ _ _ t _ _ r => ⟨(_, t), rfl, r⟩
    mark := fun _ i => moves fun _ => mapped (p := below (.fall i)) ⟨trivial, fun _ => trivial⟩ fun _ => ⟨.refl _, rfl⟩
    sync := fun _ _ _ _ t _ _ r => ⟨t, r⟩
    finish := fun _ _ _ _ _ _ r => (free_each fun _ => free_elim (free_sample _) fun _ => free_pure _).mono fun a _ => ⟨a, rfl, r⟩
    grow := fun _ _ _ _ _ _ => id, frees := rfl, coin := fun m tid L u => moves fun t => Only.bind (L := fun _ => True) ?_ ?_ }
  · unfold Memory.due
    split; · trivial
    split; · trivial
    refine free_ite (free_map (free_each fun _ => free_ite ?_ (free_pure _))) (free_pure _)
    exact free_behind (r := fun z => cell (.seal (.inr z))) (fun z => free_cell (.seal (.inr z))) _ _ _
  · rintro (_ | c | y) -
    exacts [mapped (free_cell _) fun _ => .refl _, Same.refl t,
      mapped (p := below (.more ..)) ⟨trivial, fun _ => trivial⟩ fun _ => ⟨.refl _, rfl⟩]
/-- The attempt τ has an input of the lock with the value l', on which all honest signers have sent. -/
def Shut (b : Book (Input E)) (τ : Sign.Name) (l' : Fin P4) : Prop := ∃ (W : Content E), ∃ o v' a ct hs, τ = (W.rid P, a) ∧ l' = (v' a).getD 0 ∧
  .lock W o v' a ct hs ∈ b.seen ∧ b.honest Input.set (.lock W o v' a ct hs) ⊆ b.sent (.lock W o v' a ct hs)
/-- A request that does not fix w asks for a lock only on such an input. -/
theorem serve_only (G : Scene E) (x : Wide.Call E) (e : ¬ x.isOra) (e' : ∀ W a, x ≠ .settle W a) : ∃ N, Only (Allowed N)
    (fun r => Same s r.2.2 ∧ ∀ τ l', N τ l' → Shut G.P r.2.1.book τ l') ((imitating G.P).serve G.P x (m, s)) := by
  have t (stem L o) (l : List Party) : ∀ s, (calm G.P).tests stem L o l s = (imitating G.P).tests stem L o l s := by
    induction l with
    | nil => exact fun _ => rfl
    | cons k l ih => intro s; simp only [Code.tests, ih]; rfl
  have quiet (q : (calm G.P).serve G.P x (m, s) = (imitating G.P).serve G.P x (m, s)) : ∃ N, Only (Allowed N)
      (fun r => Same s r.2.2 ∧ ∀ τ l', N τ l' → Shut G.P r.2.1.book τ l') ((imitating G.P).serve G.P x (m, s)) :=
    ⟨fun _ _ => False, q ▸ Only.mono ((calm_follows G.P s).serve x m 0 s s () (.refl s)) fun _ ⟨_, u⟩ => ⟨u.2.2, nofun⟩⟩
  have note (m' : Memory E) (B a H μ l') : ((imitating G.P).note m' B a H μ l').book = m'.book := by unfold Code.note; split_ifs <;> rfl
  cases x
  case ora => exact absurd rfl e
  case settle => exact absurd rfl (e' _ _)
  case close j B a v' =>
    simp only [Code.serve]
    split; swap; · exact ⟨fun _ _ => False, .refl s, nofun⟩
    rename_i y l' ey ev
    by_cases g : m.Free j ∧ (m.tries j B a).told ∧ (m.tries j B a).closed = none
    swap; · rw [if_neg g]; exact ⟨fun _ _ => False, .refl s, nofun⟩
    rw [if_pos g]
    obtain ⟨u, w, o, p, e1, -, -, rfl⟩ := Memory.live_eq.1 ey
    obtain ⟨d1, -, d3, -⟩ := at'_data e1
    generalize hy : (⟨u.1, w.1, o, p⟩ : Live E) = y at *
    have d1 : y.j = j := hy ▸ d1
    have d3 : y.a = a := hy ▸ d3
    subst d1 d3
    let b := (m.book.send (Input.name G.P) Input.set (y.onResponse G.P v') y.j).send (Input.name G.P) Input.set (y.onLock G.P v' l') y.j
    refine ⟨Shut G.P b, Only.map (L := fun r => Same s r.2) ((only_send G.P s _ _ _ fun _ => nofun).bind fun r u =>
      (only_send G.P r.2 _ _ _ fun c => ?_).bind fun _ u' => u.trans u') fun r u => ⟨u, fun _ _ q => ?_⟩⟩
    · rintro _ _ _ _ _ _ ⟨⟩
      obtain ⟨o1, o2⟩ := touch_send (G := G) (b := m.book) (j := y.j) (x := y.onLock G.P v' l') (z := y.onResponse G.P v') nofun
      exact ⟨_, _, _, _, _, _, rfl, rfl, (last_closed (G := G) (m' := { m with book := b }) rfl).2 (by
        rw [Book.Last, Book.honest, o1, Book.touch_sent, o2]; rw [Book.Last, Book.touch_sent] at c; exact c)⟩
    · dsimp only; split_ifs; exacts [(note ..).symm ▸ q, q]
  case sync j B a k =>
    simp only [Code.serve]
    split; swap; · exact ⟨fun _ _ => False, .refl s, nofun⟩
    rename_i i x _ _
    by_cases g : x ∈ m.book.seen ∧ i ∈ m.book.honest Input.set x ∧ ((m.book.honest Input.set x).erase i).Nonempty ∧
      (k = .lock → ∀ z ∈ m.input G.P j B a .response, i ∉ m.book.honest Input.set z)
    swap; · rw [if_neg g]; exact ⟨fun _ _ => False, .refl s, nofun⟩
    rw [if_pos g]
    refine ⟨Shut G.P (m.book.drop Input.set x i), Only.map (L := Same s) ?_ fun r u => ⟨u, fun _ _ q => ?_⟩⟩
    · simp only [imitating, Store.sync]
      split_ifs with c c' <;> refine Only.bind (L := fun _ => True) ?_ fun _ _ => (free_sample _).map fun _ _ => ⟨.refl _, rfl⟩
      exacts [free_map (free_worth ..), free_map (free_total G.P s m x _ fun _ _ _ _ _ _ e => ⟨_, _, _, _, _, _, rfl, rfl, e ▸ g.1, by
        rw [← e, Book.honest, Book.drop_out, if_pos rfl, sdiff_insert]; exact c'⟩), free_sample _]
    · cases x <;> dsimp only <;> (try split_ifs) <;> first | exact q | exact (note ..).symm ▸ q
  all_goals refine quiet ?_; simp only [Code.serve, t]; try rfl
end Graupel.Falls.Wide.Pointed
