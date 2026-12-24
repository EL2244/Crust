import Graupel.Moves.Proof.MirrorReply
/-! # Across resharing: the invariants of the simulation by the layer front -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
export Graupel.Falls.Mirror (runString Uses stepWith hashes)
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Reshare.Moves.Wide (Setting Memory At Live Content Fixed Seeds Handle Job Grows handle)
variable {E : Evaluator} {L : Line} {kem : Kem}

/-- The view on which j took the attempt. -/
abbrev took (m : Memory E L) (j : Party) (B : Fixed E L) (a : Attempt) : Option (Content E L) := (m.tries j B a).asked.map (·.1)
theorem took_up {m m' : Memory E L} (g : Grows m m') {j B a W} (h : took m j B a = some W) : took m' j B a = some W := by
  obtain ⟨w, a1, e⟩ := Option.map_eq_some_iff.1 h
  exact Option.map_eq_some_iff.2 ⟨w, (g.tries ..).asked _ a1, e⟩
/-- A commitment to w has a handle. -/
theorem at_of_fixed {P : Setting E} {m : Memory E L} (g : Wide.Good P m) {j B a f} (h : (m.tries j B a).fixed = some f) :
    ∃ z k, m.bound j B = some z ∧ m.at' j B a = some (⟨j, z, B, a, f.1⟩, k, f.2) := by
  obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 (g.chain.fixed h).1
  obtain ⟨⟨y, e1, e2⟩, -⟩ := g.slots.bound e
  have l := (List.getElem?_eq_some_iff.1 (g.chain.fixed h).2).1
  rw [(g.slots.toss e1 e2).2.2] at l
  have := (g.slots.fit e1).2.2.1; have := g.slots.cap
  exact ⟨z, _, e, Memory.at'_eq.2 ⟨z, y, f, _, e, e1, h, dif_pos (by omega), rfl⟩⟩
namespace World
variable (G : World E L kem)

/-! ## Data whose digests were hashed -/
section
variable (l : List (Hashed E L))
abbrev first : Hashed E L := AfterKeygen.title G.pick G.T
/-- No two inputs have one hash, and no new handle is the picked one. -/
def Apart : Prop := (∀ x ∈ l, ∀ y ∈ l, G.F.hash x = G.F.hash y → x = y) ∧
  ∀ h ∈ G.pick, ∀ view lists, .inr (.handle view lists) ∈ l → G.F.hash (.inr (.handle view lists)) ≠ h
def HasTask (t : Job L) : Prop := .inl (.task t.name t.toTask) ∈ l ∧ ∃ o, Named G.F l G.first t.c o t.name
def HasBatch (B : Fixed E L) : Prop := G.HasTask l B.t ∧ .inl (.batch (G.P.tid B.t) B.l B.coin) ∈ l ∧ (∀ b ∈ B.blocks, .inl (.block b) ∈ l) ∧
  .inl (.blocks (G.P.F.hash (.batch (G.P.tid B.t) B.l B.coin)) (B.blocks.map fun b => G.P.F.hash (.block b))) ∈ l
def HasView (W : Content E L) : Prop := G.HasBatch l W.toFixed ∧ .inl (.bodies (W.rid G.P) W.x) ∈ l ∧
  .inl (.request (G.P.F.hash (.bodies (W.rid G.P) W.x)) W.I W.μ) ∈ l
def HasInput : Wide.Input E L → Prop
  | .w B _ => G.HasBatch l B
  | .value W o _ ct => G.HasView l W ∧ .inl (.openers (W.view G.P) o) ∈ l ∧ .inl (.ciphertext ct) ∈ l
  | .lock W o v' _ ct halves => G.HasView l W ∧ .inl (.openers (W.view G.P) o) ∈ l ∧ .inl (.values (W.told G.P o) v') ∈ l ∧
      .inl (.ciphertext ct) ∈ l ∧ (∀ k, .inl (.half (halves k)) ∈ l) ∧
      .inl (.lock (G.P.F.hash (.ciphertext ct)) fun k => G.P.F.hash (.half (halves k))) ∈ l
  | .response W o v' _ ct => G.HasView l W ∧ .inl (.openers (W.view G.P) o) ∈ l ∧ .inl (.values (W.told G.P o) v') ∈ l ∧
      .inl (.ciphertext ct) ∈ l
variable {G l} (a : G.Apart l)
include a
theorem Apart.base {x y : HashInput E} (h : .inl x ∈ l) (h' : .inl y ∈ l) (e : G.P.F.hash x = G.P.F.hash y) : x = y :=
  Sum.inl.inj (a.1 _ h _ h' e)
theorem Apart.run {x y : RunInput L} (h : .inr x ∈ l) (h' : .inr y ∈ l) (e : G.F.hash (.inr x) = G.F.hash (.inr y)) : x = y :=
  Sum.inr.inj (a.1 _ h _ h' e)
theorem requested_inj {tid q q'} (h : Requested G.F l tid q) (h' : Requested G.F l tid q') : q = q' := by
  obtain ⟨_, _, a1, a2, a3, rfl⟩ := h; obtain ⟨_, _, b1, b2, b3, e⟩ := h'
  obtain ⟨e1, e2, e3, e4⟩ := RunInput.task.inj (a.run a3 b3 e)
  have o := Fin.ext (RunInput.committee.inj (a.run a1 b1 e2)).2.2.1
  have n := Fin.ext (RunInput.committee.inj (a.run a2 b2 e3)).2.2.1
  cases q; cases q'; cases e1; cases e4; cases o; cases n; rfl
theorem named_inj {c c' o o' n} (h : Named G.F l G.first c o n) (h' : Named G.F l G.first c' o' n) : c = c' ∧ o = o' := by
  have mixed {c c' d n} (h : Named G.F l G.first c none n) (h' : Named G.F l G.first c' (some d) n) : False := by
    obtain ⟨-, a1, rfl⟩ := h; obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, b2, b3, e⟩ := h'
    have := a.1 _ a1 _ b3 e
    unfold first AfterKeygen.title at this
    cases p : G.pick with
    | none => rw [p] at this; cases this
    | some k => rw [p] at this; exact a.2 k p _ _ b2 (RunInput.group.inj (Sum.inr.inj this)).2.2.2.symm
  cases o <;> cases o'
  · exact ⟨h.1.trans h'.1.symm, rfl⟩
  · exact (mixed h h').elim
  · exact (mixed h' h).elim
  obtain ⟨_, _, _, _, _, _, _, _, a1, rfl, a2, rfl, a3, a4, a5, rfl⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, b1, rfl, b2, rfl, b3, b4, b5, e⟩ := h'
  have e1 := (RunInput.view.inj (a.run a3 b3 (RunInput.handle.inj (a.run a4 b4 (RunInput.group.inj (a.run a5 b5 e)).2.2.2)).1)).1
  obtain ⟨rfl, -⟩ := RunInput.run.inj (a.run a2 b2 e1)
  exact ⟨requested_inj a a1 b1 ▸ rfl, congrArg some e1⟩
theorem task_inj {t t'} (h : G.HasTask l t) (h' : G.HasTask l t') (e : G.P.tid t = G.P.tid t') : t = t' := by
  obtain ⟨e1, e2⟩ := HashInput.task.inj (a.base h.1 h'.1 e)
  obtain ⟨_, u⟩ := h.2; obtain ⟨_, u'⟩ := h'.2
  have := (named_inj a u (e1 ▸ u')).1
  cases t; cases t'; cases e1; cases e2; cases this; rfl
theorem batch_inj {B B' : Fixed E L} (h : G.HasBatch l B) (h' : G.HasBatch l B') (e : B.rid G.P = B'.rid G.P) : B = B' := by
  obtain ⟨e1, e2⟩ := HashInput.blocks.inj (a.base h.2.2.2 h'.2.2.2 e)
  obtain ⟨e3, e4, e5⟩ := HashInput.batch.inj (a.base h.2.1 h'.2.1 e1)
  have e6 : B.blocks = B'.blocks := by
    refine List.ext_getElem (by simpa using congrArg List.length e2) fun i u v => ?_
    have := congrArg (·[i]?) e2
    simp only [List.getElem?_map, List.getElem?_eq_getElem u, List.getElem?_eq_getElem v, Option.map_some, Option.some.injEq] at this
    exact HashInput.block.inj (a.base (h.2.2.1 _ (List.getElem_mem u)) (h'.2.2.1 _ (List.getElem_mem v)) this)
  cases B; cases B'; cases task_inj a h.1 h'.1 e3; cases e4; cases e5; cases e6; rfl
theorem view_inj {W W' : Content E L} (h : G.HasView l W) (h' : G.HasView l W') (e : W.view G.P = W'.view G.P) : W = W' := by
  obtain ⟨e1, e2, e3⟩ := HashInput.request.inj (a.base h.2.2 h'.2.2 e)
  obtain ⟨e4, e5⟩ := HashInput.bodies.inj (a.base h.2.1 h'.2.1 e1)
  have := batch_inj a h.1 h'.1 e4
  cases W; cases W'; cases this; cases e2; cases e3; cases e5; rfl
theorem told_inj {W W' : Content E L} {o o'} (h : G.HasView l W) (h' : G.HasView l W') (u : .inl (.openers (W.view G.P) o) ∈ l)
    (u' : .inl (.openers (W'.view G.P) o') ∈ l) (e : W.told G.P o = W'.told G.P o') : W = W' ∧ o = o' :=
  have := HashInput.openers.inj (a.base u u' e); ⟨view_inj a h h' this.1, this.2⟩
theorem name_inj {x y : Wide.Input E L} (h : G.HasInput l x) (h' : G.HasInput l y) (e : x.name G.P = y.name G.P) : x = y := by
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  cases x <;> cases y <;> try cases e1
  all_goals obtain ⟨e3, rfl, e4⟩ := Context.mk.inj e2
  · rw [batch_inj a h h' e3]
  · obtain ⟨rfl, rfl⟩ := told_inj a h.1 h'.1 h.2.1 h'.2.1 e3
    cases a.base h.2.2 h'.2.2 e4; rfl
  · obtain ⟨e5, rfl⟩ := HashInput.values.inj (a.base h.2.2.1 h'.2.2.1 e3)
    obtain ⟨rfl, rfl⟩ := told_inj a h.1 h'.1 h.2.1 h'.2.1 e5
    obtain ⟨e6, e7⟩ := HashInput.lock.inj (a.base h.2.2.2.2.2 h'.2.2.2.2.2 e4)
    cases a.base h.2.2.2.1 h'.2.2.2.1 e6
    rw [funext fun k => HashInput.half.inj (a.base (h.2.2.2.2.1 k) (h'.2.2.2.2.1 k) (congrFun e7 k))]
  · obtain ⟨e5, rfl⟩ := HashInput.values.inj (a.base h.2.2.1 h'.2.2.1 e3)
    obtain ⟨rfl, rfl⟩ := told_inj a h.1 h'.1 h.2.1 h'.2.1 e5
    cases a.base h.2.2.2 h'.2.2.2 e4; rfl
omit a
variable {l' : List (Hashed E L)} (s : l ⊆ l')
include s
theorem named_mono {x c o n} (h : Named G.F l x c o n) : Named G.F l' x c o n := by
  cases o
  · exact ⟨h.1, s h.2.1, h.2.2⟩
  · obtain ⟨_, _, _, _, _, _, _, _, ⟨_, _, a1, a2, a3, a4⟩, b1, b2, b3, b4, b5, b6, b7⟩ := h
    exact ⟨_, _, _, _, _, _, _, _, ⟨_, _, s a1, s a2, s a3, a4⟩, b1, s b2, b3, s b4, s b5, s b6, b7⟩
theorem HasTask.mono {t} (h : G.HasTask l t) : G.HasTask l' t := ⟨s h.1, h.2.imp fun _ => named_mono s⟩
theorem HasBatch.mono {B} (h : G.HasBatch l B) : G.HasBatch l' B := ⟨h.1.mono s, s h.2.1, fun b m => s (h.2.2.1 b m), s h.2.2.2⟩
theorem HasView.mono {W} (h : G.HasView l W) : G.HasView l' W := ⟨h.1.mono s, s h.2.1, s h.2.2⟩
theorem HasInput.mono {x} (h : G.HasInput l x) : G.HasInput l' x := by
  cases x
  exacts [HasBatch.mono s h, ⟨h.1.mono s, s h.2.1, s h.2.2⟩, ⟨h.1.mono s, s h.2.1, s h.2.2.1, s h.2.2.2.1, fun k => s (h.2.2.2.2.1 k),
    s h.2.2.2.2.2⟩, ⟨h.1.mono s, s h.2.1, s h.2.2.1, s h.2.2.2⟩]
end

/-! ## The state below -/
section
variable (l : List (Hashed E L)) (A : Set (Digest × Attempt)) (C : PrfInput → Prop) (m : Memory E L) (b : Base L)
/-- The machine is corrupted, and its corruption has ended. -/
def Shown (m : Memory E L) (i : Seat L) : Prop := i.2 ∈ (m.book i.1).marked ∧ m.falling ≠ some i
/-- Party j took the attempts of W on the view W and sent its message. -/
def Sent (m : Memory E L) (j : Party) (W : Content E L) : Prop :=
  W.I.Nonempty ∧ ∀ a ∈ W.I, took m j W.toFixed a = some W ∧ (m.tries j W.toFixed a).sent
/-- The gate value at e is known to the adversary. -/
def Known (e : Gate.Edge) : Prop := (∃ W, G.HasView l W ∧ W.view G.P = e.2.1 ∧ (Shown m (W.t.c, e.1.1) ∨ Shown m (W.t.c, e.1.2))) ∨
  ∃ k, e = Gate.edgeOf e.2.1 e.2.2 k ∧ (e.2.1, k) ∈ b.gate.sent
/-- The gate value at e was read under a hidden key, as C says, or it was given. -/
def Taken (C : PrfInput → Prop) (b : Base L) (e : Gate.Edge) : Prop := C (.gate e.1.1 e.1.2 e.2.1 e.2.2) ∨ (b.values e).isSome
/-- The test for a release. -/
abbrev frees (y : Live E L) (l' : Fin P4) : Prop := Wide.frees G.P (G.κ, 0) y l'
structure Low : Prop where
  good : Wide.Good G.P m
  tasks : ∀ t ∈ m.tasks, G.HasTask l t ∧ ∀ k ∈ t.signers, k.val < L.n t.c
  bound : ∀ j B, (m.bound j B).isSome → G.HasBatch l B
  asked : ∀ j B a, ∀ w ∈ (m.tries j B a).asked, G.HasView l w.1 ∧ w.1.μ = G.D.mu G.P.T.pk w.2 ∧ (B.rid G.P, a) ∈ A
  coin : ∀ j s, ∀ y ∈ m.slot j s, ∀ h ∈ handle none y.no, ∀ o ∈ m.opener h, o = G.D.opC y.t.c j s (G.P.tid y.t)
  opener : ∀ j B a, ∀ u ∈ m.at' j B a, ∀ o ∈ m.opener u.2.1, o = G.D.opW B.t.c j u.1.s (B.rid G.P) a
  count : ∃ K : List (Fixed E L × Attempt), K.Nodup ∧ K.length = m.count ∧ ∀ z ∈ K, (m.settled z.1 z.2).isSome
  flags : m.bad = false ∧ (∀ c, (m.book c).bad = false) ∧ b.gate.bad = false
  seen : ∀ c, ∀ x ∈ (m.book c).seen, G.HasInput l x
  gone : ∀ B a, ∀ H ∈ m.settled B a, B.t.signers \ H ⊆ (m.book B.t.c).out (.w B a)
  mus : ∀ μ ∈ m.mus, ∃ W : Content E L, ∃ a, ∃ H ∈ m.settled W.toFixed a, μ = W.μ ∧ ∀ k ∈ H, took m k W.toFixed a = some W
  freed : ∀ μ ∈ m.freed, ∃ W o v' a ct halves l', μ = W.μ ∧ .lock W o v' a ct halves ∈ (m.book W.t.c).seen ∧ v' a = some l' ∧
    ∀ k ∈ W.t.signers \ (m.book W.t.c).marked, k ∈ (m.book W.t.c).sent (.lock W o v' a ct halves) ∧
      ∃ y ∈ m.live k W.toFixed a, G.frees y l'
  sent : ∀ z ∈ b.gate.sent, ∃ W : Content E L, W.view G.P = z.1 ∧ Sent m z.2 W
  star : ∀ d i, ∀ y ∈ b.gate.star d i, ∃ W : Content E L, ∃ s ∈ m.bound i W.toFixed, W.view G.P = d ∧ Sent m i W ∧
    y = (W.t.signers, fun a => if a ∈ W.I then some (G.D.opW W.t.c i s (W.rid G.P) a) else none)
  read : ∀ e, b.gate.read e → G.Known l m b e
  free : ∀ d j a, ∀ o ∈ b.gate.freed d j a, ∃ W : Content E L, W.view G.P = d ∧ took m j W.toFixed a = some W ∧
    ∃ u ∈ m.at' j W.toFixed a, m.opened u.2.1 ∧ o = G.D.opW W.t.c j u.1.s (W.rid G.P) a
  frees : ∀ j B a W, took m j B a = some W → ∀ u ∈ m.at' j B a, m.opened u.2.1 → (b.gate.freed (W.view G.P) j a).isSome
  picked : ∀ j B a, ∀ p ∈ (m.tries j B a).steered, ∃ w ∈ (m.tries j B a).asked, ∃ r, G.D.steered G.P j w.1 a p.1 r = some p.2
  taken : ∀ e, b.gate.read e → Taken C b e
  ahead : ∀ d k, ∀ y ∈ b.gate.star d k, ∀ j ∈ y.1.erase k, Taken C b (Gate.edgeOf d k j)
  giver : ∀ e, (b.values e).isSome → ∃ (W : Content E L) (j k : Party) (a : Attempt), W.view G.P = e.2.1 ∧ e.1 = (min j k, max j k) ∧
    k ∈ (m.book W.t.c).marked ∧ took m j W.toFixed a = some W
  fallen : ∀ c, b.r.fallen c = (m.book c).marked
/-- All honest signers have taken the attempts of W on W. -/
def Closed (m : Memory E L) (W : Content E L) : Prop :=
  ∀ k ∈ W.t.signers \ (m.book W.t.c).marked, ∀ a ∈ W.I, took m k W.toFixed a = some W
/-- On each closed view but those of V, w is fixed. -/
def Fixes (m : Memory E L) (V : Content E L → Prop) : Prop := ∀ W : Content E L, ¬ V W → (∃ j a, took m j W.toFixed a = some W) →
  Closed m W → ∀ a ∈ W.I, (m.settled W.toFixed a).isSome
/-- On each attempt where w is fixed, but those of V, the signers' commitments are opened. -/
def Opens (m : Memory E L) (V : Fixed E L → Attempt → Party → Prop) : Prop :=
  ∀ B a, ∀ H ∈ m.settled B a, ∀ k ∈ H, ¬ V B a k → ∀ u ∈ m.at' k B a, m.opened u.2.1
def Tidy (m : Memory E L) : Prop := Fixes m (fun _ => False) ∧ Opens m fun _ _ _ => False
/-- Party j has taken the attempts of W and not sent yet, and e is one of its gate values with the corrupted signer k. -/
def Due (e : Gate.Edge) : Prop := ∃ (W : Content E L) (j k : Party) (a : Attempt), W.view G.P = e.2.1 ∧ e.1 = (min j k, max j k) ∧
  e.2.2 ∈ [j, k] ∧ j ≠ k ∧ k ∈ W.t.signers ∩ (m.book W.t.c).marked ∧ took m j W.toFixed a = some W ∧ ¬ (m.tries j W.toFixed a).sent
/-- What the layer front ensures before a request. -/
def Pre : Wide.Call E L → Prop
  | .read c (.pad i j ..) => m.falling = none ∧ (i ∈ (m.book c).marked ∨ j ∈ (m.book c).marked)
  | .read _ (.gate i j d t) => m.falling = none ∧ Tidy m ∧ C (.gate i j d t) ∧
      ∃ W, G.HasView l W ∧ W.view G.P = d ∧ (i ∈ (m.book W.t.c).marked ∨ j ∈ (m.book W.t.c).marked)
  | .read c (.coins i ..) => m.falling = none ∧ i ∈ (m.book c).marked
  | .give c (.pad i j k x) _ => m.falling = none ∧ (i ∈ (m.book c).marked ∨ j ∈ (m.book c).marked) ∧
      ¬ m.Uses G.P c (k, x) i ∧ ¬ m.Uses G.P c (k, x) j
  | .give _ (.gate i j d t) _ => m.falling = none ∧ ¬ Taken C b ((i, j), d, t) ∧ G.Due m ((i, j), d, t)
  | .coin _ _ t => G.HasTask l t ∧ ∀ k ∈ t.signers, k.val < L.n t.c
  | .bind j s => ∀ y ∈ m.slot j s, ∀ B ∈ y.B, G.HasBatch l B
  | .ask _ B x I msg => G.HasView l ⟨B, x, I, G.D.mu G.P.T.pk msg⟩ ∧ ∀ a ∈ I, (B.rid G.P, a) ∈ A
  | .emit j W => Tidy m ∧ ∀ k ∈ W.t.signers.erase j, Taken C b (Gate.edgeOf (W.view G.P) j k) ∧ Taken C b (Gate.edgeOf (W.view G.P) k j)
  | .tell j B a => ∀ y ∈ m.live j B a, G.HasInput l (y.onValue G.P)
  | .close j B a v' => ∀ y ∈ m.live j B a, ∀ l' ∈ v' a, G.HasInput l (y.onLock G.P v' l') ∧ G.HasInput l (y.onResponse G.P v')
  | _ => True
variable {G l A C m b}
theorem Taken.mono {C' : PrfInput → Prop} (s : ∀ x, C x → C' x) {e} (h : Taken C b e) : Taken C' b e := h.imp_left (s _)
theorem Low.mono (h : G.Low l A C m b) {l' A'} {C' : PrfInput → Prop} (s : l ⊆ l') (s' : A ⊆ A') (s'' : ∀ x, C x → C' x) :
    G.Low l' A' C' m b :=
  { h with
    tasks := fun t u => ⟨(h.tasks t u).1.mono s, (h.tasks t u).2⟩
    bound := fun j B u => (h.bound j B u).mono s
    asked := fun j B a w u => let ⟨d, e, f⟩ := h.asked j B a w u; ⟨d.mono s, e, s' f⟩
    seen := fun c x u => (h.seen c x u).mono s
    read := fun e u => (h.read e u).imp_left fun ⟨W, a, c⟩ => ⟨W, a.mono s, c⟩
    taken := fun e u => (h.taken e u).mono s''
    ahead := fun d k y u j v => (h.ahead d k y u j v).mono s'' }
end
end World
/-- Each request keeps the invariant. -/
def Keeps : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (G : World E L kem) l A C m b (x : Wide.Call E L), G.Apart l → G.Low l A C m b →
  G.Pre l A C m b x → G.Low l A C (G.ask m b x).2.1 (G.ask m b x).2.2
/-- A read gets the present value below. A read and a gift leave the memory as it is. -/
def Reads : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (G : World E L kem) l A C m b c x, G.Apart l → G.Low l A C m b →
  (G.Pre l A C m b (.read c x) → ∃ γ, G.ask m b (.read c x) = (G.D.below b c x, m, { b with gate := γ })) ∧
  ∀ v, G.Pre l A C m b (.give c x v) → (G.ask m b (.give c x v)).2.1 = m
/-- A request that is no gift and no mark changes the record of the gate alone. -/
def Stays : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (G : World E L kem) m b (x : Wide.Call E L), (∀ c y v, x ≠ .give c y v) →
  (∀ i, x ≠ .mark i) → ∃ γ, (G.ask m b x).2.2 = { b with gate := γ }
end Graupel.Reshare.Moves.Mirror
