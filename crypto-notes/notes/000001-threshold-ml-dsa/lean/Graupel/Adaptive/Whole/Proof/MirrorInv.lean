import Graupel.Adaptive.Whole.Proof.MemoryGood
import Graupel.Adaptive.Whole.Proof.MirrorReal
/-! # The invariants of the simulation by the layer front -/
noncomputable section
namespace Graupel.Falls.Mirror
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Proof
open Graupel.Falls.Wide (Setting Memory Dealt At Live Content Fixed Seeds Handle Slot Try handle Grows)
open Graupel.Release (Entry)
variable {E : Evaluator}

/-! ## Data whose digests were hashed -/
section
variable (P : Setting E) (l : List (HashInput E))
def HasTask (t : Task) : Prop := .task P.handle t ∈ l
def HasBatch (B : Fixed E) : Prop := HasTask P l B.t ∧ .batch (P.tid B.t) B.L B.coin ∈ l ∧ (∀ b ∈ B.blocks, .block b ∈ l) ∧
  .blocks (P.F.hash (.batch (P.tid B.t) B.L B.coin)) (B.blocks.map fun b => P.F.hash (.block b)) ∈ l
def HasView (W : Content E) : Prop := HasBatch P l W.toFixed ∧ .bodies (W.rid P) W.x ∈ l ∧
  .request (P.F.hash (.bodies (W.rid P) W.x)) W.I W.μ ∈ l
def HasInput : Wide.Input E → Prop
  | .w B _ => HasBatch P l B
  | .value W o _ ct => HasView P l W ∧ .openers (W.view P) o ∈ l ∧ .ciphertext ct ∈ l
  | .lock W o v' _ ct halves => HasView P l W ∧ .openers (W.view P) o ∈ l ∧ .values (W.told P o) v' ∈ l ∧ .ciphertext ct ∈ l ∧
      (∀ k, .half (halves k) ∈ l) ∧ .lock (P.F.hash (.ciphertext ct)) (fun k => P.F.hash (.half (halves k))) ∈ l
  | .response W o v' _ ct => HasView P l W ∧ .openers (W.view P) o ∈ l ∧ .values (W.told P o) v' ∈ l ∧ .ciphertext ct ∈ l
variable {P l} (a : Apart P.F l)
include a
theorem task_inj {t t'} (h : HasTask P l t) (h' : HasTask P l t') (e : P.tid t = P.tid t') : t = t' := by
  cases a _ h _ h' e; rfl
theorem batch_inj {B B' : Fixed E} (h : HasBatch P l B) (h' : HasBatch P l B') (e : B.rid P = B'.rid P) : B = B' := by
  obtain ⟨e1, e2⟩ := HashInput.blocks.inj (a _ h.2.2.2 _ h'.2.2.2 e)
  obtain ⟨e3, e4, e5⟩ := HashInput.batch.inj (a _ h.2.1 _ h'.2.1 e1)
  have e6 : B.blocks = B'.blocks := by
    refine List.ext_getElem (by simpa using congrArg List.length e2) fun i u v => ?_
    have := congrArg (·[i]?) e2
    simp only [List.getElem?_map, List.getElem?_eq_getElem u, List.getElem?_eq_getElem v, Option.map_some, Option.some.injEq] at this
    exact HashInput.block.inj (a _ (h.2.2.1 _ (List.getElem_mem u)) _ (h'.2.2.1 _ (List.getElem_mem v)) this)
  cases B; cases B'; cases task_inj a h.1 h'.1 e3; cases e4; cases e5; cases e6; rfl
theorem view_inj {W W' : Content E} (h : HasView P l W) (h' : HasView P l W') (e : W.view P = W'.view P) : W = W' := by
  obtain ⟨e1, e2, e3⟩ := HashInput.request.inj (a _ h.2.2 _ h'.2.2 e)
  obtain ⟨e4, e5⟩ := HashInput.bodies.inj (a _ h.2.1 _ h'.2.1 e1)
  have := batch_inj a h.1 h'.1 e4
  cases W; cases W'; cases this; cases e2; cases e3; cases e5; rfl
theorem told_inj {W W' : Content E} {o o'} (h : HasView P l W) (h' : HasView P l W') (u : .openers (W.view P) o ∈ l)
    (u' : .openers (W'.view P) o' ∈ l) (e : W.told P o = W'.told P o') : W = W' ∧ o = o' :=
  have := HashInput.openers.inj (a _ u _ u' e); ⟨view_inj a h h' this.1, this.2⟩
theorem name_inj {x y : Wide.Input E} (h : HasInput P l x) (h' : HasInput P l y) (e : x.name P = y.name P) : x = y := by
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  cases x <;> cases y <;> try cases e1
  all_goals obtain ⟨e3, rfl, e4⟩ := Context.mk.inj e2
  · rw [batch_inj a h h' e3]
  · obtain ⟨rfl, rfl⟩ := told_inj a h.1 h'.1 h.2.1 h'.2.1 e3
    cases a _ h.2.2 _ h'.2.2 e4; rfl
  · obtain ⟨e5, rfl⟩ := HashInput.values.inj (a _ h.2.2.1 _ h'.2.2.1 e3)
    obtain ⟨rfl, rfl⟩ := told_inj a h.1 h'.1 h.2.1 h'.2.1 e5
    obtain ⟨e6, e7⟩ := HashInput.lock.inj (a _ h.2.2.2.2.2 _ h'.2.2.2.2.2 e4)
    cases a _ h.2.2.2.1 _ h'.2.2.2.1 e6
    rw [funext fun k => HashInput.half.inj (a _ (h.2.2.2.2.1 k) _ (h'.2.2.2.2.1 k) (congrFun e7 k))]
  · obtain ⟨e5, rfl⟩ := HashInput.values.inj (a _ h.2.2.1 _ h'.2.2.1 e3)
    obtain ⟨rfl, rfl⟩ := told_inj a h.1 h'.1 h.2.1 h'.2.1 e5
    cases a _ h.2.2.2 _ h'.2.2.2 e4; rfl
omit a
variable {l' : List (HashInput E)} (s : l ⊆ l')
include s
theorem HasBatch.mono {B} (h : HasBatch P l B) : HasBatch P l' B := ⟨s h.1, s h.2.1, fun b m => s (h.2.2.1 b m), s h.2.2.2⟩
theorem HasView.mono {W} (h : HasView P l W) : HasView P l' W := ⟨h.1.mono s, s h.2.1, s h.2.2⟩
theorem HasInput.mono {x} (h : HasInput P l x) : HasInput P l' x := by
  cases x
  exacts [HasBatch.mono s h, ⟨h.1.mono s, s h.2.1, s h.2.2⟩, ⟨h.1.mono s, s h.2.1, s h.2.2.1, s h.2.2.2.1, fun k => s (h.2.2.2.2.1 k),
    s h.2.2.2.2.2⟩, ⟨h.1.mono s, s h.2.1, s h.2.2.1, s h.2.2.2⟩]
end

/-! ## The memory only grows -/
/-- The view on which j took the attempt. -/
abbrev took (m : Memory E) (j : Party) (B : Fixed E) (a : Attempt) : Option (Content E) := (m.tries j B a).asked.map (·.1)
theorem took_up {m m' : Memory E} (g : Grows m m') {j B a W} (h : took m j B a = some W) : took m' j B a = some W := by
  obtain ⟨w, a1, e⟩ := Option.map_eq_some_iff.1 h
  exact Option.map_eq_some_iff.2 ⟨w, (g.tries ..).asked _ a1, e⟩
/-- A commitment to w has a handle. -/
theorem at_of_fixed {P : Setting E} {m : Memory E} (g : Wide.Good P m) {j B a f} (h : (m.tries j B a).fixed = some f) :
    ∃ z k, m.bound j B = some z ∧ m.at' j B a = some (⟨j, z, B, a, f.1⟩, k, f.2) := by
  obtain ⟨z, e⟩ := Option.isSome_iff_exists.1 (g.chain.fixed h).1
  obtain ⟨⟨y, e1, e2⟩, -⟩ := g.slots.bound e
  have l := (List.getElem?_eq_some_iff.1 (g.chain.fixed h).2).1
  rw [(g.slots.toss e1 e2).2.2] at l
  have := (g.slots.fit e1).2.2.1; have := g.slots.cap
  exact ⟨z, _, e, Memory.at'_eq.2 ⟨z, y, f, _, e, e1, h, dif_pos (by omega), rfl⟩⟩

/-! ## The state below -/
namespace World
variable (G : World E) (l : List (HashInput E)) (A : Set (Digest × Attempt)) (m : Memory E) (γ : Gate.Record)
/-- The party is corrupted and its keys are shown. -/
def Shown (m : Memory E) (i : Party) : Prop := i ∈ m.book.marked ∧ m.falling ≠ some i
/-- Party j took the attempts of W on the view W and sent its message. -/
def Sent (m : Memory E) (j : Party) (W : Content E) : Prop :=
  W.I.Nonempty ∧ ∀ a ∈ W.I, took m j W.toFixed a = some W ∧ (m.tries j W.toFixed a).sent
structure Low : Prop where
  good : Wide.Good G.P m
  tasks : ∀ t ∈ m.tasks, HasTask G.P l t ∧ ∀ k ∈ t.signers, k.val < G.N
  bound : ∀ j B, (m.bound j B).isSome → HasBatch G.P l B
  asked : ∀ j B a, ∀ w ∈ (m.tries j B a).asked, HasView G.P l w.1 ∧ w.1.μ = G.D.mu G.P.T.pk w.2 ∧ (B.rid G.P, a) ∈ A
  coin : ∀ j s, ∀ y ∈ m.slot j s, ∀ h ∈ handle none y.no, ∀ o ∈ m.opener h, o = G.D.opC j s (G.P.tid y.t)
  opener : ∀ j B a, ∀ u ∈ m.at' j B a, ∀ o ∈ m.opener u.2.1, o = G.D.opW j u.1.s (B.rid G.P) a
  count : ∃ L : List (Fixed E × Attempt), L.Nodup ∧ L.length = m.count ∧ ∀ z ∈ L, (m.settled z.1 z.2).isSome
  flags : m.bad = false ∧ m.book.bad = false ∧ γ.bad = false
  seen : ∀ x ∈ m.book.seen, HasInput G.P l x
  keys : ∀ p, ∀ k ∈ m.keys p, k = G.D.K p
  gone : ∀ B a, ∀ H ∈ m.settled B a, B.t.signers \ H ⊆ m.book.out (.w B a)
  mus : ∀ μ ∈ m.mus, ∃ W : Content E, ∃ a, ∃ H ∈ m.settled W.toFixed a, μ = W.μ ∧ ∀ k ∈ H, took m k W.toFixed a = some W
  freed : ∀ μ ∈ m.freed, ∃ W o v' a ct halves l', μ = W.μ ∧ .lock W o v' a ct halves ∈ m.book.seen ∧ v' a = some l' ∧
    ∀ k ∈ W.t.signers \ m.book.marked, k ∈ m.book.sent (.lock W o v' a ct halves) ∧ ∃ y ∈ m.live k W.toFixed a, Wide.frees G.P G.κ y l'
  sent : ∀ z ∈ γ.sent, ∃ W : Content E, W.view G.P = z.1 ∧ Sent m z.2 W
  star : ∀ d i, ∀ y ∈ γ.star d i, ∃ W : Content E, ∃ s ∈ m.bound i W.toFixed, W.view G.P = d ∧ Sent m i W ∧
    y = (W.t.signers, fun a => if a ∈ W.I then some (G.D.opW i s (W.rid G.P) a) else none)
  read : ∀ e, γ.read e → Shown m e.1.1 ∨ Shown m e.1.2 ∨ ∃ k, e = Gate.edgeOf e.2.1 e.2.2 k ∧ (e.2.1, k) ∈ γ.sent
  free : ∀ d j a, ∀ o ∈ γ.freed d j a, ∃ W : Content E, W.view G.P = d ∧ took m j W.toFixed a = some W ∧
    ∃ u ∈ m.at' j W.toFixed a, m.opened u.2.1 ∧ o = G.D.opW j u.1.s (W.rid G.P) a
  frees : ∀ j B a W, took m j B a = some W → ∀ u ∈ m.at' j B a, m.opened u.2.1 → (γ.freed (W.view G.P) j a).isSome
  picked : ∀ j B a, ∀ p ∈ (m.tries j B a).steered, ∃ w ∈ (m.tries j B a).asked, ∃ r, G.D.steered G.P j w.1 a p.1 r = some p.2
/-- All honest signers have taken the attempts of W on W. -/
def Closed (m : Memory E) (W : Content E) : Prop := ∀ k ∈ W.t.signers \ m.book.marked, ∀ a ∈ W.I, took m k W.toFixed a = some W
/-- On each closed view but those of V, w is fixed. -/
def Fixes (m : Memory E) (V : Content E → Prop) : Prop := ∀ W : Content E, ¬ V W → (∃ j a, took m j W.toFixed a = some W) → Closed m W →
  ∀ a ∈ W.I, (m.settled W.toFixed a).isSome
/-- On each attempt where w is fixed, but those of V, the signers' commitments are opened. -/
def Opens (m : Memory E) (V : Fixed E → Attempt → Party → Prop) : Prop :=
  ∀ B a, ∀ H ∈ m.settled B a, ∀ k ∈ H, ¬ V B a k → ∀ u ∈ m.at' k B a, m.opened u.2.1
def Tidy (m : Memory E) : Prop := Fixes m (fun _ => False) ∧ Opens m fun _ _ _ => False
/-- What the layer front ensures before a request. -/
def Pre : Wide.Call E → Prop
  | .ora _ => m.falling = none ∧ Tidy m
  | .coin _ _ t => HasTask G.P l t ∧ ∀ k ∈ t.signers, k.val < G.N
  | .bind j s => ∀ y ∈ m.slot j s, ∀ B ∈ y.B, HasBatch G.P l B
  | .ask _ B x I msg => HasView G.P l ⟨B, x, I, G.D.mu G.P.T.pk msg⟩ ∧ ∀ a ∈ I, (B.rid G.P, a) ∈ A
  | .emit .. => Tidy m
  | .tell j B a => ∀ y ∈ m.live j B a, HasInput G.P l (y.onValue G.P)
  | .close j B a v' => ∀ y ∈ m.live j B a, ∀ l' ∈ v' a, HasInput G.P l (y.onLock G.P v' l') ∧ HasInput G.P l (y.onResponse G.P v')
  | _ => True
/-- The answer to a request. -/
abbrev ask (x : Wide.Call E) := ans G.D G.κ G.P x m γ
theorem ask_step (x : Wide.Call E) : Wide.Step G.P m (G.ask m γ x).2.1 := by
  have all {Z α : Type} {V : Z → Type} (g : (z : Z) → V z) {q : α → Prop} {p : Prog Z V α} (h : Leaves q p) : q (eval g p) := by
    induction p with
    | ret a => exact h
    | draw d k ih => exact ih _ (h _)
    | ask z k ih => exact ih _ (h _)
  exact all _ (Wide.serve_step G.P _ x m γ)
variable {G l A m γ}
theorem Low.mono (h : G.Low l A m γ) {l' A'} (s : l ⊆ l') (s' : A ⊆ A') : G.Low l' A' m γ :=
  { h with
    tasks := fun t u => ⟨s (h.tasks t u).1, (h.tasks t u).2⟩
    bound := fun j B u => (h.bound j B u).mono s
    asked := fun j B a w u => let ⟨d, e, f⟩ := h.asked j B a w u; ⟨d.mono s, e, s' f⟩
    seen := fun x u => (h.seen x u).mono s }
end World
/-- Each request keeps the invariant, and an oracle call gets the value of the real game's table. -/
def Keeps : Prop := ∀ (E : Evaluator) (G : World E) l A m γ (x : Wide.Call E), Apart G.F l → G.Low l A m γ → G.Pre l A m x →
  G.Low l A (G.ask m γ x).2.1 (G.ask m γ x).2.2
def Reads : Prop := ∀ (E : Evaluator) (G : World E) l A m γ (z : Query), Apart G.F l → G.Low l A m γ → let r := G.ask m γ (.ora z)
  r.1 = G.D.query z ∧ r.2.1 = { m with book := { m.book with bad := r.2.1.book.bad } }

/-! ## The state above -/
/-- The string that a run holds, and the attempts that it uses. -/
def runString : Run E → Option Seed | .coinCommitted _ s .. | .coinOpened _ s .. => some s | _ => none
def Uses : Run E → Digest → Attempt → Prop
  | .opened _ rid _ _ _ kept, d, a => d = rid ∧ (kept a).isSome
  | .told _ rid _ live, d, a => d = rid ∧ (live a).isSome
  | _, _, _ => False
namespace World
variable (G : World E)
abbrev Log' := Log (Adaptive.scheme G.F G.T G.N)
/-- The secrets of a state with none. -/
def fillRun (j : Party) : Run E → Run E
  | .coinCommitted t s tid _ c => .coinCommitted t s tid (G.D.opC j s tid) c
  | .opened t rid view μ x kept => .opened t rid view μ x fun a => (kept a).map fun k => G.kept j k.string rid t.signers a k.block
  | .told t rid view live => .told t rid view fun a => (live a).map fun k => (G.kept j k.1.string rid t.signers a k.1.block, k.2)
  | r => r
def fillBatch (j : Party) (rid : Digest) : Batch E → Batch E
  | .committed t kept => .committed t fun a => (kept a).map fun k => (G.kept j k.1.string rid t.signers a k.1.block, k.2)
  | .ready t view x kept => .ready t view x fun a => (kept a).map fun k => G.kept j k.string rid t.signers a k.block
  | .dropped => .dropped
def fill (j : Party) (s : State E) : State E := ⟨G.sec j, fun r => G.fillRun j (s.run r), fun rid => (s.batch rid).map (G.fillBatch j rid)⟩
/-- The request that names the view W and the message. -/
def request (W : Content E) (msg : Bytes) : Request types := ⟨⟨G.P.T.pk, committee G.T G.N⟩, W.t.signers, msg, .inr (W.rid G.P, W.I)⟩
variable (w : G.Log') (l : List (HashInput E)) (m : Memory E)
/-- In run r, party j ran step W1 on the view W and the message. -/
def Began (j : Party) (r : ℕ) (W : Content E) (msg : Bytes) : Prop := ∃ u v,
  .step j r (.inl (.sign (G.request W msg))) (.openers (W.view G.P) u v) [.release (W.view G.P)] ∈ w.events
/-- The state s of the honest party j agrees with the memory, where fx gives the data of its batches. -/
structure Link (j : Party) (s : State E) (fx : Digest → Option (Fixed E)) : Prop where
  coin : ∀ r t z tid o c, s.run r = .coinCommitted t z tid o c → tid = G.P.tid t ∧ ∃ no, m.slot j z = some ⟨t, no, c, none, none⟩
  listed : ∀ r t z tid o L, s.run r = .coinOpened t z tid o L → tid = G.P.tid t ∧ On (· ∈ t.signers) L ∧
    ∃ no c, m.slot j z = some ⟨t, no, c, some L, none⟩
  strings : ∀ r r', ∀ z ∈ runString (s.run r), z ∈ runString (s.run r') → r = r'
  bound : ∀ B, (m.bound j B).isSome → s.batch (B.rid G.P) ≠ none
  committed : ∀ rid t kept, s.batch rid = some (.committed t kept) → ∃ B ∈ fx rid, ∃ z ∈ m.bound j B, rid = B.rid G.P ∧ t = B.t ∧
    ∀ a, kept a = (m.tries j B a).fixed.map (fun f => (⟨z, f.1, 0, 0⟩, f.2)) ∧ (m.tries j B a).asked = none
  ready : ∀ rid t view x kept, s.batch rid = some (.ready t view x kept) → ∃ B ∈ fx rid, ∃ z ∈ m.bound j B, rid = B.rid G.P ∧ t = B.t ∧
    view = G.F.hash (.bodies rid x) ∧ .bodies rid x ∈ l ∧ ∀ a, ∀ k ∈ kept a, ∃ f ∈ (m.tries j B a).fixed, k = ⟨z, f.1, 0, 0⟩ ∧
      (m.tries j B a).asked = none ∧ On (· ∈ t.signers) (x a).2 ∧ (x a).2 j = some f.2
  opened : ∀ r t rid view μ x kept, s.run r = .opened t rid view μ x kept → ∃ (W : Content E) (msg : Bytes), W.toFixed ∈ fx rid ∧
    ∃ z ∈ m.bound j W.toFixed, rid = W.rid G.P ∧ t = W.t ∧ view = W.view G.P ∧ μ = W.μ ∧ x = W.x ∧ G.Began w j r W msg ∧
      ∀ a, (a ∉ W.I → kept a = none) ∧ (a ∈ W.I → ∃ f ∈ (m.tries j W.toFixed a).fixed, kept a = some ⟨z, f.1, 0, 0⟩ ∧
        (m.tries j W.toFixed a).asked = some (W, msg) ∧ On (· ∈ t.signers) (x a).2 ∧ (m.tries j W.toFixed a).sent ∧
        (m.tries j W.toFixed a).steered = none ∧ ¬ (m.tries j W.toFixed a).told)
  told : ∀ r t rid view live, s.run r = .told t rid view live → ∃ (W : Content E) (msg : Bytes) (o : Seeds), W.toFixed ∈ fx rid ∧
    (m.bound j W.toFixed).isSome ∧ rid = W.rid G.P ∧ t = W.t ∧ view = W.told G.P o ∧ .openers (W.view G.P) o ∈ l ∧ G.Began w j r W msg ∧
    (∃ x, .step j r (.inr (.openers o)) (.valueShares x) [] ∈ w.events) ∧ ∀ a, ∀ k ∈ live a, ∃ y ∈ m.live j W.toFixed a,
      y.W = W ∧ y.o = o ∧ k = (⟨y.s, y.b, 0, 0⟩, y.pick) ∧ (m.tries j W.toFixed a).asked = some (W, msg) ∧
      (m.tries j W.toFixed a).told ∧ (m.tries j W.toFixed a).closed = none
  uses : ∀ r r' d a, Uses (s.run r) d a → Uses (s.run r') d a → r = r'
/-- The log and the record k hold what the memory says of each party. -/
structure Logged (k : List Entry) : Prop where
  asked : ∀ j B a, ∀ y ∈ (m.tries j B a).asked, (m.tries j B a).sent ∧ ∃ r, G.Began w j r y.1 y.2
  closed : ∀ j B a, ∀ v ∈ (m.tries j B a).closed, ∀ y ∈ m.live j B a, ∃ r msg, (m.tries j B a).asked = some (y.W, msg) ∧
    G.Began w j r y.W msg ∧ (∃ x, .step j r (.inr (.openers y.o)) (.valueShares x) [] ∈ w.events) ∧
    (∃ x, .step j r (.inr (.values v.1)) (.responseShares x) [] ∈ w.events) ∧
    (Wide.frees G.P G.κ y v.2 → (j, r, (y.onLock G.P v.1 v.2).context G.P, (y.onResponse G.P v.1).context G.P) ∈ k)
  noted : ∀ i r x o n, .step i r x o n ∈ w.events → ∀ y ∈ n, ∃ q d, x = .inl (.sign q) ∧ i ∈ q.signers ∧ y = .release d
  once : ∀ i r t t', w.Started i r t → w.Started i r t' → t = t'
/-- The relation between the real game and the layer front over the requests. -/
structure Rel (s : Real G.F G.T G.N) (h : Holding G.F G.T G.N) (m : Memory E) (γ : Gate.Record) : Prop where
  log : s.g.log = h.log
  pub : h.log.pub = table G.κ
  low : G.Low s.hashed (Adaptive.attempts G.F G.T G.N h.log) m γ
  tidy : Tidy m
  calm : m.falling = none
  marked : ∀ j, j ∈ m.book.marked ↔ h.log.Corrupt j
  state : ∀ j, (s.g.state j).1 = G.fill j (h.state j)
  open' : ∀ j, (h.state j).secrets = { G.sec j with share := 0, keys := 0 }
  past : ∀ j, s.g.state j = eval (G.code j) (history (G.sec j) (h.notes.past j))
  next : m.next ≤ Adaptive.blocks G.F G.T G.N h.log
  cap : (Adaptive.attempts G.F G.T G.N h.log).ncard ≤ 2 ^ 60
  strings : ∀ j z, (m.slot j z).isSome → z ∈ s.strings ∧ ∃ y ∈ h.notes.past j, y.2.2 = z
  tries : ∀ j B a, (m.tries j B a).fixed.isSome → (j, B, a) ∈ h.notes.tries
  views : ∀ j B a, ∀ W ∈ took m j B a, W ∈ h.notes.views
  link : ∀ j, ¬ h.log.Corrupt j → G.Link h.log s.hashed m j (h.state j) (h.notes.fixed j)
  logged : G.Logged h.log m s.entries
/-- The dealt shares lie on one polynomial of degree below T. -/
structure Fits : Prop where
  (one : 1 ≤ G.T) (room : G.T ≤ G.N) (most : G.N ≤ 128) (shares : ∃ a, G.κ.2 = shares G.T (ringElement G.κ.1.x') a)
end World
end Graupel.Falls.Mirror
