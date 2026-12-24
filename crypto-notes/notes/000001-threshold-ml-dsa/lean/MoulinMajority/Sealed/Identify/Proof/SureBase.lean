import MoulinMajority.Sealed.Identify.Proof.Plan
import MoulinMajority.Sealed.Witness.Steps
import MoulinMajority.Sealed.Proof.NodesStill
import MoulinMajority.Sealed.Proof.NodesDepth
/-! # The coordinator at a fixed table: rules, and what ties its record to the processes -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}

/-! ## Rules -/
/-- The state of the game, and a trace of the salts that were due, with what was held and the state at that time. -/
abbrev St (D : Form G V) := Config (layered D) × List (Shot G × Held G × Config (layered D))
abbrev Code (D : Form G V) := Prog (Threshold.Move (layered D) ⊕ Held G × Seen G V) (Two Threshold.Move.Reply fun _ => Answer G)
section
variable (o : Table G)
def does (x : Threshold.Move (layered D)) (z : St D) : x.Reply × St D := ((eval o ((model D).answer x z.1)).1, (eval o ((model D).answer x z.1)).2, z.2)
def noted (x : Held G × Seen G V) (z : St D) : St D := (z.1, x.2.salt.elim z.2 fun u => (u, x.1, z.1) :: z.2)
def Free (m : Held G) : St D → St D → Prop := Relation.ReflTransGen fun z z' => ∃ x, ¬ m.Holds x ∧ z' = (does o x z).2
def Wp : Code D α → St D → (α → St D → Prop) → Prop
  | .ret a, z, Q => Q a z
  | .draw p k, z, Q => ∀ b ∈ p.support, Wp (k b) z Q
  | .ask (.inl x) k, z, Q => Wp (k (does o x z).1) (does o x z).2 Q
  | .ask (.inr x) k, z, Q => ∀ a z', Free o x.1 z z' → Wp (k a) (noted x z') Q
def Gives (p : Coordinator D α) (m : Held G) (z : St D) (Q : α → Held G → St D → Prop) : Prop := Wp o (p m) z fun r => Q r.1 r.2
def Steady (I : St D → Prop) : Prop := (∀ x z, I z → I (does o x z).2) ∧ ∀ x z, I z → I (noted x z)
end
def Le (m m' : Held G) : Prop := m.procs ⊆ m'.procs ∧ m.missed ⊆ m'.missed ∧ m.read ⊆ m'.read
theorem Le.refl (m : Held G) : Le m m := ⟨List.Subset.refl _, Subset.refl _, List.Subset.refl _⟩
theorem Le.trans {m m' m'' : Held G} (h : Le m m') (h' : Le m' m'') : Le m m'' := ⟨List.Subset.trans h.1 h'.1, Subset.trans h.2.1 h'.2.1, List.Subset.trans h.2.2 h'.2.2⟩
variable {o : Table G} {m : Held G} {z z' : St D}
section
variable {p : Code D α} {Q Q' : α → St D → Prop}
theorem Steady.free {I : St D → Prop} (hI : Steady o I) (h : Free o m z z') (hz : I z) : I z' := by
  induction h with
  | refl => exact hz
  | tail _ h ih => obtain ⟨x, -, rfl⟩ := h; exact hI.1 x _ ih
theorem Wp.both {I : St D → Prop} (hI : Steady o I) (hz : I z) (h : Wp o p z Q) (hQ : ∀ a z', I z' → Q a z' → Q' a z') : Wp o p z Q' := by
  induction p generalizing z with
  | ret a => exact hQ _ _ hz h
  | draw p k ih => exact fun b hb => ih b hz (h b hb)
  | ask x k ih =>
    rcases x with x | x
    · exact ih _ (hI.1 x z hz) h
    · exact fun a z' hf => ih _ (hI.2 _ _ (hI.free hf hz)) (h a z' hf)
theorem Wp.trivial : Wp o p z fun _ _ => True := by
  induction p generalizing z with
  | ret a => exact True.intro
  | draw p k ih => exact fun b _ => ih b
  | ask x k ih => rcases x with x | x; exacts [ih _, fun _ _ _ => ih _]
theorem Wp.bind {f : α → Code D β} {Q : β → St D → Prop} (h : Wp o p z fun a z' => Wp o (f a) z' Q) : Wp o (p.bind f) z Q := by
  induction p generalizing z with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    rcases x with x | x
    · exact ih _ h
    · exact fun a z' hf => ih _ (h a z' hf)
theorem Wp.and (h : Wp o p z Q) (h' : Wp o p z Q') : Wp o p z fun a z' => Q a z' ∧ Q' a z' := by
  induction p generalizing z with
  | ret a => exact ⟨h, h'⟩
  | draw p k ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x k ih =>
    rcases x with x | x
    · exact ih _ h h'
    · exact fun a z' hf => ih _ (h a z' hf) (h' a z' hf)
end
section
variable {p : Coordinator D α} {Q Q' : α → Held G → St D → Prop}
theorem Gives.both {I : St D → Prop} (hI : Steady o I) (hz : I z) (h : Gives o p m z Q) (hQ : ∀ a m' z', I z' → Q a m' z' → Q' a m' z') :
    Gives o p m z Q' := Wp.both hI hz h fun _ _ => hQ _ _ _
theorem Gives.mono (h : Gives o p m z Q) (hQ : ∀ a m' z', Q a m' z' → Q' a m' z') : Gives o p m z Q' :=
  h.both (I := fun _ => True) ⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩ trivial fun _ _ _ _ => hQ _ _ _
theorem Gives.and (h : Gives o p m z Q) (h' : Gives o p m z Q') : Gives o p m z fun a m' z' => Q a m' z' ∧ Q' a m' z' := Wp.and h h'
theorem Gives.pure {a : α} (h : Q a m z) : Gives o (Pure.pure a) m z Q := h
theorem Gives.bind {f : α → Coordinator D β} {Q : β → Held G → St D → Prop} (h : Gives o p m z fun a m' z' => Gives o (f a) m' z' Q) :
    Gives o (p >>= f) m z Q := Wp.bind h
theorem Gives.map {f : α → β} {Q : β → Held G → St D → Prop} (h : Gives o p m z fun a => Q (f a)) : Gives o (f <$> p) m z Q := Wp.bind h
theorem Gives.move {x : Threshold.Move (layered D)} {Q : x.Reply → Held G → St D → Prop} (h : Q (does o x z).1 m (does o x z).2) :
    Gives o (Identify.move x) m z Q := h
theorem Gives.point {x : Point G} {Q : x.Ans → Held G → St D → Prop} (h : Q (o (.inr x)) m z) : Gives o (Identify.point x) m z Q := h
theorem Gives.hear {v : Seen G V} {Q : Answer G → Held G → St D → Prop} (h : ∀ a z', Free o m z z' → Q a m (noted (m, v) z')) : Gives o (askCorrupt v) m z Q := h
theorem Free.trace (h : Free o m z z') : z'.2 = z.2 := by
  induction h with
  | refl => rfl
  | tail _ h ih => obtain ⟨x, -, rfl⟩ := h; exact ih
theorem Gives.drawn {p : PMF α} (h : ∀ a ∈ p.support, Q a m z) : Gives o (Identify.drawn p) m z Q := fun a u => h a u
theorem Gives.modify {f : Held G → Held G} {Q : PUnit → Held G → St D → Prop} (h : Q ⟨⟩ (f m) z) : Gives o (_root_.modify f) m z Q := h
theorem Gives.oracles {p : X α} (hp : NoDraw p) (h : Q (eval (fun x => o (.inl x)) p) m z) : Gives o (Identify.oracles p) m z Q := by
  refine Wp.bind (p := p.via _) ?_
  induction p with
  | ret a => exact h
  | draw q k ih => exact hp.elim
  | ask x k ih => exact ih _ (hp _) h
/-- Code that only calls oracles gives one value and changes nothing. -/
def Reading (o : Table G) (p : Coordinator D α) (a : α) : Prop := ∀ m z (Q : α → Held G → St D → Prop), Q a m z → Gives o p m z Q
theorem Reading.pure (a : α) : Reading o (Pure.pure a : Coordinator D α) a := fun _ _ _ h => h
theorem Reading.point (x : Point G) : Reading o (Identify.point x : Coordinator D _) (o (.inr x)) := fun _ _ _ h => h
theorem Reading.bind {p : Coordinator D α} {f : α → Coordinator D β} {a b} (h : Reading o p a) (h' : Reading o (f a) b) : Reading o (p >>= f) b :=
  fun m z Q u => Gives.bind (h m z _ (h' m z Q u))
theorem Reading.map {p : Coordinator D α} (f : α → β) {a} (h : Reading o p a) : Reading o (f <$> p) (f a) := fun m z _ u => Gives.map (h m z _ u)
theorem Reading.each {n : ℕ} {f : Fin n → Coordinator D α} {v : Fin n → α} (h : ∀ j, Reading o (f j) (v j)) : Reading o (Common.each n f) v := by
  induction n with
  | zero => exact fun m z Q u => Gives.pure (by convert u)
  | succ n ih =>
    have := (h 0).bind (f := fun a => Common.each n (fun i => f i.succ) >>= fun y => Pure.pure (Fin.cons (α := fun _ => α) a y)) ((ih fun j => h j.succ).bind (.pure _))
    exact fun m z Q u => this m z Q (by convert u; exact Fin.cons_self_tail v)
theorem Reading.mapM {γ : Type} {f : γ → Coordinator D α} {v : γ → α} (l : List γ) (h : ∀ j ∈ l, Reading o (f j) (v j)) : Reading o (l.mapM f) (l.map v) := by
  induction l with
  | nil => exact .pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a (.head _)).bind ((ih fun j u => h j (.tail _ u)).bind (.pure _))
end

/-! ## The machines -/
/-- The table, the pair keys, the stores and the public value, which no move changes. -/
structure World (D : Form G V) where (o : Table G) (K : Party G × Party G → Dig) (recs : Shares G) (hedge : Party G → Dig) (pub : (types G V).Pub)
variable (w : World D)
def World.st (i : Party G) : Store G := (mine w.recs i, fun j => w.K (pairOf i j), w.hedge i)
def World.keys (i j : Party G) : Dig := w.K (pairOf i j)
structure Base (z : St D) : Prop where
  (pub : z.1.log.pub = w.pub) (bad : ∀ i, z.1.log.Corrupt i ↔ i ∈ G.corrupt) (st : ∀ i, (z.1.state i).1 = w.st i) (kept : w.pub.1 = w.recs.map (·.2.1))
def proc (z : St D) (j : Party G) (p : ℕ) : Option (Proc G) := (z.1.state j).2.procs p
/-- Sums or tags clash. -/
def Clashed (m : Held G) : Prop := ∃ x ∈ m.read, x.Clash w.o w.keys
/-- Held processes stay as they are, but the processes c of the parties s. -/
def Spared (s : Finset (Party G)) (c : Party G → ℕ) (m : Held G) (z z' : St D) : Prop :=
  ∀ j p a, (j, p) ∈ m.procs → j ∉ G.corrupt → ¬ (j ∈ s ∧ p = c j) → proc z j p = some a → proc z' j p = some a
/-- The code gives inputs to the processes c of the parties s alone. If quiet is set, it draws no salt and notes no disclosure. -/
def Spares (s : Finset (Party G)) (c : Party G → ℕ) (quiet : Bool) (p : Coordinator D α) : Prop := ∀ m z, Base w z →
  Gives w.o p m z fun _ m' z' => Base w z' ∧ Le m m' ∧ Spared s c m z z' ∧ (quiet → z'.2 = z.2 ∧ m'.shown = m.shown)
/-- Unlined, on held processes. -/
def Crooked (m : Held G) (z : St D) : Prop := ∃ (S : _) (key : _) (K : _) (rid th : Dig) (b : Party G → Phase G),
  let t : Task G := .batch S key K; key ∈ w.pub.1 ∧ t.Ok ∧ (∀ j ∈ t.signers \ G.corrupt, ∃ p a, (j, p) ∈ m.procs ∧ proc z j p = some a ∧ a.live ∧ a.t = t ∧
    a.rid = rid ∧ a.th = th ∧ a.memory.phases 0 = some (b j)) ∧ ¬ Lined t.afterCommit fun j => (b j).own
/-- The finding is sound, where a misfit lies on the signers. -/
def True' (t : Task G) (y : Finding G) (m : Held G) : Prop :=
  y.Sound t.committee G.corrupt (G.corrupt ∪ m.missed) (if y.misfit.isSome then t.afterCommit.sortedParties else t.sortedParties)
/-- The words x come from the words said of honest parties, or from the cheaters. -/
def Heard (s : Finset (Party G)) (opens : Bool) (x said : Party G → Word G) (m : Held G) : Prop :=
  ∀ j ∈ s \ G.corrupt, x j = .nothing ∧ j ∈ m.missed ∨ x j = said j ∧ (opens → said j ≠ .nothing)
/-- What process a of party j makes of the input x. -/
def took (armed : List (Request (types G V))) (j : Party G) (a : Proc G) (x : Input G V) : Option (Word G × Proc G) :=
  eval (wants w.o j (w.st j)) (a.take j D (w.st j).1 armed x)
def aged (a b : Proc G) : Proc G := { b with age := if b.depth = 0 then 0 else a.age + 1 }
/-- A complaint about a corrupt party of S. -/
def Blames (S : Finset (Party G)) (j : Party G) (x : Word G) : Prop := ∃ i ∈ S.erase j ∩ G.corrupt, x = .complaint i
/-- The sealed word of party j on the bytes y. -/
def closed (l : Label) (v : Dig) (s : Finset (Party G)) (last : Bool) (j : Party G) (y : Bytes) : Word G := .sealed (wants w.o j (w.st j) (.close l v s last y))

/-! ## What an honest party holds in a batch -/
def runKey (i j : Party G) (rid : Dig) : Dig := w.o (.inr (.keyed (w.K (pairOf i j)) (.run rid (pairOf i j))))
def streams (i : Party G) (rid : Dig) (j : Party G) : PairStreams × PairStreams :=
  (w.o (.inr (.streams (runKey w i j rid) i j)), w.o (.inr (.streams (runKey w i j rid) j i)))
def seeds (i : Party G) (s : Source) (first : Dig) : Fin 64 → Dig := wants w.o i (w.st i) (.seeds s first)
/-- The dither under a seed. -/
def dithered (u rid salt : Dig) (j : Party G) (k : Fin 64) : Pair := ditherAt j (w.o (.inr (.dither u rid salt j k)))
theorem reading_expand (u rid salt j k) : Reading w.o (expand u rid salt j k : Coordinator D _) (dithered w u rid salt j k) := .map _ (.point _)
/-- The draws, the hash after round 1, and the hash on which the processes stand. -/
structure Seat (G : Setup) where (source : Party G → Source) (first old : Dig)
variable (t : Task G) (h : Record G) (e : Seat G)
/-- The reply y.2 was formed from the messages y.1 after the rounds of l. -/
def Formed (salt : Dig) (l : RoundLog G) (y : (Party G → Message G) × View G) : Prop := let n := l.rounds.length; let r := y.2.broadcast
  r = (replyTo t false y.1 r).broadcast ∧ r.request = ([], []) ∧
  (∀ j, (y.2.priv j).received = if t.slots = 0 then ((replyTo t false y.1 r).priv j).received else fun d _ => l.gives t (n + 1) y.1 d j) ∧
  (t.slots ≠ 0 → n = 10 → r.word = l.clear t y.1) ∧ (n = 1 → r.sid = salt) ∧ (n = 2 → #r.audited = t.audits ∧ r.audited ⊆ range t.candidates)
/-- What party j holds before the last reply of the record. -/
def own (j : Party G) : PartyState G :=
  ⟨streams w j h.rid, h.log.rounds.dropLast.zipIdx.foldl (fun x y => t.receives y.2 x (y.1.2.priv j).received) 0,
    if 3 ≤ h.log.rounds.length ∧ j ∈ t.rounders then nth fun k : Fin 64 => dithered w (seeds w j (e.source j) e.first k) h.rid h.salt j k else 0⟩
/-- Process a of party j waits for the last reply of the record, before the commit point. -/
structure Waits (j : Party G) (a : Proc G) : Prop where
  (live : a.live) (task : a.t = t) (source : a.source = e.source j) (nonce : a.nonce = h.nonces j) (rid : a.rid = h.rid) (first : a.first = e.first)
  (th : a.th = e.old) (past : a.past = h.past.tail) (phases : ∀ k, a.memory.phases k = none) (admits : Admits j (w.st j).1 t)
  batch : ∃ b s k, a.memory.batch = some b ∧ b.party = j ∧ b.transcript = ⟨t, h.past.tail ++ [({} : Broadcast G)]⟩ ∧ b.own = own w t h e j ∧
    (t.plan.party t j).after h.log.gots.dropLast = .send s k ∧ b.wait = some k ∧ ∃ y ∈ h.log.rounds.getLast?, b.log.head? = some (s, y.1 j)
/-- The record has at least the rounds 1 and 2, and the processes c wait for its last reply. -/
structure Tied (c : Party G → ℕ) (m : Held G) (z : St D) : Prop where
  (two : 2 ≤ h.log.rounds.length) (head : h.log.rounds.head? = some (fun _ => {}, {}))
  formed : ∀ n y, 1 ≤ n → h.log.rounds[n]? = some y → Formed t h.salt { rounds := h.log.rounds.take n } y
  procs : ∀ j ∈ taggers t h.log.rounds.length \ G.corrupt, (j, c j) ∈ m.procs ∧ ∃ a, proc z j (c j) = some a ∧ Waits w t h e j a
  /-- Each message of an honest party is the one that its steps give on what it holds now. -/
  sent : ∀ j ∈ t.parties \ G.corrupt, ∀ n y s k, 1 ≤ n → h.log.rounds[n]? = some y → (t.plan.party t j).after (h.log.gots.take n) = .send s k →
    y.1 j = s.body (own w t h e j)
  seeds : ∀ j ∈ t.parties \ G.corrupt, h.seeds j = (places t j).map fun k => w.o (.inr (.bindSeed (seeds w j (e.source j) e.first k) (h.nonces j) j k))
  keys : ∀ j ∈ t.parties \ G.corrupt, h.keys j = (partners t j).map fun i => w.o (.inr (.bindKey (runKey w j i h.rid) h.rid (pairOf j i)))
/-- The input x for party j is the last reply of the record. Its hash and its sum pass, and so do the tags of honest parties. -/
def Valid (j : Party G) (x : Input G V) : Prop := let n := h.log.rounds.length; let s := taggers t (n - 1)
  ∃ y ∈ h.log.rounds.getLast?, ∃ tags sum list, x = .reply y.2.broadcast (y.2.priv j).received tags sum list ∧
    list j = w.o (.inr (.hash (.part (y.2.priv j).received tags sum))) ∧ sum = (if n = 2 then none else some (dueAt w.o w.K .view e.old s j)) ∧
    h.th = w.o (.inr (.hash (.view e.old y.2.broadcast (only s list)))) ∧
    ∀ i ∈ t.parties \ G.corrupt, ∀ u k, (t.plan.party t i).after h.log.gots.dropLast = .send u k → i ∈ u.echo → j ∈ t.signers.erase i → tags i = echoAt w.o w.K i j e.old ((y.1 i).entry j)
/-- The processes c have sent their nonces, and x is the reply to round 1. -/
def Fresh (c : Party G → ℕ) (x : Party G → Input G V) (m : Held G) (z : St D) : Prop := ∃ list : Party G → Dig,
  h.log.rounds = [(fun _ => {}, {})] ∧ h.nonces = only t.parties h.nonces ∧ list = only t.parties (fun _ => w.o (.inr (.hash (.part 0 0 none)))) ∧
  h.rid = w.o (.inr (.hash (.rid t h.nonces))) ∧ h.th = w.o (.inr (.hash (.view h.rid {} list))) ∧ e.first = h.th ∧ x = (fun _ => .first h.nonces list) ∧
  ∀ j ∈ t.parties \ G.corrupt, (j, c j) ∈ m.procs ∧ Admits j (w.st j).1 t ∧ proc z j (c j) = some { t := t, source := e.source j, nonce := h.nonces j }
/-- When the first salt is due, the processes have sent their deals and wait. -/
def ShotOk (x : Shot G × Held G × Config (layered D)) : Prop := ∀ j ∈ x.1.t.parties \ G.corrupt, (j, x.1.c j) ∈ x.2.1.procs ∧
  ∃ a b s, (x.2.2.state j).2.procs (x.1.c j) = some a ∧ a.live ∧ a.t = x.1.t ∧ a.rid = x.1.h.rid ∧ a.nonce = x.1.h.nonces j ∧ a.first = x.1.h.th ∧ a.th = x.1.h.th ∧
    a.depth = 1 ∧ a.age = 1 ∧ a.waits ∧ a.memory.batch = some b ∧ b.own = ⟨streams w j a.rid, 0, 0⟩ ∧ b.log.head? = some (s, x.1.b j) ∧
    x.1.h.seeds j = (places a.t j).map (fun k => w.o (.inr (.bindSeed (seeds w j a.source a.first k) a.nonce j k))) ∧
    x.1.h.keys j = (partners a.t j).map fun i => w.o (.inr (.bindKey (runKey w j i a.rid) a.rid (pairOf j i)))
/-- Honest parties disclosed their true seeds and run keys. -/
def ShownOk (x : Shown G) : Prop := ∃ e : Seat G, ∀ j ∈ x.t.parties \ G.corrupt, (∀ k ∈ places x.t j, x.seed j k = seeds w j (e.source j) e.first k) ∧
  (∀ i ∈ partners x.t j, x.key j i = runKey w j i x.h.rid) ∧
  x.h.seeds j = (places x.t j).map fun k => w.o (.inr (.bindSeed (seeds w j (e.source j) e.first k) (x.h.nonces j) j k))
def Traced (m : Held G) (z : St D) : Prop := (∀ x ∈ z.2, ShotOk w x) ∧ ∀ x ∈ m.shown, ShownOk w x
/-- The steps of a batch after its commit point. -/
def rest (dec : Reader G) (pub : List KeyInfo) (i : Party G) (key : KeyInfo) (c : Party G → ℕ) (n : ℕ) (κ : PrepResult G) (x : Party G → Input G V) :
    Coordinator D (Option (Finding G) × Bool) := do
  let word := h.log.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word)
  match ← late dec t i c none (openMaskedKey t.afterCommit i key word κ.revealed) h x false none with
  | .inr (some p, h) => phases dec t pub i c h n p false
  | y => pure (y.getLeft?, false)
end MoulinMajority.Sealed.Identify.Sure
