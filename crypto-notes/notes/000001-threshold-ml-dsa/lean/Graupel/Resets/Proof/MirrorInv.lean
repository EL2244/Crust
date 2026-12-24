import Graupel.Resets.Proof.MemoryGood
import Graupel.Resets.Proof.MirrorPlan
/-! # Graupel under copies: the invariants of the simulation by the layer front -/
noncomputable section
namespace Graupel.Resets.Mirror
open Classical Finset Function Common Graupel.Proof Graupel.Falls
open Common.Hop (eval)
open Graupel.Falls.Mirror (go HasTask HasBatch HasView HasInput)
open Graupel.Resets.Wide (Memory At Live Content Fixed Seeds Handle handle)
variable {E : Evaluator}

/-! ## The game on random functions alone -/
/-- Each process goes on, with more steps or none. -/
def Extends (w w' : World E) : Prop := ∀ p ∈ w.procs, ∃ p' ∈ w'.procs, p'.start = p.start ∧ p.past <:+ p'.past
/-- In one process, a list is kept once, an attempt is taken once, and each step of a signing run comes once. -/
structure Orderly (l : List (Event E)) : Prop where
  keeps : ∀ e ∈ l, ∀ e' ∈ l, (∃ o, e.output = .coinOpener o) → (∃ o, e'.output = .coinOpener o) → e = e'
  takes : ∀ e ∈ l, ∀ e' ∈ l, ∀ S rid I msg S' rid' I' msg', e.input = .sign S rid I msg → e'.input = .sign S' rid' I' msg' →
    (e.run = e'.run ∨ ∃ a ∈ I, a ∈ I') → e = e'
  tells : ∀ e ∈ l, ∀ e' ∈ l, e.run = e'.run → (∃ u, e.output = .valueShares u) → (∃ u, e'.output = .valueShares u) → e = e'
  shuts : ∀ e ∈ l, ∀ e' ∈ l, e.run = e'.run → (∃ u, e.output = .responseShares u) → (∃ u, e'.output = .responseShares u) → e = e'
/-- The run is in the steps on the coin. -/
def Early : Run E → Prop | .coinCommitted .. | .coinOpened .. => True | _ => False
namespace Scene
variable (G : Scene E)
/-- No two hashed inputs collide, no commitment to a coin has two openers, and no opener came from two points. -/
def Clean (n : Notes E) : Prop := Apart G.F n.hashed ∧ n.Binding ∧ n.Distinct
/-- The left side can still win. -/
def Alive (s : Real E) : Prop := G.Clean s.notes ∧ s.world.Within G.C
/-- The lists hold the calls of step B1 for the start x. -/
def Noted (n : Notes E) (x : Start) : Prop := HasTask G.P n.hashed x.task ∧
  ((x.party, x.string, ⟨G.P.tid x.task, 0, 0⟩), G.opC x) ∈ n.drawn ∧ ((G.P.tid x.task, x.party, G.opC x), G.commit x) ∈ n.sealed
/-- The process that the start x and the inputs give, newest first. An input that does not reach the code changes nothing. -/
def replay (x : Start) : List (ℕ × Input) → Process E
  | [] => ⟨x, (eval (G.code x.party) (begin (G.dealt x.party) x)).2, []⟩
  | y :: l => let p := replay x l
      if Takes (p.past.map (·.run)) y.1 y.2 then p.after y.1 y.2 (eval (G.code x.party) (step p.state y.1 y.2)) else p
/-- What holds of the left side in each run. -/
structure Sound (s : Real E) : Prop where
  (table : s.world.table = G.P.T) (dealt : s.world.dealt = G.dealt)
  honest : ∀ p ∈ s.world.procs, p.start.party ∉ G.C ∧ p.state.secrets = G.sec p.start.party ∧ G.Noted s.notes p.start
  replay : ∀ p ∈ s.world.procs, p = G.replay p.start p.history
  orderly : ∀ p ∈ s.world.procs, Orderly p.past
  own : ∀ p ∈ s.world.procs, ∀ L, p.Keeps L → L p.start.party = some (G.commit p.start)

/-! ## The memory below, against a state s of the left side -/
variable (s : Real E) (m : Memory E)
/-- p is a process of the start under which party j is bound to B. -/
def Of (p : Process E) (j : Party) (B : Fixed E) : Prop := p ∈ s.world.procs ∧ ∃ b ∈ m.bound (j, B), p.start = ⟨j, b.1, B.t⟩
/-- In run r the process ran step W1 on the view W and the message. -/
def Took (p : Process E) (r : ℕ) (W : Content E) (msg : Bytes) : Prop := W.μ = G.D.mu G.P.T.pk msg ∧ msg ∈ s.msgs ∧
  ∃ e ∈ p.past, e.run = r ∧ e.input = .sign W.t.signers (W.rid G.P) W.I msg ∧ ∃ u v, e.output = .openers (W.view G.P) u v
/-- It answered the openers o in step W2. -/
def Told (p : Process E) (r : ℕ) (o : Seeds) : Prop := ∃ e ∈ p.past, e.run = r ∧ e.input = .openers o ∧ ∃ u, e.output = .valueShares u
/-- It answered the values v' in step W3, with the attempt y among those that were live. -/
def Shut (p : Process E) (r : ℕ) (y : Live E) (v' : ByAttempt (Fin P4)) : Prop := ∃ e ∈ p.past, e.run = r ∧ e.input = .values v' ∧
  (∃ u, e.output = .responseShares u) ∧ ∃ live, e.before = .told y.W.t (y.W.rid G.P) (y.W.told G.P y.o) live ∧ live y.a = some (G.held y)
/-- The lists hold the tests of the openers o. -/
def Tested (t : Task) (o : ByParty Opener) : Prop := ∀ k ∈ t.signers,
  ((G.P.tid t, k, (o k).getD 0), (G.D.seal (.coin (G.P.tid t) k) ((o k).getD 0)).1) ∈ s.notes.sealed
/-- Each entry of the memory has its value at the tables and its origin in a process, and the flag is not set. -/
structure Low : Prop where
  (good : Wide.Good G.P m) (calm : ¬ m.bad)
  tasks : ∀ t ∈ m.tasks, HasTask G.P s.notes.hashed t
  slot : ∀ x, ∀ y ∈ m.slot x, y.c = G.commit x ∧ (∃ p ∈ s.world.procs, p.start = x) ∧
    ∀ h : Handle, handle none y.no = some h → ∀ o ∈ m.opener h, o = G.opC x
  kept : ∀ x L, ∀ k ∈ m.kept (x, L), s.world.Keeps x L ∧ ∀ B ∈ k.B, (∃ o, G.tossed x.task L o = some B ∧ G.Tested s x.task o) ∧
    (B ∈ m.born ∨ ∃ L', L' ≠ L ∧ (m.kept (x, L')).isSome)
  bound : ∀ j B, (m.bound (j, B)).isSome → HasBatch G.P s.notes.hashed B
  fixed : ∀ j B a, ∀ f ∈ m.fixed (j, B, a), ∀ b ∈ m.bound (j, B), f.2 = G.fixes ⟨j, b.1, B, a, f.1⟩
  opener : ∀ j B a, ∀ u ∈ m.at' j B a, ∀ o ∈ m.opener u.2.1, o = G.opW j u.1.s (B.rid G.P) a
  asked : ∀ j W, ∀ msg ∈ m.asked (j, W), HasView G.P s.notes.hashed W ∧ ∃ p r, Of s m p j W.toFixed ∧ G.Took s p r W msg
  sent : ∀ j W, ∀ y ∈ m.sent (j, W), ∀ b ∈ m.bound (j, W.toFixed), y = G.message j b.1 W
  steered : ∀ z, ∀ p ∈ m.steered z, ∀ b ∈ m.bound (z.j, z.W.toFixed), G.steered z (G.opW z.j b.1 (z.W.rid G.P) z.a) = some p
  told : ∀ z, ∀ v ∈ m.told z, (∀ y ∈ m.live z, v = G.told y) ∧
    ∃ p r msg, Of s m p z.j z.W.toFixed ∧ G.Took s p r z.W msg ∧ Told p r z.o
  closed : ∀ z v', ∀ v ∈ m.closed (z, v'), ∀ y ∈ m.live z, (∀ l' ∈ v' z.a, v = G.closed y v' l') ∧
    ∃ p r msg, Of s m p z.j z.W.toFixed ∧ G.Took s p r z.W msg ∧ Told p r z.o ∧ G.Shut p r y v'
  seen : ∀ x ∈ m.book.seen, HasInput G.P s.notes.hashed x
  starts : ∃ U : Finset Start, #U = m.starts ∧ ∀ x ∈ U, (m.slot x).isSome
  next : ∃ U : Finset (Start × ByParty Digest), m.next = ∑ z ∈ U, (z.1.task.extra.val + 1) ∧ ∀ z ∈ U, (m.kept z).isSome
  mus : ∀ μ ∈ m.mus, ∃ W : Content E, ∃ a, m.settled (W.toFixed, a) = some W ∧ μ = W.μ
  freed : ∀ μ ∈ m.freed, ∃ W o v' a ct halves, ∃ l' ∈ v' a, μ = W.μ ∧ m.Closed G.P (.lock W o v' a ct halves) ∧
    ∀ k ∈ G.P.honest W.t.signers, ∃ y ∈ m.live ⟨k, W, o, a⟩, Wide.frees G.P G.κ y l'
/-- What the layer front ensures before a request, where s is the state of the left side after the move. -/
def Pre : Wide.Call E → Prop
  | .coin x => ∃ p ∈ s.world.procs, p.start = x
  | .reveal x L => s.world.Keeps x L
  | .toss x L o => ∀ B ∈ G.tossed x.task L o, HasBatch G.P s.notes.hashed B ∧ G.Tested s x.task o
  | .ask j B x I msg => let W : Content E := ⟨B, x, I, G.D.mu G.P.T.pk msg⟩
      HasView G.P s.notes.hashed W ∧ ∃ p r, Of s m p j B ∧ G.Took s p r W msg
  | .tell z => ∀ y ∈ m.live z, HasInput G.P s.notes.hashed (y.onValue G.P) ∧
      ∃ p r msg, Of s m p z.j z.W.toFixed ∧ G.Took s p r z.W msg ∧ Told p r z.o
  | .close z v' => ∀ y ∈ m.live z, ∀ l' ∈ v' z.a, HasInput G.P s.notes.hashed (y.onLock G.P v' l') ∧
      HasInput G.P s.notes.hashed (y.onResponse G.P v') ∧
      ∃ p r msg, Of s m p z.j z.W.toFixed ∧ G.Took s p r z.W msg ∧ Told p r z.o ∧ G.Shut p r y v'
  | _ => True

/-! ## Processes with no secret -/
def fillRun (x : Start) : Run E → Run E
  | .coinCommitted t z tid _ c => .coinCommitted t z tid (G.opC x) c
  | .opened t rid view μ y kept => .opened t rid view μ y fun a => (kept a).map fun k => G.kept x.party k.string rid t.signers a k.block
  | .told t rid view live => .told t rid view fun a => (live a).map fun k => (G.kept x.party k.1.string rid t.signers a k.1.block, k.2)
  | r => r
def fillBatch (j : Party) (rid : Digest) : Batch E → Batch E
  | .committed t kept => .committed t fun a => (kept a).map fun k => (G.kept j k.1.string rid t.signers a k.1.block, k.2)
  | .ready t view x kept => .ready t view x fun a => (kept a).map fun k => G.kept j k.string rid t.signers a k.block
  | .dropped => .dropped
/-- The state with its secrets. -/
def fill (q : Thin E) : State E :=
  ⟨G.sec q.start.party, fun r => G.fillRun q.start (q.state.run r), fun rid => (q.state.batch rid).map (G.fillBatch q.start.party rid)⟩
/-- The party of q is bound to B under the string of q. -/
def Bound (q : Thin E) (B : Fixed E) : Prop := B.t = q.start.task ∧ ∃ n, m.bound (q.start.party, B) = some (q.start.string, n)
/-- The process p is q with its secrets, and the memory holds what q has asked for. Each line stays true as the memory
and the lists grow. -/
structure Link (p : Process E) (q : Thin E) : Prop where
  (start : p.start = q.start) (state : p.state = G.fill q) (used : q.used = p.past.map (·.run))
  coin : ∀ r t z tid o c, q.state.run r = .coinCommitted t z tid o c → t = q.start.task ∧ z = q.start.string ∧ tid = G.P.tid t ∧
    ∃ no, m.slot q.start = some ⟨no, c⟩
  listed : ∀ r t z tid o L, q.state.run r = .coinOpened t z tid o L → t = q.start.task ∧ z = q.start.string ∧ tid = G.P.tid t ∧
    (m.kept (q.start, L)).isSome
  committed : ∀ rid t kept, q.state.batch rid = some (.committed t kept) → ∃ B ∈ q.batch, Bound m q B ∧ rid = B.rid G.P ∧ t = B.t ∧
    ∀ a, ∀ k ∈ kept a, t.Has a ∧ ∃ f ∈ m.fixed (q.start.party, B, a), k = (⟨q.start.string, f.1, 0, 0⟩, f.2.1)
  ready : ∀ rid t view x kept, q.state.batch rid = some (.ready t view x kept) → ∃ B ∈ q.batch, Bound m q B ∧ rid = B.rid G.P ∧ t = B.t ∧
    view = G.F.hash (.bodies rid x) ∧ .bodies rid x ∈ s.notes.hashed ∧ ∀ a, ∀ k ∈ kept a, ∃ f ∈ m.fixed (q.start.party, B, a),
      k = ⟨q.start.string, f.1, 0, 0⟩ ∧ On (· ∈ t.signers) (x a).2 ∧ (x a).2 q.start.party = some f.2.1
  opened : ∀ r t rid view μ x kept, q.state.run r = .opened t rid view μ x kept → ∃ w ∈ q.view r, ∃ msg, Bound m q w.1.toFixed ∧
    rid = w.1.rid G.P ∧ t = w.1.t ∧ view = w.1.view G.P ∧ μ = w.1.μ ∧ x = w.1.x ∧ G.Took s p r w.1 msg ∧
    (m.sent (q.start.party, w.1)).isSome ∧ ∀ a, ∀ k ∈ kept a, a ∈ w.1.I ∧ ∃ f ∈ m.fixed (q.start.party, w.1.toFixed, a),
      k = ⟨q.start.string, f.1, 0, 0⟩
  told : ∀ r t rid view live, q.state.run r = .told t rid view live → ∃ w ∈ q.view r, ∃ msg, Bound m q w.1.toFixed ∧
    rid = w.1.rid G.P ∧ t = w.1.t ∧ view = w.1.told G.P w.2 ∧ .openers (w.1.view G.P) w.2 ∈ s.notes.hashed ∧
    G.Took s p r w.1 msg ∧ Told p r w.2 ∧ ∀ a, ∀ k ∈ live a, ∃ y ∈ m.live ⟨q.start.party, w.1, w.2, a⟩,
      k = (⟨y.s, y.b, 0, 0⟩, y.pick) ∧ (m.told ⟨q.start.party, w.1, w.2, a⟩).isSome
  early : ∀ r, Early (q.state.run r) → r = 0 ∧ ∀ rid, q.state.batch rid = none
/-- The relation between the two sides. -/
structure Rel (l : List (Thin E)) : Prop where
  (sound : G.Sound s) (low : G.Low s m) (links : List.Forall₂ (G.Link s m) s.world.procs l)
end Scene

/-! ## The parts of the simulation -/
/-- A move keeps the left side sound, its processes and lists grow, and it cannot come back to life. -/
def Stays : Prop := ∀ (E : Evaluator) (G : Scene E) s x, G.Sound s → let s' := (G.left x s).2
  G.Sound s' ∧ Extends s.world s'.world ∧ s.notes.hashed ⊆ s'.notes.hashed ∧ s.notes.sealed ⊆ s'.notes.sealed ∧ s.msgs ⊆ s'.msgs ∧
    (G.Alive s' → G.Alive s)
/-- Within the budget, a list that all honest signers keep has a signer whose processes above the list have one order of
steps. -/
def OneOrder : Prop := ∀ (E : Evaluator) (G : Scene E) s t L, G.Sound s → G.Alive s → s.world.Joined G.C t L →
  ∃ g ∈ t.signers \ G.C, ∀ p ∈ s.world.procs, ∀ p' ∈ s.world.procs, ∀ z z', p.start = ⟨g, z, t⟩ → p'.start = ⟨g, z', t⟩ →
    L g = some (G.commit p.start) → L g = some (G.commit p'.start) → Orderly (p.past ++ p'.past)
/-- While the left side is alive, each request keeps the invariant, so it does not set the flag. -/
def Keeps : Prop := ∀ (E : Evaluator) (G : Scene E) s m x, G.Fits → G.Sound s → G.Alive s → G.Low s m → G.Pre s m x →
  G.Low s (G.ask x m).2
/-- The steps that which names give the same output on both sides, and the link holds again. s is the state of the left
side after the move, in which p' stands for p. -/
def Stepped (which : ∀ {E : Evaluator}, Run E → Input → Prop) : Prop := Keeps → ∀ (E : Evaluator) (G : Scene E) s m p q r x,
  let code := step p.state r x; let y := eval (G.code q.start.party) code; let p' := p.after r x y
  G.Fits → G.Sound s → G.Alive s → G.Low s m → G.Link s m p q → Takes q.used r x → p' ∈ s.world.procs →
  (∀ z ∈ Hop.asked (G.code q.start.party) code, let n := Notes.after ⟨[], [], []⟩ z (G.code q.start.party z)
    n.hashed ⊆ s.notes.hashed ∧ n.sealed ⊆ s.notes.sealed) → (∀ S rid I msg, x = .sign S rid I msg → msg ∈ s.msgs) →
  which (q.state.run r) x → let u := go G.below (thin G.P q r x) m
  u.1.1 = y.1 ∧ G.Low s u.2 ∧ Wide.Grows m u.2 ∧ G.Link s u.2 p' u.1.2
/-- The three steps of signing. -/
def Signing {E : Evaluator} : Run E → Input → Prop
  | .idle, .sign .. | .opened .., .openers _ | .told .., .values _ => True
  | _, _ => False
/-- The verdict on the left gives the verdict below. -/
def Ends : Prop := ∀ (E : Evaluator) (G : Scene E) s m l f, G.Fits → G.Shared → G.Rel s m l → G.leftEnd f s → G.rightEnd f m
end Graupel.Resets.Mirror
