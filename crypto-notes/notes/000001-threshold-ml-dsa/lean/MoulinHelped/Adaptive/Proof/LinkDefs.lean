import MoulinHelped.Adaptive.Proof.LinkOldWins
/-! # The relation between the game with a buffer and the simulator with notes, and the parts of its proof

The relation of LinkPlan (Well and Joined) holds between the two states after the commit point, for a list p of what each party of a session
holds on the simulator's side once it is released. The list q is what the first commits added there, and the notes give the rest. The
tables of the rounds of four, which the static simulator keeps in its state, lie in the notes too.

In a resharing the multiplier of the tag test and its mask are matched only when round 4 begins. Until then both sides are families. On
the game's side a member moves these two secrets by a value u. On the simulator's side a state differs from the game's by a value δ. -/
open Common Moulin.Proof.Box
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open MoulinHelped.Adaptive.Tags (Elt)
open scoped ENNReal
variable {G : Setup} {β : Type} (g : Oracles) (w : World G) (s : State G) (ds : List (Due G)) (p q : Passed' G) (γ : Gap G) (n : Notes G)
  (l : List KeyState)

/-- The state without the tables that the simulator keeps in its notes. -/
def strip (s : State G) : State G := { s with fast := { waits := s.fast.waits, marks := s.fast.marks } }
/-- The change of the points from the gap γ to the gap γ'. -/
def gain (γ γ' : Gap G) : Gap G := ⟨γ'.pts - γ.pts, 0, [], []⟩
/-- The outputs that a signing session reads in full. -/
def Read (x : Output) : Prop := (∃ τ, x = .nonce τ ∨ x = .cross τ ∨ x = .noise τ) ∨ x = .macKeys
/-- The two secrets agree at each place that a signing session reads before the response. -/
def Near (o o' : OutputShares) : Prop := (∀ x, Read x → o x = o' x) ∧ ∀ i < 2944, (o .key i).1 = (o' .key i).1
/-- The record y with the draws ω gives what a party gets at its release, and the simulator's secrets. -/
structure Recorded (C : Crowd G) (x x' γ : Party G → OutputShares) (y : Moved G) (ω : Coins G) : Prop where
  due : ∀ j ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt, (∀ b ∈ s.runs, b.party = j → b.own.1 ≠ C.no) → x j = x' j + y.added ω C.t j
  secret : C.t matches .batch .. → Near (y.secret + secretOf C.t.parties C.t.f γ) C.tot
/-- Each session that has passed has its record, and the notes hold the tables of the rounds of four. -/
structure Noted : Prop where
  rids : q.map (·.1) = w.committed.map (·.1)
  len : n.moved.length = w.committed.length
  recs : ∀ C ∈ w.crowds ds, ∃ y ∈ n.moved[C.no]?, ∃ ω ∈ n.coins[y.k]?, ∃ x ∈ p[C.no]?, ∃ x' ∈ q[C.no]?, Recorded s C x.2 x'.2 (γ C.no) y ω
  sided : Sided g s (w.crowds ds) γ l
  sent : ∀ d, n.sent d = (s.fast.pads.lookup d).getD 0
  sums : ∀ d, n.sums d = (γ.notes.lookup d).getD 0
  extra : n.extra = γ.extra
/-- The entry e waits in the game, and e' at the simulator. -/
def Waits (e e' : Entry G) : Prop := ∃ (no : ℕ) (j : Party G) (d : Transcript G) (D : Due G) (x x' : SessionId G × (Party G → OutputShares)),
  ds[no]? = some D ∧ w.committed[no]? = some x ∧ q[no]? = some x' ∧
  e = Entry.trim ⟨j, d, no, w.of no, D.told, D.raw j + x.2 j⟩ ∧ e' = Entry.trim ⟨j, d, no, w.of no, D.told, D.raw j + x'.2 j⟩ ∧
  d.task = D.base.afterCommit.task ∧ d.past.tail = D.base.afterCommit.past ∧ j ∈ (d.task.parties ∪ d.task.receivers) \ G.corrupt ∧ w.Entered D.base j
/-- A run without its points and messages. -/
def bare (a : OnlineRun G) : OnlineRun G := { a with own := (a.own.1, 0), log := a.log.map fun y => (y.1, {}) }
/-- What holds of a shadow in a batch. It has come to its transcript on tags of the honest parties, so an honest party could be there too. -/
structure Shade (C : Crowd G) (a : OnlineRun G) : Prop where
  seat : a.party ∈ C.t.parties ∩ G.corrupt ∧ C.Tries a.transcript
  wait : ∀ k ∈ a.wait, (∃ i, s.Reached C i a.transcript) ∧ ∃ f, (C.flow g a.party a.transcript).head g = .send f k ∧ a.log.head?.map (·.1) = some f
  kept : ∀ b, a.result = some (some b) → (∃ i, s.Reached C i a.transcript) ∧ C.at a.transcript = 2 ∧ a.wait = none ∧ ∃ S key K, C.t = .batch S key K ∧
    b.key = key ∧ b.A = (C.pool g key).A ∧ b.maskedKey = (C.pool g key).maskedKey ∧ ∀ τ, b.image τ = none ∨ b.image τ = (C.pool g key).image τ
/-- A shadow lies in a session that has passed. -/
def Ghost (cs : List (Crowd G)) (a : OnlineRun G) : Prop := ∃ C ∈ cs[a.own.1]?, C.Under a.transcript ∧ (C.t matches .batch .. → Shade g s C a)

/-- The buffers hold the same entries, each run comes from a released entry, and the shadows agree. -/
structure Buffered (h h' : Held G) : Prop where
  waits : List.Forall₂ (Waits w ds q) h.buf h'.buf
  used : h'.used = h.used
  apart : h.buf.Pairwise fun e e' => e.party = e'.party → e.runNo ≠ e'.runNo
  came : ∀ b ∈ h.s.runs, ∃ i ∈ h.used, ∃ e ∈ h.buf[i]?, e.party = b.party ∧ e.runNo = b.own.1
  ghosts : h'.ghosts.map bare = h.ghosts.map bare ∧ ∀ a ∈ h.ghosts, Ghost g h.s (w.crowds ds) a
  lost : h'.lost = false
/-- On the reply r, run number c, which is a, comes to round 4 of the tag test in the resharing C. -/
structure Fourth (c : ℕ) (r : Broadcast G) (o : Private G) (a : OnlineRun G) (C : Crowd G) : Prop where
  run : s.runs[c]? = some a ∧ (w.crowds ds)[a.own.1]? = some C
  take : a.take s.tags (fun _ => False) r o = some (.inr (C.flow g a.party (a.took r).transcript))
  reached : s.Reached C a.party (a.took r).transcript
  four : C.t matches .reshare .. ∧ C.at (a.took r).transcript = C.lag 4
/-- The move x begins round 4 of a tag test only in a resharing whose number lies in shut. -/
def Still (shut : ℕ → Prop) (x : OnlineMove G) : Prop := ∀ c r o a C, x = .next c r o → Fourth g w s ds c r o a C → shut C.no
/-- The same for a move of the game with a buffer. -/
def HeldStill (shut : ℕ → Prop) (x : OnlineMove G) : Prop := ∀ c r o, x = .next c r o → c % 4 = 0 → Still g w s ds shut (.next (c / 4) r o)
/-- The aims of the game at first commits. -/
abbrev heldAim : Aim G := Aim.unguarded fun w => w.idealOn Task.blurred
/-- The mean over what the game adds at a sound first commit. -/
def midMean (a : PrepRun G) (κ : PrepResult G) (F : (Party G → OutputShares) → ℝ≥0∞) : ℝ≥0∞ := avg (heldAim w a κ) fun aim =>
  avg (unif (Table G)) fun π => avg (each 1301 fun _ => gauss sW) fun u => F (w.added a κ aim π + Fast.First.midOwn a.transcript.task u)
/-- The mean over what the simulator adds, notes and calls there. -/
def freeMean (a : PrepRun G) (κ : PrepResult G) (F : (Party G → OutputShares) → Notes G → List KeyState → ℝ≥0∞) : ℝ≥0∞ :=
  avg (onBox G g (Sim.firstLate w a κ n) l) fun r => if a.transcript.task.receivers ≠ ∅ then
    avg (w.handed a κ) fun aim => avg (unif (Table G)) fun π => F (w.added a κ aim π) r.1.2 r.2 else F 0 r.1.2 r.2
/-- The tag key τ for key number of. -/
@[reducible] def Side.set (Ξ : Side) (of : ℕ) (τ : Elt) : Side := ⟨update Ξ.tk of τ, Ξ.pin⟩
section
variable [Side]
/-- The simulator's step y keeps up with the game's step x. -/
def Covers (x : PMF (β × State G)) (y : PMF (((β × State G) × Notes G) × List KeyState)) : Prop :=
  ∀ (F : β × State G → ℝ≥0∞) (F' : ((β × State G) × Notes G) × List KeyState → ℝ≥0∞), (∀ r s γ n l, (r, s) ∈ x.support → Joined g w s ds p γ l →
    Noted g w s ds p q γ n l → F (r, s) ≤ F' (((r, s.down γ l), n), l)) → avg x F ≤ avg y F'
/-- The same, where the simulator's state holds no tables. -/
def Lows (x : PMF (β × State G)) (y : PMF (((β × State G) × Notes G) × List KeyState)) : Prop :=
  ∀ (F : β × State G → ℝ≥0∞) (F' : ((β × State G) × Notes G) × List KeyState → ℝ≥0∞), (∀ r s γ n l, (r, s) ∈ x.support → Joined g w s ds p γ l →
    Noted g w s ds p q γ n l → F (r, s) ≤ F' (((r, strip (s.down γ l)), n), l)) → avg x F ≤ avg y F'
/-- A step of a shadow, x in the game and x' at the simulator. It draws nothing, and the runs after those of s are shadows. -/
def Shadowed (x : X (Response G × State G)) (x' : Sims G (Response G × State G)) : Prop := ∃ r r' γ' n' l' u u',
  fixed g x = PMF.pure r ∧ onBox G g (x' n) l = PMF.pure ((r', n'), l') ∧ r.2.runs = s.runs ++ u ∧ r'.2.runs = s.runs.map (·.less γ') ++ u' ∧
  u'.map bare = u.map bare ∧ (∀ a ∈ u, Ghost g s (w.crowds ds) a) ∧ (∀ m, boxKey l' m = boxKey l m) ∧ Joined g w s ds p γ' l' ∧ Noted g w s ds p q γ' n' l'
def Tied (h : Held G) (z : Held G × Notes G × List KeyState) : Prop := ∃ p γ, Well w g h.s ds ∧ Joined g w h.s ds p γ z.2.2 ∧
  Noted g w h.s ds p q γ z.2.1 z.2.2 ∧ z.1.s = strip (h.s.down γ z.2.2) ∧ Buffered g w ds q h z.1
/-- The step y on the simulator's side keeps up with the step x of the game. -/
def Carries {β : Type} (x : PMF (β × Held G)) (y : PMF (((β × Held G) × Notes G) × List KeyState)) : Prop :=
  ∀ (F : β × Held G → ℝ≥0∞) (F' : ((β × Held G) × Notes G) × List KeyState → ℝ≥0∞),
    (∀ r h h' n l, Tied g w ds q h (h', n, l) → F (r, h) ≤ F' (((r, h'), n), l)) → avg x F ≤ avg y F'
/-- The game adds v. The simulator adds x now, and what the record y with the draws ω gives at each release. -/
def Drawn (a : PrepRun G) (κ : PrepResult G) (l' : List KeyState) (v x : Party G → OutputShares) (y : Moved G) (ω : Coins G) : Prop :=
  let t := a.transcript.task.afterCommit; let v' := fun j => x j + y.added ω t j
  Drew g w s a κ l l' v v' ∧ (t matches .batch .. →
    (∀ x, Read x → y.secret x = secretOf t.parties t.f (fun j => (w.due a κ s).raw j + v' j) x) ∧ y.secret .key = 0)
end

/-! ## The parts for one pair of states -/
/-- The hook before a step of party j at d, where the honest party i could be. Its move changes the gap from γ to γ'. -/
def Aheads : Prop := ∀ [Side] (G : Setup) g (w : World G) s ds p q γ n l C i j d (a : OnlineRun G) f k, G.Ok → Well w g s ds → Joined g w s ds p γ l →
  Noted g w s ds p q γ n l → (w.crowds ds)[C.no]? = some C → s.Reached C i d → (C.flow g j d).head g = .send f k → a.transcript = d → a.own.1 = C.no →
  ∃ γ' n' l', (∀ s₁ : State G, onBox G g (Sim.ahead a f.step s₁ n) l = PMF.pure (({ s₁ with runs := s₁.runs.map (·.less (gain γ γ')) }, n'), l')) ∧
    ((∀ m, boxKey l' m = boxKey l m) ∧ γ'.extra = γ.extra ∧ γ'.notes = γ.notes) ∧ Joined g w s ds p γ' l' ∧ Noted g w s ds p q γ' n' l' ∧
    ((4 ≤ C.at d → ∃ b ∈ s.runs, b.party = i ∧ b.own.1 = C.no ∧ ∃ r, d = ⟨b.transcript.task, r :: b.transcript.past⟩) → Taken g C l' d)
/-- A move at the runs of honest parties that sends no message of a round of four. -/
def Answers : Prop := ∀ [Side] (G : Setup) g (w : World G) s ds p q γ n l x, G.Ok → Well w g s ds → Joined g w s ds p γ l → Noted g w s ds p q γ n l →
  ¬ Brief' x → Still g w s ds (Side.pin · = none) x →
  Covers g w ds p q (fixed g (State.answer (plainHooks midWide State.ideal) x s)) (onBox G g (State.answer Sim.freeHooks x (s.down γ l) n) l)
/-- A move in a session of four rounds. -/
def Shorts : Prop := ∀ [Side] (G : Setup) g (w : World G) s ds p q γ n l x, G.Ok → Well w g s ds → Joined g w s ds p γ l → Noted g w s ds p q γ n l →
  Brief' x → Lows g w ds p q (fixed g (State.answer (plainHooks midWide State.ideal) x s)) (onBox G g (State.answer Sim.freeHooks x (strip (s.down γ l)) n) l)
/-- The other moves of the simulator do not read the tables in its state. -/
def Strips : Prop := ∀ (G : Setup) g (s : State G) n l,
  (∀ x, ¬ Brief' x → onBox G g (State.answer Sim.freeHooks x (strip s) n) l =
    (onBox G g (State.answer Sim.freeHooks x s n) l).map fun r => (((r.1.1.1, strip r.1.1.2), r.1.2), r.2)) ∧
  ∀ e, onBox G g (State.enter Sim.freeHooks e (strip s) n) l =
    (onBox G g (State.enter Sim.freeHooks e s n) l).map fun r => (((r.1.1.1, strip r.1.1.2), r.1.2), r.2)
/-- The release of an entry. -/
def Releases : Prop := ∀ [Side] (G : Setup) g (w : World G) s ds p q γ n l e e' r, G.Ok → Well w g s ds → Joined g w s ds p γ l → Noted g w s ds p q γ n l →
  Waits w ds q e e' → (∀ b ∈ s.runs, b.party = e.party → b.own.1 ≠ e.runNo) →
  Covers g w ds p q (fixed g (State.enter (plainHooks midWide State.ideal) (e.rehead r) s))
    (onBox G g ((Sim.addLate (e'.rehead r) >>= fun e₁ => State.enter Sim.freeHooks e₁ (s.down γ l)) n) l)
/-- The game's state stays well at a release, and tags stay. -/
def Stays : Prop := ∀ (G : Setup) g (w : World G) s ds, G.Ok → Well w g s ds →
  (∀ x, ∀ y ∈ (fixed g (State.answer (plainHooks midWide State.ideal) x s)).support, s.tags ⊆ y.2.tags) ∧
  ∀ q e e' r, Waits w ds q e e' → (∀ b ∈ s.runs, b.party = e.party → b.own.1 ≠ e.runNo) →
    ∀ y ∈ (fixed g (State.enter (plainHooks midWide State.ideal) (e.rehead r) s)).support, Well w g y.2 ds ∧ s.tags ⊆ y.2.tags ∧
      ∀ b ∈ y.2.runs, (∃ a ∈ s.runs, a.party = b.party ∧ a.own.1 = b.own.1) ∨ b.party = e.party ∧ b.own.1 = e.runNo
/-- The three moves of shadows. -/
def Shadows : Prop := ∀ [Side] (G : Setup) g (w : World G) s ds p q γ n l, G.Ok → Well w g s ds → Joined g w s ds p γ l → Noted g w s ds p q γ n l →
  (∀ e e' r j, Waits w ds q e e' → j ∈ (e.transcript.task.parties ∪ e.transcript.task.receivers) ∩ G.corrupt → Shadowed g w s ds p q n l
    (State.enter { (plainHooks midWide State.ideal) with wideMask := fun _ => pure 0 } { e.rehead r with party := j, out := 0 } s)
    (State.enter { Sim.freeHooks with wideMask := fun _ => pure 0 } { e'.rehead r with party := j, out := 0 } (strip (s.down γ l)))) ∧
  ∀ a a', bare a' = bare a → Ghost g s (w.crowds ds) a →
    (∀ r o, Shadowed g w s ds p q n l
      (State.answer (plainHooks midWide State.ideal) (.next s.runs.length r o) { s with runs := s.runs ++ [Held.fitted a r o] })
      (State.answer Sim.freeHooks (.next (s.down γ l).runs.length r o) { strip (s.down γ l) with runs := (s.down γ l).runs ++ [Held.fitted a' r o] })) ∧
    ∀ ts msg, Shadowed g w s ds p q n l
      (State.answer (plainHooks midWide State.ideal) (.sign s.runs.length ts msg) { s with runs := s.runs ++ [a] })
      (State.answer Sim.freeHooks (.sign (s.down γ l).runs.length ts msg) { strip (s.down γ l) with runs := (s.down γ l).runs ++ [a'] })
/-- Each move after the commit point. -/
def Afters : Prop := ∀ [Side] (G : Setup) g (w : World G) ds q h h' n l x, G.Ok → Tied g w ds q h (h', n, l) → HeldStill g w h.s ds (Side.pin · = none) x →
  Carries g w ds q (fixed g (Held.answer (plainHooks midWide State.ideal) pure x h)) (onBox G g (Held.answer Sim.freeHooks Sim.addLate x h' n) l)
/-- A sound first commit. A key generation names the tag key of the new key. -/
def FirstOn (kind : Task G → Prop) : Prop := ∀ [Ξ : Side] (w₀ w : World G) s ds p (q : Passed' G) γ (n : Notes G) l a κ I, Well w₀ g s ds → Joined g w₀ s ds p γ l →
  ¬ s.Torn → w₀.Passing s.takes w a κ I → w₀.committed.lookup I = none → w.Sound Task.plan a.transcript → kind a.transcript.task →
  q.length = w.committed.length → Side.pin w.committed.length ≠ none →
  (∀ aim π (u : Party G → Vals), Ready (w.with I (w.added a κ aim π + fun j => Pi.single .wideMask (u j))) g s (ds ++ [w.due a κ s]) a κ I) →
  ∀ (F : (Party G → OutputShares) → ℝ≥0∞) (F' : (Party G → OutputShares) → Notes G → List KeyState → ℝ≥0∞),
    (∀ v x y ω l' τ, y.k = n.coins.length → (letI := Ξ.set l.length τ; Drawn g w s l a κ l' v x y ω) →
      F v ≤ F' x { n with coins := n.coins ++ [ω], moved := n.moved ++ [y] } l') →
    midMean w a κ F ≤ freeMean g { w with committed := q } n l a κ F'
def FirstMake : Prop := ∀ (G : Setup) g, G.Ok → FirstOn (G := G) g (· matches .keygen _)
def FirstBatch : Prop := ∀ (G : Setup) g, G.Ok → FirstOn (G := G) g (· matches .batch ..)
def FirstHand : Prop := ∀ (G : Setup) g, G.Ok → FirstOn (G := G) g (· matches .reshare ..)

/-! ## The family on the game's side -/
abbrev Noise (G : Setup) := Fin G.maxRuns → Elt × Elt
/-- The sessions in which round 4 has begun, and for each other session the change at its first commit that moves the multiplier and its mask by a given pair. -/
structure Fam (G : Setup) where (shut : Finset ℕ) (Γ : ℕ → Elt × Elt → Party G → OutputShares)
namespace Fam
variable (Φ : Fam G) (u : Noise G)
@[reducible] def side (tk : ℕ → Elt) : Side := ⟨tk, fun no => if no ∈ Φ.shut then none else some (nth u no)⟩
def pre (no : ℕ) : Party G → OutputShares := if no ∈ Φ.shut then 0 else Φ.Γ no (nth u no)
def gap : Tags.Gap G := ⟨Φ.pre u, fun no j => let t := Tags.taskAt w no; if j ∈ t.receivers \ G.corrupt then fill t j 0 (Φ.pre u no j) else 0, 0⟩
def entry (e : Entry G) : Entry G := { e with out := e.out + (Entry.trim { e with out := Φ.pre u e.runNo e.party }).out }
def world : World G := (gap w Φ u).world w
def held (h : Held G) : Held G := { h with s := (gap w Φ u).state h.s, buf := h.buf.map (Φ.entry u) }
def member (z : World G × Held G) : World G × Held G := (world z.1 Φ u, held z.1 Φ u z.2)
end Fam
/-- The change ε v moves the multiplier and its mask by v, and keeps all messages before round 4. -/
structure Bumps (C : Crowd G) (ε : Elt × Elt → Party G → OutputShares) : Prop where
  old : ∀ v, ∀ j ∈ C.t.parties \ G.corrupt, fill C.t j 0 (ε v j) = 0
  first : ∀ v, ∀ j ∈ C.t.receivers \ G.corrupt, handSum C.t j (Tags.land C.t) (C.E j + fill C.t j 0 (ε v j)) = handSum C.t j (Tags.land C.t) (C.E j)
  test : ∀ v, ∃ τ, (∀ j ∈ C.t.receivers \ G.corrupt, fill C.t j 0 (ε v j) .tagTest = vanishing (Tags.land C.t) j • τ ∧ fill C.t j 0 (ε v j) .keyMask = 0) ∧
    (∀ e ∈ [0, 1, 2, 7], element τ e = 0) ∧ fitSum (5960, 2704) C.r (cat (5912, 2608) 0 τ) = 0 ∧ (Stuck w C ∨ element τ 3 = v.1 ∧ element τ 4 = v.2 ∧
      (Fit C → element τ 5 = (Crowd.test C 3 + v.1) * (Crowd.test C 4 + v.2) - Crowd.test C 3 * Crowd.test C 4))
structure Members (Φ : Fam G) (h : Held G) : Prop where
  well : ∀ u, Well (Fam.world w Φ u) g (Fam.held w Φ u h).s ds
  base : ∀ no, Φ.Γ no 0 = 0
  zero : ∀ no, (∀ C ∈ (w.crowds ds)[no]?, ¬ C.t matches .reshare ..) → Φ.Γ no = 0
  shut : (∀ no ∈ Φ.shut, no < ds.length) ∧ ds.length ≤ G.maxRuns
  bumps : ∀ C ∈ w.crowds ds, C.t matches .reshare .. → C.no ∉ Φ.shut → Bumps w C (Φ.Γ C.no) ∧
    (Stuck w C ∨ ∀ j d, h.s.Tagged j d → C.Under d → C.at d < C.lag 4)
  ghosts : ∀ a ∈ h.ghosts, a.party ∈ G.corrupt
/-- A move after the commit point acts on each member as on the state itself. -/
def Lifts : Prop := ∀ (G : Setup) g (w : World G) ds q h h' Φ x, G.Ok → Well w g h.s ds → Buffered g w ds q h h' → Members g w ds Φ h →
  HeldStill g w h.s ds (· ∈ Φ.shut) x → let y := fixed g (Held.answer (plainHooks midWide State.ideal) pure x h)
  (∀ u, fixed g (Held.answer (plainHooks midWide State.ideal) pure x (Fam.held w Φ u h)) = y.map fun r => (r.1, Fam.held w Φ u r.2)) ∧
    ∀ r ∈ y.support, Members g w ds Φ r.2
/-- The moves before the commit point. -/
def Fronts : Prop := ∀ (G : Setup) g (w w' : World G) ds h Φ, G.Ok → Well w g h.s ds → Members g w ds Φ h → w.Goes h.s.takes w' →
  w'.Sane Task.plan → Members g w' ds Φ h
/-- An entry into the buffer. -/
def Queues : Prop := ∀ (G : Setup) g (w : World G) ds h Φ a κ I, G.Ok → Well w g h.s ds → Members g w ds Φ h →
  a ∈ w.runs ∧ a.result = some κ ∧ a.transcript.sid = some I → ∀ u, ((Fam.world w Φ u).entryAt I a κ).trim = Φ.entry u (w.entryAt I a κ).trim
/-- What a start and the last step read is the same in all members. -/
def Sees : Prop := ∀ (G : Setup) g (w : World G) ds h Φ u, G.Ok → Well w g h.s ds → Members g w ds Φ h → let s := (Fam.held w Φ u h).s
  s.takes = h.s.takes ∧ (h.s.Torn → s.Torn) ∧ ∀ o, adversaryWins true o s = adversaryWins true o h.s
/-- A sound first commit extends the family. -/
def Grows : Prop := ∀ (G : Setup) g (w₀ w : World G) ds h Φ a κ I, G.Ok → Well w₀ g h.s ds → Members g w₀ ds Φ h → (∀ e ∈ h.buf, e.runNo < ds.length) →
  w₀.Passing h.s.takes w a κ I →
  w₀.committed.lookup I = none → w.Sound Task.plan a.transcript → let no := w.committed.length
  ∀ (F : Noise G → (Party G → OutputShares) → ℝ≥0∞) (H : (Party G → OutputShares) → ℝ≥0∞),
    (∀ v ε, let Φ' : Fam G := ⟨Φ.shut, update Φ.Γ no ε⟩; Members g (w.with I v) (ds ++ [w.due a κ h.s]) Φ' h →
      (∀ u, Φ'.member u (w.with I v, h) = ((Fam.world w Φ u).with I (v + ε (nth u no)), Fam.held w Φ u h)) →
      avg (unif (Noise G)) (fun u => F u (v + ε (nth u no))) ≤ H v) →
    avg (unif (Noise G)) (fun u => midMean w a κ (F u)) ≤ midMean w a κ H
/-- At the begin of round 4 in the resharing C, either each member meets the event that pays nothing, or the members and the simulator's states are
matched by a bijection φ. -/
def Matches : Prop := ∀ (G : Setup) g (w : World G) ds h Φ c r o a C (t : Noise G → Passed' G × (ℕ → Elt) × Held G × Notes G × List KeyState), G.Ok →
  Members g w ds Φ h → (∀ δ, letI := Φ.side δ (t δ).2.1; Tied g w ds (t δ).1 h (t δ).2.2) → Fourth g w h.s ds c r o a C → C.no ∉ Φ.shut →
  (∀ u, ∀ y ∈ (fixed g (State.answer (plainHooks midWide State.ideal) (.next c r o) (Fam.held w Φ u h).s)).support, y.2.Guessed) ∨
  ∃ (no : Fin G.maxRuns) (φ : Elt × Elt ≃ Elt × Elt), C.no = no ∧ ∀ d, let Φ' : Fam G := ⟨insert C.no Φ.shut, Φ.Γ⟩
    let z := Φ.member (Pi.single no (φ d)) (w, h)
    Members g z.1 ds Φ' z.2 ∧ (∀ u, Φ'.member u z = Φ.member (update u no (φ d)) (w, h)) ∧
      ∀ δ, letI := Φ'.side δ (t (update δ no d)).2.1; Tied g z.1 ds (t (update δ no d)).1 z.2 (t (update δ no d)).2.2
/-- The states that pay nothing. -/
def Void (z : World G × Held G) : Prop := z.2.lost = true ∨ z.2.s.Torn ∨ z.2.s.Guessed
abbrev leftMode (g : Oracles) : Mode G (Laws (heldOn G g midWide State.ideal)) := heldMid g heldAim
def Voids : Prop := ∀ (G : Setup) g (x : Move G) z, Void z → ∀ r ∈ (step Task.plan (leftMode g) x z).support, Void r.2
end MoulinHelped.Adaptive.Link
