import MoulinMajority.Adaptive.Proof.Plan
import MoulinMajority.Adaptive.Static.Proof.Simulation.All
/-! # The relation between the game with a buffer and the simulator with notes, and the parts of its proof

The static relation (Well and Joined) holds between the two states after the commit point, for a list p of what each party of a session
holds on the simulator's side once it is released. The list q is what the first commits added there, and the notes give the rest. -/
open Common Moulin.Proof.Box
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Link
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {β : Type} (g : Oracles) (w : World G) (s : State G) (ds : List (Due G)) (p q : Passed' G) (γ : Gap G) (n : Notes G)
  (l : List KeyState)

/-- The record y with the draws ω gives what a party gets at its release, and the simulator's secrets of the nonces. -/
structure Recorded (C : Crowd G) (x x' γ : Party G → OutputShares) (y : Moved G) (ω : Coins G) : Prop where
  due : ∀ j ∈ (C.t.parties ∪ C.t.receivers) \ G.corrupt, (∀ b ∈ s.runs, b.party = j → b.own.1 ≠ C.no) → x j = x' j + y.added ω C.t j
  secret : C.t matches .batch .. → ∀ τ, y.secret (.nonce τ) + secretOf C.t.parties C.t.f γ (.nonce τ) = C.tot (.nonce τ)
/-- Each session that has passed has its record. -/
structure Noted : Prop where
  rids : q.map (·.1) = w.committed.map (·.1)
  len : n.moved.length = w.committed.length
  recs : ∀ C ∈ w.crowds ds, ∃ y ∈ n.moved[C.no]?, ∃ ω ∈ n.coins[y.k]?, ∃ x ∈ p[C.no]?, ∃ x' ∈ q[C.no]?, Recorded s C x.2 x'.2 (γ C.no) y ω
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

/-! ## The parts -/
/-- The hook before a step of party j at d, where the honest party i could be. Its move changes the gap from γ to γ'. -/
def Aheads : Prop := ∀ (G : Setup) g (w : World G) s ds p q γ n l C i j d (a : OnlineRun G) f k, G.Ok → Well w g s ds → Joined g w s ds p γ l →
  Noted w s ds p q γ n → (w.crowds ds)[C.no]? = some C → s.Reached C i d → (C.flow g j d).head g = .send f k → a.transcript = d → a.own.1 = C.no →
  ∃ γ' n' l', (∀ s₁ : State G, onBox G g (Sim.ahead a f.step s₁ n) l = PMF.pure (({ s₁ with runs := s₁.runs.map (·.less (γ' - γ)) }, n'), l')) ∧
    (∀ m, boxKey l' m = boxKey l m) ∧ Joined g w s ds p γ' l' ∧ Noted w s ds p q γ' n' ∧
    ((4 ≤ C.at d → ∃ b ∈ s.runs, b.party = i ∧ b.own.1 = C.no ∧ ∃ r, d = ⟨b.transcript.task, r :: b.transcript.past⟩) → Taken g C l' d)
/-- The simulator's step y keeps up with the game's step x. -/
def Covers (x : PMF (β × State G)) (y : PMF (((β × State G) × Notes G) × List KeyState)) : Prop :=
  ∀ (F : β × State G → ℝ≥0∞) (F' : ((β × State G) × Notes G) × List KeyState → ℝ≥0∞), (∀ r s γ n l, (r, s) ∈ x.support → Joined g w s ds p γ l →
    Noted w s ds p q γ n → F (r, s) ≤ F' (((r, s.less γ l), n), l)) → avg x F ≤ avg y F'
/-- A move at the runs of honest parties. -/
def Answers : Prop := ∀ (G : Setup) g (w : World G) s ds p q γ n l x, G.Ok → Well w g s ds → Joined g w s ds p γ l → Noted w s ds p q γ n →
  Covers g w ds p q (fixed g (State.answer (plainHooks midWide) x s)) (onBox G g (State.answer Sim.freeHooks x (s.less γ l) n) l)
/-- The release of an entry. -/
def Releases : Prop := ∀ (G : Setup) g (w : World G) s ds p q γ n l e e' r, G.Ok → Well w g s ds → Joined g w s ds p γ l → Noted w s ds p q γ n →
  Waits w ds q e e' → (∀ b ∈ s.runs, b.party = e.party → b.own.1 ≠ e.runNo) →
  Covers g w ds p q (fixed g (State.enter (plainHooks midWide) (e.rehead r) s))
    (onBox G g ((Sim.addLate (e'.rehead r) >>= fun e₁ => State.enter Sim.freeHooks e₁ (s.less γ l)) n) l)
/-- The game's state stays well at a release, and tags stay. -/
def Stays : Prop := ∀ (G : Setup) g (w : World G) s ds wide, G.Ok → Well w g s ds →
  (∀ x, ∀ y ∈ (fixed g (State.answer (plainHooks wide) x s)).support, s.tags ⊆ y.2.tags) ∧
  ∀ q e e' r, Waits w ds q e e' → (∀ b ∈ s.runs, b.party = e.party → b.own.1 ≠ e.runNo) →
    ∀ y ∈ (fixed g (State.enter (plainHooks wide) (e.rehead r) s)).support, Well w g y.2 ds ∧ s.tags ⊆ y.2.tags ∧
      ∀ b ∈ y.2.runs, (∃ a ∈ s.runs, a.party = b.party ∧ a.own.1 = b.own.1) ∨ b.party = e.party ∧ b.own.1 = e.runNo
/-- A step of a shadow, x in the game and x' at the simulator. It draws nothing, and the runs after those of s are shadows. -/
def Shadowed (x : X (Response G × State G)) (x' : Sims G (Response G × State G)) : Prop := ∃ r r' γ' n' l' u u',
  fixed g x = PMF.pure r ∧ onBox G g (x' n) l = PMF.pure ((r', n'), l') ∧ r.2.runs = s.runs ++ u ∧ r'.2.runs = s.runs.map (·.less γ') ++ u' ∧
  u'.map bare = u.map bare ∧ (∀ a ∈ u, Ghost g s (w.crowds ds) a) ∧ (∀ m, boxKey l' m = boxKey l m) ∧ Joined g w s ds p γ' l' ∧ Noted w s ds p q γ' n'
/-- The three moves of shadows. -/
def Shadows : Prop := ∀ (G : Setup) g (w : World G) s ds p q γ n l, G.Ok → Well w g s ds → Joined g w s ds p γ l → Noted w s ds p q γ n →
  (∀ e e' r j, Waits w ds q e e' → j ∈ (e.transcript.task.parties ∪ e.transcript.task.receivers) ∩ G.corrupt → Shadowed g w s ds p q n l
    (State.enter { plainHooks midWide with wideMask := fun _ => pure 0 } { e.rehead r with party := j, out := 0 } s)
    (State.enter { Sim.freeHooks with wideMask := fun _ => pure 0 } { e'.rehead r with party := j, out := 0 } (s.less γ l))) ∧
  ∀ a a', bare a' = bare a → Ghost g s (w.crowds ds) a →
    (∀ r o, Shadowed g w s ds p q n l
      (State.answer (plainHooks midWide) (.next s.runs.length r o) { s with runs := s.runs ++ [Held.fitted a r o] })
      (State.answer Sim.freeHooks (.next (s.less γ l).runs.length r o) { s.less γ l with runs := (s.less γ l).runs ++ [Held.fitted a' r o] })) ∧
    ∀ ts msg, Shadowed g w s ds p q n l
      (State.answer (plainHooks midWide) (.sign s.runs.length ts msg) { s with runs := s.runs ++ [a] })
      (State.answer Sim.freeHooks (.sign (s.less γ l).runs.length ts msg) { s.less γ l with runs := (s.less γ l).runs ++ [a'] })

/-- The mean over what the game adds at a sound first commit. -/
def midMean (a : PrepRun G) (κ : PrepResult G) (F : (Party G → OutputShares) → ℝ≥0∞) : ℝ≥0∞ := avg (w.idealOn Task.blurred a κ) fun aim =>
  avg (unif (Table G)) fun π => avg (each 1301 fun _ => gauss sW) fun u => F (w.added a κ aim π + midOwn a.transcript.task u)
/-- The mean over what the simulator adds, notes and calls there. -/
def freeMean (a : PrepRun G) (κ : PrepResult G) (F : (Party G → OutputShares) → Notes G → List KeyState → ℝ≥0∞) : ℝ≥0∞ :=
  avg (onBox G g (Sim.firstLate w a κ n) l) fun r => if a.transcript.task.receivers ≠ ∅ then
    avg (w.handed a κ) fun aim => avg (unif (Table G)) fun π => F (w.added a κ aim π) r.1.2 r.2 else F 0 r.1.2 r.2
/-- The game adds v. The simulator adds x now, and what the record y with the draws ω gives at each release. -/
def Drawn (a : PrepRun G) (κ : PrepResult G) (l' : List KeyState) (v x : Party G → OutputShares) (y : Moved G) (ω : Coins G) : Prop :=
  let t := a.transcript.task.afterCommit; let v' := fun j => x j + y.added ω t j
  Drew g w s a κ l l' v v' ∧ (t matches .batch .. → ∀ τ, y.secret (.nonce τ) = secretOf t.parties t.f (fun j => (w.due a κ s).raw j + v' j) (.nonce τ))
def FirstOn (kind : Task G → Prop) : Prop := ∀ (w₀ w : World G) s ds p (q : Passed' G) γ (n : Notes G) l a κ I, Well w₀ g s ds → Joined g w₀ s ds p γ l →
  ¬ s.Split → w₀.Passing s.takes w a κ I → w₀.committed.lookup I = none → w.Sound Task.plan a.transcript → kind a.transcript.task →
  q.length = w.committed.length →
  (∀ aim π (u : Party G → Vals), Ready (w.with I (w.added a κ aim π + fun j => Pi.single .wideMask (u j))) g s (ds ++ [w.due a κ s]) a κ I) →
  ∀ (F : (Party G → OutputShares) → ℝ≥0∞) (F' : (Party G → OutputShares) → Notes G → List KeyState → ℝ≥0∞),
    (∀ v x y ω l', y.k = n.coins.length → Drawn g w s l a κ l' v x y ω → F v ≤ F' x ⟨n.coins ++ [ω], n.moved ++ [y]⟩ l') →
    midMean w a κ F ≤ freeMean g { w with committed := q } n l a κ F'
def FirstMake : Prop := ∀ (G : Setup) g, G.Ok → FirstOn (G := G) g (· matches .keygen _)
def FirstBatch : Prop := ∀ (G : Setup) g, G.Ok → FirstOn (G := G) g (· matches .batch ..)
def FirstHand : Prop := ∀ (G : Setup) g, G.Ok → FirstOn (G := G) g (· matches .reshare ..)
end MoulinMajority.Adaptive.Link
