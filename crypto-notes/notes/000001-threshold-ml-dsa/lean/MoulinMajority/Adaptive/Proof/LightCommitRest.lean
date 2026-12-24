import MoulinMajority.Adaptive.Proof.LightCommit
import MoulinMajority.Adaptive.Static.Proof.TopCallsAnswer
/-! # The light simulator: a run goes on after a reply -/
noncomputable section
namespace MoulinMajority.Adaptive.Light
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinMajority.LightSimulator (leaves_then leaves_any leaves_mono)
open Moulin.Engine (nth)
variable {G : Setup} {α β : Type} {w : World G} {n : Notes G} {owed : Owed G} {a b : PrepRun G} {κ : PrepResult G} {I : SessionId G} {c : ℕ}

/-- Run b is a later state of run a. -/
def Later (a b : PrepRun G) : Prop := ∀ I, a.transcript.sid = some I →
  b.party = a.party ∧ b.transcript.sid = some I ∧ ∀ i, a.own.1.named i ≠ none → b.own.1.named i ≠ none
theorem Sane.set (i : Sane w n owed) (g : Good (keys w) c b) (l : ∀ a, w.runs[c]? = some a → Later a b) (tags) :
    Sane { w with runs := w.runs.set c b, tags := tags } n owed := by
  refine ⟨fun k x u => ?_, i.count, i.passed, i.moved, fun y m => ?_⟩
  · rw [List.getElem?_set] at u
    split_ifs at u with p q
    · cases u; exact p ▸ g
    · exact i.runs k x u
  · obtain ⟨a, ha, p, q, r⟩ := i.noted y m
    obtain ⟨k, e⟩ := List.mem_iff_getElem?.1 ha
    by_cases x : c = k
    · subst x
      obtain ⟨u₁, u₂, u₃⟩ := l a e _ q
      exact ⟨b, List.mem_of_getElem? (List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1), u₁.trans p, u₂, u₃ _ r⟩
    · exact ⟨a, List.mem_of_getElem? ((List.getElem?_set_ne x).trans e), p, q, r⟩
theorem fill_set (V) (tags) : fill owed V { w with runs := w.runs.set c b, tags := tags } =
    { fill owed V w with runs := (fill owed V w).runs.set c (fillRun owed V b), tags := tags } := by
  simp only [fill, List.map_set]
variable [Bad] {F : Finset (Party G)}
theorem settle_tracks (hG : G.Fit) (i : Sane w n owed) (g : Good (keys w) c a) (l : ∀ x, w.runs[c]? = some x → Later x a)
    {p : PreCommit G (PrepResult G)} (o : Local a.transcript.task p) (s : State G) :
    Tracks owed (keys w) (fun U => World.settle (fill owed U.tables w) (Sim.modeAt F F) c (fillRun owed U.tables a) p s (fillNotes w U n))
      (World.settle w (Sim.modeAt F F) c a p s n) := by
  cases p with
  | send x k =>
    let B := x.body ({ w with runs := w.runs.set c a }.own a); let y := a.send x B k w.tags
    have gy : Good (keys w) c y.1 := ⟨g.ok, g.seat, fun _ u => Option.some.inj u ▸ o.2, g.named⟩
    refine (Tracks.pure (i.set gy l y.2) (Response.sent B) s).of_eq (fun U => ?_) rfl
    have e := o.1 _ _ (own_near owed U.tables { w with runs := w.runs.set c a } g.seat)
    rw [fill_set]
    unfold World.settle
    dsimp only
    rw [show x.body (World.own { fill owed U.tables w with runs := (fill owed U.tables w).runs.set c (fillRun owed U.tables a) }
      (fillRun owed U.tables a)) = B from e]
    rfl
  | done κ =>
    have gy : Good (keys w) c { a with result := κ } := ⟨g.ok, g.seat, g.flow, g.named⟩
    refine (commit_tracks (F := F) hG (i.set gy l w.tags) gy o s).of_eq (fun U => ?_) rfl
    rw [fill_set]; rfl
  | fail =>
    refine (Tracks.pure (i.set g l w.tags) Response.quiet s).of_eq (fun U => ?_) rfl
    rw [fill_set]; rfl
  | ask x k => exact x.elim

/-- The run after the reply r with the private part p, where v are its dithers. -/
def taken (r : Broadcast G) (p : Private G) (a : PrepRun G) (v : ℕ → Pair) : PrepRun G :=
  let n := a.transcript.past.length; let d : Transcript G := ⟨a.transcript.task, r :: a.transcript.past⟩
  let named (j : Party G) := if j ∈ G.corrupt ∨ d.task matches .keygen _ ∨ j ∈ d.task.receivers ∨ a.party ∈ d.task.receivers then p.named j else none
  { a with transcript := d, wait := none, own := (⟨if n = 0 then named else a.own.1.named, d.task.receives n a.own.1.received p.received, ∅⟩, v) }
def rest (μ : Mode G (M G)) (c : ℕ) (r : Broadcast G) (p : Private G) (a : PrepRun G) (k : PreCommit G (PrepResult G)) (w : World G) :
    M G (Response G × World G) := do
  let v ← if a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0 then
    μ.dither w { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, wait := none } else pure a.own.2
  w.settle μ c (taken r p a v) k
omit [Bad] in
theorem sid_cons {r : Broadcast G} (h : a.transcript.past ≠ []) : Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩ = a.transcript.sid := by
  simp only [Transcript.sid, List.getLast?_cons_of_ne_nil h]
omit [Bad] in
theorem begun (e : a.transcript.sid = some I) : a.transcript.past ≠ [] := fun h => by simp [Transcript.sid, h] at e
theorem rest_tracks (hG : G.Fit) (i : Sane w n owed) (ha : w.runs[c]? = some a) {r p} {k : PreCommit G (PrepResult G)} (o : Local a.transcript.task k)
    (first : a.transcript.past.length = 0 → r.nonces a.party = .inl c) (e : Transcript.sid ⟨a.transcript.task, r :: a.transcript.past⟩ = some I)
    (m : I ∈ keys w) (s : State G) :
    Tracks owed (keys w) (fun U => rest (Sim.modeAt F F) c r p (fillRun owed U.tables a) k (fill owed U.tables w) s (fillNotes w U n))
      (rest (Sim.modeAt F F) c r p a k w s n) := by
  have g := i.runs c a ha
  have nonce : I.2.1 a.party = some (.inl c) := by
    by_cases u : a.transcript.past = []
    · rw [u] at e first
      cases e
      exact (if_pos g.seat).trans (congrArg some (first rfl))
    · exact (g.named I ((sid_cons u).symm.trans e)).1
  have gt (v) : Good (keys w) c (taken r p a v) :=
    ⟨g.ok, g.seat, nofun, fun J u => by obtain rfl : I = J := Option.some.inj (e.symm.trans u); exact ⟨nonce, m⟩⟩
  have lt (v) (x) (u : w.runs[c]? = some x) : Later x (taken r p a v) := by
    obtain rfl : a = x := Option.some.inj (ha.symm.trans u)
    intro J q
    refine ⟨rfl, (sid_cons (begun q)).trans q, fun j h => ?_⟩
    rwa [show (taken r p a v).own.1.named = a.own.1.named from if_neg fun z => begun q (List.length_eq_zero_iff.1 z)]
  have ft (V v) : taken r p (fillRun owed V a) v = fillRun owed V (taken r p a v) := by
    have : (taken r p (fillRun owed V a) v).own.1.named = (fillRun owed V (taken r p a v)).own.1.named := by
      funext j
      show (ite _ _ _ : Party G → _) j = Option.map _ ((ite _ _ _ : Party G → _) j)
      by_cases z : a.transcript.past.length = 0
      · rw [if_pos z, if_pos (by exact z), show (taken r p a v).transcript.sid = some I from e]
        refine (Option.map_id' ..).symm.trans (congrArg (Option.map · _) (funext fun x => (if_neg fun q => ?_).symm))
        obtain ⟨b, hb, u₁, u₂, -⟩ := i.noted _ q.2
        obtain ⟨c', y⟩ := List.mem_iff_getElem?.1 hb
        have := ((i.runs c' b y).named I u₂).1
        rw [u₁, show (taken r p a v).party = a.party from rfl, nonce] at this
        obtain rfl : c = c' := Sum.inl.inj (Option.some.inj this)
        obtain rfl : a = b := Option.some.inj (ha.symm.trans y)
        exact begun u₂ (List.length_eq_zero_iff.1 z)
      · rw [if_neg z, if_neg (by exact z), show (taken r p a v).transcript.sid = a.transcript.sid from sid_cons fun h => z (by rw [h]; rfl)]
        rfl
    exact congrArg (fun x => ({ taken r p a v with own := (⟨x, (taken r p a v).own.1.received, ∅⟩, v) } : PrepRun G)) this
  have go (v) := settle_tracks (F := F) hG i (gt v) (lt v) o s
  by_cases q : a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0
  · obtain ⟨k', x, y⟩ := index_of e m
    obtain ⟨ω, z⟩ := i.coin y
    have run (w : World G) (a : PrepRun G) (n : Notes G) (ω : Coins G) (q : a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0)
        (x : w.index ⟨a.transcript.task, r :: a.transcript.past⟩ = some k') (z : n.coins[k']? = some ω) :
        rest (Sim.modeAt F F) c r p a k w s n = w.settle (Sim.modeAt F F) c (taken r p a (nth (ω.dith a.party))) k s n := by
      unfold rest
      rw [if_pos q]
      show w.settle (Sim.modeAt F F) c (taken r p a (Option.elim ((w.index _).bind _) _ _)) k s n = _
      rw [x, Option.bind_some, z]
      rfl
    refine (go (nth (ω.dith a.party))).of_eq (fun U => ?_) (run w a n ω q x z)
    rw [run _ (fillRun owed U.tables a) _ (merge (seats I.1) ω (U I)) q ((index_fill ..).trans x) (by rw [fillNotes, fillCoins_get _ _ _ _ y, z]; rfl), ft,
      show (merge (seats I.1) ω (U I)).dith (fillRun owed U.tables a).party = ω.dith a.party from if_pos (by rw [rid_task e]; exact g.seat)]
  · refine (go a.own.2).of_eq (fun U => ?_) ?_
    · unfold rest; rw [if_neg (by exact q), ← ft]; rfl
    · unfold rest; rw [if_neg q]; rfl
end MoulinMajority.Adaptive.Light
