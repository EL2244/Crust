import MoulinHelped.Witness.PackedCoordinator.Named
import MoulinHelped.Witness.PackedCoordinator.PairSolve
open Moulin Moulin.Base
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Pair
open Classical Finset Function MoulinHelped MoulinHelped.Witness MoulinHelped.Witness.More Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk)

def toldAt (key : KeyInfo) (b : Party nine → Message nine) (s g : ℕ) : Fp := if s = 0 then 0 else
  (outputs (tn key) (fun i g' => (b i).toCoordinator (((tn key).slots - 1) * g' + s - 1)) (coverOf (tn key) {} 3 g)).1
def restAt (key : KeyInfo) (said : Party nine → Response nine) (b : Party nine → Message nine) (s g : ℕ) : Fp :=
  ∑ a ∈ univ \ nine.corrupt, wt a s * ((said a).body.covered g).1 + toldAt key b s g
def shows (key : KeyInfo) (said : Party nine → Response nine) (b : Party nine → Message nine) (j : Party nine) : MoulinMajority.Vals := fun g =>
  (if j = seat7 then at7 (1 - restAt key said b 0 g) (1 - restAt key said b 1 g)
    else if j = seat8 then at8 (1 - restAt key said b 0 g) (1 - restAt key said b 1 g) else 0, 0)
def actAt (key : KeyInfo) (n : ℕ) (prev now : Party nine → Response nine) : CorruptReply nine :=
  if n = 4 then { saying key (fun j => .sent { covered := shows key now (fun i => (prev i).body) j }) with
    spoil := fun i => if i = seat8 then univ else ∅ }
  else saying key fun _ => .sent {}

def pairLiars (xs : List (Move nine)) (key : KeyInfo) : Cheaters nine where
  σ := ℕ × (Party nine → Response nine)
  first := (0, fun _ => .quiet)
  act x s := if s.1 = 0 ∧ x.1.prep = [] ∧ x.1.online = [] then
      moves xs >>= fun _ => pure (actAt key 0 s.2 x.2.said, (1, x.2.said))
    else pure (actAt key s.1 s.2 x.2.said, (s.1 + 1, x.2.said))
  apart x s := by
    split
    · rename_i h
      have ho : ∀ z, decide (x.1.Holds z) = false := by
        intro z; rw [decide_eq_false_iff_not]; intro hz
        unfold CoordRuns.Holds at hz; split at hz <;> simp_all
      exact (Law.calls_bind.2 (Law.calls_iff.1 (calls_moves_zero _ ho xs) |>.imp fun _ _ _ => trivial))
    · trivial

theorem actAt_said (key : KeyInfo) (n : ℕ) (prev now : Party nine → Response nine) (i j : Party nine) :
    (actAt key n prev now).said i ≠ .complaint j := by
  unfold actAt; split_ifs <;> simp [saying]

theorem actAt_mute (key : KeyInfo) (n : ℕ) (prev now : Party nine → Response nine) : (actAt key n prev now).mute = ∅ := by
  unfold actAt; split_ifs <;> rfl

theorem mild (xs : List (Move nine)) (key : KeyInfo) : Mild (pairLiars xs key) := by
  intro x (s : ℕ × (Party nine → Response nine))
  by_cases h : s.1 = 0 ∧ x.1.prep = [] ∧ x.1.online = []
  · have e : (pairLiars xs key).act x s = (moves xs).bind (fun _ => pure (actAt key 0 s.2 x.2.said, (1, x.2.said))) := by
      simp only [pairLiars, h, and_self, if_true]; rfl
    rw [e]
    exact (Law.spends_bind (p := moves xs) (f := fun _ => pure (actAt key 0 s.2 x.2.said, (1, x.2.said)))).2
      ((Law.calls_iff.1 (calls_moves_zero (fun _ => false) (fun _ => rfl) xs)).imp
        fun _ _ _ => fun i j => actAt_said key 0 s.2 x.2.said i j)
  · have e : (pairLiars xs key).act x s = pure (actAt key s.1 s.2 x.2.said, (s.1 + 1, x.2.said)) := by
      simp only [pairLiars, h, if_false]
    rw [e]
    exact fun i j => actAt_said key s.1 s.2 x.2.said i j

variable {g : Oracles} {xs : List (Move nine)} {key : KeyInfo}

theorem Goes.hearP0 (v : View nine) {z z' : GameState nine} (h : Walk g ((moves xs).serve (host (μR (G := nine))) z) ((), z')) :
    More.Goes g (pairLiars xs key) (askCorrupt v) {} (((0 : ℕ), fun _ => .quiet), z) (actAt key 0 (fun _ => .quiet) v.said) {}
      (((1 : ℕ), v.said), z') := by
  refine Four.Wit.Walk.Under.map (·, ({} : CoordRuns nine)) (Four.Wit.Walk.Under.call ?_)
  have hb : Walk g (((pairLiars xs key).act ({}, v) ((0 : ℕ), fun _ => .quiet)).serve (host (μR (G := nine))) z)
      ((actAt key 0 (fun _ => .quiet) v.said, ((1 : ℕ), v.said)), z') := by
    simp only [pairLiars, and_self, if_true]
    rw [show (moves xs >>= fun _ => (Pure.pure (actAt key 0 (fun _ => .quiet) v.said, ((1 : ℕ), v.said)) :
        Prog (Move nine) Move.Reply (CorruptReply nine × (ℕ × (Party nine → Response nine))))) =
      (moves xs).bind (fun _ => Pure.pure (actAt key 0 (fun _ => .quiet) v.said, ((1 : ℕ), v.said))) from rfl,
      Law.serve_bind]
    exact h.bind (.ret _)
  exact Walk.map (fun q : (CorruptReply nine × (ℕ × (Party nine → Response nine))) × GameState nine => (q.1.1, q.1.2, q.2)) hb

theorem Goes.hearP (v : View nine) (m : CoordRuns nine) (n : ℕ) (prev : Party nine → Response nine) (z : GameState nine) :
    More.Goes g (pairLiars xs key) (askCorrupt v) m ((n + 1, prev), z) (actAt key (n + 1) prev v.said) m
      ((n + 1 + 1, v.said), z) := by
  refine Four.Wit.Walk.Under.map (·, m) (Four.Wit.Walk.Under.call ?_)
  have hb : Walk g (((pairLiars xs key).act (m, v) (n + 1, prev)).serve (host (μR (G := nine))) z)
      ((actAt key (n + 1) prev v.said, (n + 1 + 1, v.said)), z) := by
    simp only [pairLiars, Nat.succ_ne_zero, false_and, if_false]
    exact .ret _
  exact Walk.map (fun q : (CorruptReply nine × (ℕ × (Party nine → Response nine))) × GameState nine => (q.1.1, q.1.2, q.2)) hb

theorem Goes.gatherP (n : ℕ) (prev : Party nine → Response nine) (t : Task nine) (v : View nine) (opens : Bool)
    (x : Party nine → Coordinator nine (Response nine)) (I : ℕ → GameState nine → Prop) (Q : Party nine → Response nine → ℕ → Prop)
    (hx : ∀ j ∈ hon t, ∀ z, I j z → ∃ w z', (∀ m σ, More.Goes g (pairLiars xs key) (x j) m (σ, z) w m (σ, z')) ∧
      Q j w z.1.runs.length ∧ I (j + 1) z')
    (hskip : ∀ j ∉ hon t, ∀ z, I j z → I (j + 1) z) (m : CoordRuns nine) (z : GameState nine) (hz : I 0 z) :
    ∃ (w : Party nine → Response nine) (c : Party nine → ℕ × ℕ) (m' : CoordRuns nine) (z' : GameState nine) (said : Party nine → Response nine),
      said = (fun j => if j ∈ hon t then w j else .quiet) ∧
      More.Goes g (pairLiars xs key) (gather t v opens x) m ((n + 1, prev), z) (actAt key (n + 1) prev said, w, c) m'
        ((n + 1 + 1, said), z') ∧
      (∀ j ∈ nine.corrupt, w j = (actAt key (n + 1) prev said).said j) ∧ (∀ j ∈ hon t, Q j (w j) (c j).1) ∧ I nine.n z' := by
  obtain ⟨y, m₁, z₁, h₁, hy, hI⟩ := More.Goes.each (g := g) (B := pairLiars xs key) (n + 1, prev) nine.n
    (fun j => if j ∈ t.parties \ nine.corrupt then do
      let c := ((← move .look).2, (← move (.online .look)).2.1.length); let w ← x j
      let c' := ((← move .look).2, (← move (.online .look)).2.1.length)
      modify fun s => { s with prep := s.prep ++ List.Ico c.1 c'.1, online := s.online ++ List.Ico c.2 c'.2 }
      Pure.pure (w, c)
    else Pure.pure (.quiet, 0)) I (fun j a => (j ∈ hon t → Q j a.1 a.2.1) ∧ (j ∉ hon t → a.1 = .quiet)) (fun j m z hz => by
      by_cases hj : j ∈ hon t
      · obtain ⟨w, z', hw, hQ, hI⟩ := hx j hj z hz
        rw [if_pos (show j ∈ t.parties \ nine.corrupt from hj)]
        exact ⟨_, _, z', (More.Goes.move _ _ _ (walk_look g _)).bind ((More.Goes.move _ _ _ (walk_after_look g _)).bind
          ((hw _ _).bind ((More.Goes.move _ _ _ (walk_look g _)).bind ((More.Goes.move _ _ _ (walk_after_look g _)).bind
            (More.Goes.bind (hub_modify _ _ _) (More.Goes.pure _ _ _)))))), ⟨fun _ => hQ, fun h => absurd hj h⟩, hI⟩
      · rw [if_neg (show ¬ j ∈ t.parties \ nine.corrupt from hj)]
        exact ⟨_, m, z, More.Goes.pure _ _ _, ⟨fun h => absurd h hj, fun _ => rfl⟩, hskip j hj z hz⟩) m z hz
  have hs : (fun j => (y j).1) = fun j => if j ∈ hon t then
      (if j ∈ (actAt key (n + 1) prev fun j => (y j).1).mute then .quiet else
        if j ∈ nine.corrupt then (actAt key (n + 1) prev fun j => (y j).1).said j else (y j).1) else .quiet := by
    funext j
    by_cases hj : j ∈ hon t
    · simp only [if_pos hj, actAt_mute, notMem_empty, if_false, if_neg (mem_sdiff.1 hj).2]
    · simp only [if_neg hj]; exact (hy j).2 hj
  refine ⟨_, _, _, z₁, fun j => (y j).1, hs, h₁.bind ((Goes.hearP _ _ n _ _).bind
    (More.Goes.bind (hub_modify _ _ _) (More.Goes.pure _ _ _))), fun j hj => ?_, fun j hj => ?_, hI⟩
  · simp only [actAt_mute, notMem_empty, if_false, hj, if_true]
  · simp only [actAt_mute, notMem_empty, if_false, (mem_sdiff.1 hj).2]
    exact (hy j).1 hj
end MoulinHelped.Packed.CoordinatorWitness.Pair
