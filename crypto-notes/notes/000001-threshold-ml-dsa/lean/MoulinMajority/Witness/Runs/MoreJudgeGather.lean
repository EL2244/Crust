import MoulinMajority.Witness.Runs.MisfitWalk
open Common Moulin.Base
noncomputable section
namespace MoulinMajority.Witness.More
open Classical Finset Function MoulinMajority MoulinMajority.Witness Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Moulin.Base.Four.Wit.Walk (Walk)
variable {G : Setup}

def listed (xs : List (Move G)) (A : ℕ → CorruptReply G) : Cheaters G where
  σ := ℕ
  first := (0 : ℕ)
  act x s := if s = (0 : ℕ) ∧ x.1.prep = [] ∧ x.1.online = [] then moves xs >>= fun _ => pure (A 0, (1 : ℕ))
    else pure (A s, Nat.succ s)
  apart x s := by
    split
    · rename_i h
      have ho : ∀ z, decide (x.1.Holds z) = false := by
        intro z; rw [decide_eq_false_iff_not]; intro hz
        unfold CoordRuns.Holds at hz; split at hz <;> simp_all
      exact (Law.calls_bind.2 (Law.calls_iff.1 (calls_moves_zero _ ho xs) |>.imp fun _ _ _ => trivial))
    · trivial

def Goes (g : Oracles) (B : Cheaters G) {β : Type} (p : Coordinator G β) (m : CoordRuns G) (s : B.σ × GameState G) (a : β) (m' : CoordRuns G)
    (s' : B.σ × GameState G) : Prop :=
  Four.Wit.Walk.Under g (Law.nest (hubH B) (host (μR (G := G)))) (p.run m) s (a, m') s'

variable {g : Oracles} {B : Cheaters G} {β γ : Type}

theorem Goes.bind {p : Coordinator G β} {f : β → Coordinator G γ} {m m' m'' : CoordRuns G} {s s' s'' : B.σ × GameState G} {a : β} {b : γ}
    (h : Goes g B p m s a m' s') (h' : Goes g B (f a) m' s' b m'' s'') : Goes g B (p >>= f) m s b m'' s'' := hub_bind h h'
theorem Goes.pure (a : β) (m : CoordRuns G) (s : B.σ × GameState G) : Goes g B (Pure.pure a) m s a m s := hub_pure a m s
theorem Goes.drawn {p : PMF β} {a : β} (h : a ∈ p.support) (m : CoordRuns G) (s : B.σ × GameState G) :
    Goes g B (MoulinMajority.drawn p) m s a m s := (Four.Wit.Walk.Under.sample h).map (·, m)
theorem Goes.move (x : Move G) (m : CoordRuns G) (σ : B.σ) {z z' : GameState G} {r : x.Reply}
    (h : Walk g (host (μR (G := G)) x z) (r, z')) : Goes g B (MoulinMajority.move x) m (σ, z) r m (σ, z') := hub_move x m σ z z' r h

theorem walk_ora (g : Oracles) (y : Ora) (z : GameState G) : Walk g (host (μR (G := G)) (.online (.ora y)) z) (g y, z) := by
  obtain ⟨w, s⟩ := z
  exact .ask (.ret _)

theorem Goes.ora (y : Ora) (m : CoordRuns G) (s : B.σ × GameState G) : Goes g B (oracles (call y)) m s (g y) m s :=
  (under_move B g (.online (.ora y)) s.1 s.2 s.2 (g y) (walk_ora g y s.2)).map (·, m)

theorem Goes.hear0 (xs : List (Move G)) (A : ℕ → CorruptReply G) (v : View G) {z z' : GameState G}
    (h : Walk g ((moves xs).serve (host (μR (G := G))) z) ((), z')) :
    Goes g (listed xs A) (askCorrupt v) {} ((0 : ℕ), z) (A 0) {} ((1 : ℕ), z') := by
  refine Four.Wit.Walk.Under.map (·, ({} : CoordRuns G)) (Four.Wit.Walk.Under.call ?_)
  have hb : Walk g (((listed xs A).act ({}, v) (0 : ℕ)).serve (host (μR (G := G))) z) ((A 0, (1 : ℕ)), z') := by
    simp only [listed, and_self, if_true]
    rw [show (moves xs >>= fun _ => (Pure.pure (A 0, 1) : Prog (Move G) Move.Reply (CorruptReply G × ℕ))) =
      (moves xs).bind (fun _ => Pure.pure (A 0, 1)) from rfl, Law.serve_bind]
    exact h.bind (.ret _)
  exact Walk.map (fun q : (CorruptReply G × ℕ) × GameState G => (q.1.1, q.1.2, q.2)) hb

theorem Goes.hear (xs : List (Move G)) (A : ℕ → CorruptReply G) (v : View G) (m : CoordRuns G) (n : ℕ) (z : GameState G) :
    Goes g (listed xs A) (askCorrupt v) m ((n + 1 : ℕ), z) (A (n + 1)) m ((n + 2 : ℕ), z) := by
  refine Four.Wit.Walk.Under.map (·, m) (Four.Wit.Walk.Under.call ?_)
  have hb : Walk g (((listed xs A).act (m, v) (n + 1 : ℕ)).serve (host (μR (G := G))) z) ((A (n + 1), (n + 2 : ℕ)), z) := by
    simp only [listed, Nat.succ_ne_zero, false_and, if_false]
    exact .ret _
  exact Walk.map (fun q : (CorruptReply G × ℕ) × GameState G => (q.1.1, q.1.2, q.2)) hb

theorem Goes.each (σ : B.σ) : ∀ (n : ℕ) (F : Fin n → Coordinator G β) (I : ℕ → GameState G → Prop) (Q : Fin n → β → Prop),
    (∀ (i : Fin n) m z, I i z → ∃ a m' z', Goes g B (F i) m (σ, z) a m' (σ, z') ∧ Q i a ∧ I (i + 1) z') →
    ∀ m z, I 0 z → ∃ v m' z', Goes g B (Common.each n F) m (σ, z) v m' (σ, z') ∧ (∀ i, Q i (v i)) ∧ I n z'
  | 0, F, _, _, _, m, z, h => ⟨Fin.elim0, m, z, hub_each_zero F m _, fun i => i.elim0, h⟩
  | n + 1, F, I, Q, hF, m, z, h => by
    obtain ⟨a, m₁, z₁, h₁, ha, hI⟩ := hF 0 m z h
    obtain ⟨v, m₂, z₂, h₂, hv, hI'⟩ := Goes.each σ n (fun i => F i.succ) (fun k => I (k + 1)) (fun i => Q i.succ)
      (fun i m z hz => hF i.succ m z hz) m₁ z₁ hI
    exact ⟨Fin.cons a v, m₂, z₂, hub_each_succ F h₁ h₂, fun i => Fin.cases ha hv i, hI'⟩

theorem Goes.gather (xs : List (Move G)) (A : ℕ → CorruptReply G) (n : ℕ) (hA : (A (n + 1)).mute = ∅) (t : Task G) (v : View G)
    (opens : Bool) (x : Party G → Coordinator G (Response G)) (I : ℕ → GameState G → Prop) (Q : Party G → Response G → ℕ → Prop)
    (hx : ∀ j ∈ hon t, ∀ z, I j z → ∃ w z', (∀ m σ, Goes g (listed xs A) (x j) m (σ, z) w m (σ, z')) ∧
      Q j w z.1.runs.length ∧ I (j + 1) z')
    (hskip : ∀ j ∉ hon t, ∀ z, I j z → I (j + 1) z) (m : CoordRuns G) (z : GameState G) (hz : I 0 z) :
    ∃ w c m' z', Goes g (listed xs A) (MoulinMajority.gather t v opens x) m ((n + 1 : ℕ), z) (A (n + 1), w, c) m' ((n + 2 : ℕ), z') ∧
      (∀ j ∈ G.corrupt, w j = (A (n + 1)).said j) ∧ (∀ j ∈ hon t, Q j (w j) (c j).1) ∧ I G.n z' := by
  obtain ⟨y, m₁, z₁, h₁, hy, hI⟩ := Goes.each (g := g) (B := listed xs A) (n + 1 : ℕ) G.n
    (fun j => if j ∈ t.parties \ G.corrupt then do
      let c := ((← MoulinMajority.move .look).2, (← MoulinMajority.move (.online .look)).2.1.length); let w ← x j
      let c' := ((← MoulinMajority.move .look).2, (← MoulinMajority.move (.online .look)).2.1.length)
      modify fun s => { s with prep := s.prep ++ List.Ico c.1 c'.1, online := s.online ++ List.Ico c.2 c'.2 }
      Pure.pure (w, c)
    else Pure.pure (.quiet, 0)) I (fun j a => j ∈ hon t → Q j a.1 a.2.1) (fun j m z hz => by
      by_cases hj : j ∈ hon t
      · obtain ⟨w, z', hw, hQ, hI⟩ := hx j hj z hz
        rw [if_pos (show j ∈ t.parties \ G.corrupt from hj)]
        exact ⟨_, _, z', (Goes.move _ _ _ (walk_look g _)).bind ((Goes.move _ _ _ (walk_after_look g _)).bind ((hw _ _).bind
            ((Goes.move _ _ _ (walk_look g _)).bind ((Goes.move _ _ _ (walk_after_look g _)).bind
              (Goes.bind (hub_modify _ _ _) (Goes.pure _ _ _)))))), fun _ => hQ, hI⟩
      · rw [if_neg (show ¬ j ∈ t.parties \ G.corrupt from hj)]
        exact ⟨_, m, z, Goes.pure _ _ _, fun h => absurd h hj, hskip j hj z hz⟩) m z hz
  refine ⟨_, _, _, z₁, h₁.bind ((Goes.hear xs A _ _ n _).bind (Goes.bind (hub_modify _ _ _) (Goes.pure _ _ _))),
    fun j hj => ?_, fun j hj => ?_, hI⟩
  · simp only [hA, notMem_empty, if_false, hj, if_true]
  · simp only [hA, notMem_empty, if_false, (mem_sdiff.1 hj).2]
    exact hy j hj
end MoulinMajority.Witness.More
