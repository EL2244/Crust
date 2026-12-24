import Ml87.Glaze.Groups.Proof.Pool.CountsTools
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.Counts` for keys on small groups.
/-! # The calls of the simulator -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Classical JointTest
open Glaze.Game.Hybrid (Paid)
variable {Γ : Setting} (ν : PMF (Option Trial)) (C : Finset (Party Γ.ρ)) {a b : ℕ}
namespace Count

def moveCost (a b : ℕ) : Move (scheme Γ) → ℕ | .oracle _ => a | .step .. => b | _ => 0
/-- The price of a call of an oracle or a resource of the pool. -/
def belowCost (a : ℕ) : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ → ℕ
  | .inl (.inl _) | .inl (.inr (.inl _)) => a
  | _ => 0
theorem oracle_paid (y) : Paid (moveCost (Γ := Γ) a b) (move (.oracle y)) a := one _ le_rfl
theorem ideal_paid (c x) : Paid (moveCost (Γ := Γ) a b) (move (.ideal c x)) 0 := one _ le_rfl
theorem step_paid (i : Party Γ.ρ) (run x) : Paid (moveCost a b) (Joined.stepping i run x) b := map (one _ le_rfl)
theorem read_paid (p : Prop) (z : Ora₂ Γ) (g : Stand Γ) : Paid (moveCost a b) (g.read p z) 0 := elim (map (draw _)) fun _ => trivial
theorem spin_paid (seed n) (g : Stand Γ) : Paid (moveCost a b) (g.spin seed n) 0 := elim trivial fun _ => map (ideal_paid ..)
theorem call_paid (c x) (g : Stand Γ) : Paid (moveCost a b) (g.call ν C c x) 0 := map (draw _)
theorem below_paid (c : Option (Party Γ.ρ)) (y) (g : Stand Γ) : Paid (moveCost a b) (below ν C c y g) (belowCost a y) := by
  rcases y with (y | z | z) | x | x
  · exact map (oracle_paid _)
  · exact map (oracle_paid _)
  · cases z with
    | turn | shifts => exact rest (spin_paid ..) fun _ => elim (read_paid ..) fun _ => trivial
    | _ => exact read_paid ..
  · exact call_paid ν C _ _ _
  · cases x with
    | commit => simp only [below]; split <;> exact call_paid ν C _ _ _
    | proveKey => simp only [below]; split; exacts [trivial, call_paid ν C _ _ _]
    | _ => exact call_paid ν C _ _ _
theorem claim_paid {Q : Type} {R : Q → Type} {c : Q → ℕ} {ora : (z : Ora₂ Γ) → Prog Q R z.Ans} (h : ∀ z, Paid c (ora z) 0) (p : Round Γ) (x) :
    Paid c (p.claim ora x) 0 := free (h _) fun _ => free (h _) fun _ => free (h _) fun _ => trivial
theorem claiming_paid (p x) (g : Stand Γ) : Paid (moveCost a b) (claiming ν C p x g) 0 :=
  serve (c := fun _ => 0) (fun _ _ => below_paid ..) (claim_paid (fun _ => one _ le_rfl) ..) _
theorem adapt_paid (i : Party Γ.ρ) (pair marked) (x : Ask Γ) (s : Rounds Γ) :
    Paid (belowCost a) (adapt true i pair marked (.inr x) s) 0 := by
  have claim (p : Round Γ) (x) : Paid (belowCost a) (p.claim ora₂ x) 0 := claim_paid (ora := ora₂) (fun _ => one _ le_rfl) p x
  cases x with
  | join id S B =>
    refine free (one _ le_rfl) fun _ => ?_
    split
    · exact free (loop_free fun _ => paid_members fun _ => one _ le_rfl) fun _ => trivial
    · trivial
  | toss | name => simp only [adapt]; trivial
  | _ =>
    simp only [adapt]; generalize s _ = p; cases p
    · trivial
    · dsimp only
      repeat' first | trivial | exact claim .. | exact one _ le_rfl | exact draw _ | split | refine map ?_ | refine free ?_ fun _ => ?_ | refine loop_free fun _ => ?_
theorem next_paid (tr) (i : Party Γ.ρ) (p : Round Γ) (x : In₂ Γ) : Paid (belowCost a) (p.next tr i x) 0 := by
  cases x <;> simp only [Round.next] <;> repeat' first
    | trivial | exact one _ le_rfl | split | refine map ?_ | refine free ?_ fun _ => ?_ | refine paid_members fun _ => ?_
theorem relay_paid (i : Party Γ.ρ) (run pair marked x) (y : Op Γ) (s) :
    Paid (moveCost a b) (relay ν C i run pair marked x y s) (weight a a 0 0 b y) := by
  have own (y : Ask Γ) (s : Rounds Γ × Stand Γ) := map (f := fun r => (r.1.1, r.1.2, r.2))
    (serve (below_paid (a := a) (b := b) ν C (some i)) (adapt_paid i pair marked y s.1) s.2)
  cases y with
  | hash y => exact map (oracle_paid _)
  | ora z => cases z <;> exact map (oracle_paid _)
  | join id S B =>
    refine free (own ..) fun r => ?_
    dsimp only; split
    · exact rest (step_paid ..) fun _ => by split; exacts [map (own ..), trivial]
    · exact free (ret _) fun _ => by split; exacts [map ((own ..).mono (Nat.zero_le _)), trivial]
  | tag id =>
    refine free (own ..) fun r => ?_
    dsimp only; split
    · exact rest (step_paid ..) fun _ => trivial
    · trivial
  | commit id S B n => exact map (step_paid ..)
  | «open» id n v => exact map (step_paid ..)
  | score | link => trivial
  | prove id n ct c o =>
    simp only [relay]; split
    · refine rest (step_paid ..) fun _ => ?_
      split
      · exact free (claiming_paid ..) fun _ => free (draw _) fun _ => by split <;> trivial
      · trivial
    · trivial
  | check id y => exact own ..
  | respond id S n ct label c os ls =>
    simp only [relay]; split
    · exact free (paid_members fun _ => free (claiming_paid ..) fun _ => ideal_paid ..) fun _ => map (step_paid ..)
    · trivial
theorem complete_paid (k st id p) (g : Stand Γ) : Paid (moveCost a b) (complete C k st id p g) a := by
  rw [complete]; split
  · exact free (paid_members fun _ => ideal_paid ..) fun _ => free (ideal_paid ..) fun _ => free (ideal_paid ..) fun _ =>
      rest (oracle_paid _) fun _ => trivial
  · trivial
theorem naming_paid (st x) (g : Stand Γ) : Paid (moveCost a b) (naming st g x) 0 := by
  unfold naming; split
  exacts [elim trivial fun _ => map (ideal_paid ..), trivial]
theorem ahead_paid (i : Party Γ.ρ) (run x) (g : Stand Γ) : Paid (moveCost a b) (ahead i run x g) b := by
  rcases x with t | x
  · exact map (one _ le_rfl)
  · cases x <;> first | trivial | exact map (step_paid ..)
/-- The price of a call in a step, where a step over the check costs `m`. -/
def outerCost (a m : ℕ) : ((Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) ⊕ Inner Γ → ℕ | .inl y => belowCost a y | .inr _ => m
theorem outer_paid (m : ℕ) (i : Party Γ.ρ) (x) (s : State₂ Γ) : Paid (outerCost a m) (outer i x s) (a + m) := by
  have pool (id : Sid) (x : In₂ Γ) : Paid (outerCost a m) (Prog.via (fun y => call (R := Steps.Ans Γ) (.inl y)) <|
      (s.2 id).elim (pure (Said₂.inner .refused, s)) fun p => do
        let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
        (·.elim (.inner .refused, s) fun r => (r.1, s.1, Function.update s.2 id (some r.2))) <$> p.next tr i x) a := by
    refine via (c := belowCost a) (fun _ => ?_) (elim (ret _) fun _ => rest (map ?_) fun _ => map (next_paid ..)) <;>
      exact one _ le_rfl
  rcases x with t | x
  · exact map (one _ (Nat.le_add_left ..))
  cases x with
  | list id S B => simp only [outer]; split; exacts [trivial, map (one _ (Nat.le_add_left ..))]
  | ready id => exact seq a m le_rfl (pool ..) fun _ => map (one _ le_rfl)
  | toss id x | link id x | check id x => exact (pool ..).mono (Nat.le_add_right ..)
  | _ => exact map (one _ (Nat.le_add_left ..))
theorem standing_paid (row : Γ.OnLines) (Qa Qs : ℕ) (k : Public) (x : Move (pooled Γ ν)) (g) :
    Paid (moveCost a b) (standing ν C Qa Qs k x g) (if x.isOracle then a else 2 ^ 12 * a + 2 * b) := by
  cases x with
  | oracle y =>
    refine map ((below_paid ..).mono ?_)
    rcases y with y | z | z
    exacts [le_rfl, le_rfl, Nat.zero_le _]
  | corrupt i => trivial
  | ideal c x => rw [standing]; split; exacts [free (call_paid ν C _ _ _) fun _ => free (naming_paid ..) fun _ => trivial, trivial]
  | step i run x =>
    rw [standing]; split
    · refine seq (a + (b + (2110 * a + 306 * 0 + 25 * 0 + b))) a (by simp [Move.isOracle]; omega)
        (serve (fun y z => ?_) (outer_paid _ ..) _) fun r => ?_
      · rcases y with y | ⟨marked, x, s⟩
        · exact below_paid ..
        · exact seq _ _ le_rfl (ahead_paid ..) fun _ => map (serve (relay_paid ν C i run _ _ _) (controlled row ..) _)
      · dsimp only; split
        · exact rest (elim trivial fun _ => complete_paid ..) fun _ => trivial
        · trivial
    · trivial
end Count
open Count

theorem counts : Counts := by
  intro Γ ν C n A row _ _ cnt x
  have h (a b : ℕ) : Paid (moveCost a b) (realize ν C n.Qa n.Qs A x) (a * n.q + (2 ^ 12 * a + 2 * b) * n.qM) :=
    map (serve (standing_paid ν C row _ _ _) (two _ _ (cnt _).1 (cnt _).2) _)
  exact ⟨Game.Hybrid.Count.calls (c := moveCost 1 0) (fun y => by cases y <;> rfl) ((h 1 0).mono (by simp [Numbers.realized])),
    Game.Hybrid.Count.calls (c := moveCost 0 1) (fun y => by cases y <;> rfl) ((h 0 1).mono (by simp [Numbers.realized]))⟩

end Glaze.Game.Joined.Hybrid
