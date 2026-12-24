import Glaze.Game.Proof.Pool.CountsTools
/-! # The calls of the simulator

An oracle call costs `a`, a step costs `b` and a call of the check is free. The two counts are the prices `(1, 0)` and `(0, 1)`. -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Classical JointTest
variable {Γ : Setting} (C : Finset (Party Γ.ρ)) {a b : ℕ}
namespace Count

def moveCost (a b : ℕ) : Move (scheme Γ) → ℕ | .oracle _ => a | .step .. => b | _ => 0
/-- The price of a call of an oracle or a resource of the pool. -/
def belowCost (a : ℕ) : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ → ℕ
  | .inl (.inl _) | .inl (.inr (.inl _)) => a
  | _ => 0
theorem oracle_paid (y) : Paid (moveCost (Γ := Γ) a b) (move (.oracle y)) a := one _ le_rfl
theorem ideal_paid (c x) : Paid (moveCost (Γ := Γ) a b) (move (.ideal c x)) 0 := one _ le_rfl
theorem step_paid (i : Party Γ.ρ) (run x) : Paid (moveCost a b) (Game.stepping i run x) b := map (one _ le_rfl)
theorem read_paid (z : Ora₂ Γ) (g : Stand Γ) : Paid (moveCost a b) (g.read z) 0 := elim (map (draw _)) fun _ => trivial
theorem hidden_paid (z : Ora₂ Γ) (g : Stand Γ) : Paid (moveCost a b) (g.readHidden z) 0 := elim (map (draw _)) fun _ => trivial
theorem below_paid (c : Option (Party Γ.ρ)) (y) (g : Stand Γ) : Paid (moveCost a b) (below C c y g) (belowCost a y) := by
  rcases y with (y | z | z) | x
  · exact map (oracle_paid _)
  · exact map (oracle_paid _)
  · cases z with
    | tossOut seed l n => exact rest (elim trivial fun _ => map (ideal_paid ..)) fun _ => elim (read_paid ..) fun _ => trivial
    | pads | checkPad => rw [below]; split; exacts [hidden_paid .., read_paid ..]
    | _ => exact read_paid ..
  · exact map (draw _)
theorem adapt_paid (i : Party Γ.ρ) (pair sent) (x : Ask Γ) (s : Rounds Γ) :
    Paid (belowCost a) (adapt i pair sent (.inr x) s) 0 := by
  cases x with
  | join id S B =>
    refine free (one _ le_rfl) fun _ => ?_
    split
    · exact free (loop_free fun _ => members_free fun _ => one _ le_rfl) fun _ => trivial
    · trivial
  | check id y =>
    obtain ⟨n, l, ct, c, o⟩ := y
    simp only [adapt]; generalize s _ = p; cases p
    · trivial
    · exact elim trivial fun _ => rest (one _ le_rfl) fun _ => map (one _ le_rfl)
  | toss => simp only [adapt]; trivial
  | _ =>
    simp only [adapt]; generalize s _ = p; cases p
    · trivial
    · first
        | trivial | exact map (one _ le_rfl) | exact rest (one _ le_rfl) fun _ => map (one _ le_rfl)
        | exact free (one _ le_rfl) fun _ => free (draw _) fun _ => free (draw _) fun _ => free (one _ le_rfl) fun _ =>
            free (one _ le_rfl) fun _ => trivial
theorem next_paid (tr pair) (i : Party Γ.ρ) (p : Round Γ) (x : In₂ Γ) : Paid (belowCost a) (p.next tr pair i x) 0 := by
  cases x <;> simp only [Round.next] <;> repeat' first
    | trivial | exact one _ le_rfl | exact draw _ | split | refine free ?_ fun _ => ?_
    | refine members_free fun _ => ?_ | refine loop_free fun _ => ?_
theorem offsets_paid (id S n) (g : Stand Γ) : Paid (moveCost a b) (offsets C id S n g) 0 :=
  rest (members_free fun _ => map (ideal_paid ..)) fun _ => trivial
theorem relay_paid (i : Party Γ.ρ) (run pair sent x) (y : Op Γ) (s) :
    Paid (moveCost a b) (relay C i run pair sent x y s) (weight a a 0 0 b y) := by
  have own (y : Ask Γ) (s : Rounds Γ × Stand Γ) := map (f := fun r => (r.1.1, r.1.2, r.2))
    (serve (below_paid (a := a) (b := b) C (some i)) (adapt_paid i pair sent y s.1) s.2)
  have toss (seed l n g) : Paid (moveCost a b) (below C none (.inl (.inr (.inr (.tossOut seed l n)))) g) 0 := below_paid ..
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
  | commit id S n => exact map (step_paid ..)
  | «open» id n v => exact map (step_paid ..)
  | score id S n c =>
    simp only [relay]; split
    · exact rest (offsets_paid ..) fun _ => trivial
    · trivial
  | prove id n ct c o =>
    simp only [relay]; split
    · refine free (offsets_paid ..) fun _ => rest (step_paid ..) fun _ => ?_
      split
      · trivial
      · exact rest (toss ..) fun _ => trivial
    · trivial
  | check id y => exact own ..
  | respond id S n ct c os =>
    simp only [relay]; split
    · exact free (offsets_paid ..) fun _ => free (members_free fun _ => free (toss ..) fun _ => ideal_paid ..) fun _ => map (step_paid ..)
    · trivial
theorem complete_paid (k st id p) (g : Stand Γ) : Paid (moveCost a b) (complete C k st id p g) a := by
  rw [complete]; split
  · exact free (members_free fun _ => free (ideal_paid ..) fun _ => ideal_paid ..) fun _ => free (ideal_paid ..) fun _ =>
      free (ideal_paid ..) fun _ => rest (oracle_paid _) fun _ => trivial
  · trivial
theorem ahead_paid (i : Party Γ.ρ) (run x) (g : Stand Γ) : Paid (moveCost a b) (ahead i run x g) b := by
  rcases x with t | x
  · exact map (one _ le_rfl)
  · cases x <;> first | trivial | exact map (step_paid ..)
/-- The price of a call in a step, where a step over the check costs `m`. -/
def outerCost (a m : ℕ) : ((Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) ⊕ Inner Γ → ℕ | .inl y => belowCost a y | .inr _ => m
theorem outer_paid (m : ℕ) (i : Party Γ.ρ) (x) (s : State₂ Γ) : Paid (outerCost a m) (outer i x s) (a + m) := by
  have pool (id : B32) (x : In₂ Γ) : Paid (outerCost a m) (Prog.via (fun y => call (R := Steps.Ans Γ) (.inl y)) <|
      (s.2 id).elim (pure (Said₂.inner .refused, s)) fun p => do
        let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
        (·.elim (.inner .refused, s) fun r => (r.1, s.1, Function.update s.2 id (some r.2))) <$> p.next tr s.1.2.2.pair i x) a := by
    refine via (c := belowCost a) (fun _ => ?_) (elim (ret _) fun _ => rest (map ?_) fun _ => map (next_paid ..)) <;>
      exact one _ le_rfl
  rcases x with t | x
  · exact map (one _ (Nat.le_add_left ..))
  cases x with
  | pool7 id x => exact seq a m le_rfl (pool ..) fun _ => map (one _ le_rfl)
  | pool2 id x | pool3 id x | pool4 id x | pool5 id x | pool6 id x => exact (pool ..).mono (Nat.le_add_right ..)
  | _ => exact map (one _ (Nat.le_add_left ..))
theorem standing_paid (hN : Γ.ρ.N ≤ 20) (hK : Γ.ρ.K ≤ 375) (Qa Qs Qr : ℕ) (k : Public) (x : Move (scheme₂ Γ)) (g) :
    Paid (moveCost a b) (standing C Qa Qs Qr k x g) (if x.isOracle then a else 2 ^ 16 * a + 2 * b) := by
  cases x with
  | oracle y =>
    refine map ((below_paid ..).mono ?_)
    rcases y with y | z | z
    exacts [le_rfl, le_rfl, Nat.zero_le _]
  | corrupt i => trivial
  | ideal c x => rw [standing]; split; exacts [map ((below_paid ..).mono (Nat.zero_le _)), trivial]
  | step i run x =>
    rw [standing]; split
    · refine seq (a + (b + (55523 * a + 375 * 0 + 20 * 0 + b))) a (by simp [Move.isOracle]; omega)
        (serve (fun y z => ?_) (outer_paid _ ..) _) fun r => ?_
      · rcases y with y | ⟨sent, x, s⟩
        · exact below_paid ..
        · exact seq _ _ le_rfl (ahead_paid ..) fun _ => map (serve (relay_paid C i run _ _ _) (controlled hN hK ..) _)
      · dsimp only; split
        · exact rest (elim trivial fun _ => complete_paid ..) fun _ => trivial
        · trivial
    · trivial
end Count
open Hybrid.Count

theorem counts : Counts := by
  intro Γ C n Qr A row _ cnt x
  obtain ⟨hN, hK⟩ := rows_le row
  have h (a b : ℕ) : Paid (moveCost a b) (realize C n.Qa n.Qs Qr A x) (a * n.q + (2 ^ 16 * a + 2 * b) * n.qM) :=
    map (serve (standing_paid C hN hK _ _ _ _) (two _ _ (cnt _).1 (cnt _).2) _)
  exact ⟨Count.calls (c := moveCost 1 0) (fun y => by cases y <;> rfl) ((h 1 0).mono (by simp [Numbers.realized])),
    Count.calls (c := moveCost 0 1) (fun y => by cases y <;> rfl) ((h 0 1).mono (by simp [Numbers.realized]))⟩

end Glaze.Game.Hybrid
