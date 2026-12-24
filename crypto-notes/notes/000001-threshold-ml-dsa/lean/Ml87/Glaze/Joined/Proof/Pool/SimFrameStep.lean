import Ml87.Glaze.Joined.Proof.Pool.SimTools
-- A copy of `Glaze.Joined.Proof.Pool.SimFrameStep` at the constants of ML-DSA-87.
/-! # The value of the three hosts at a step of a party -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} (ν : PMF (Option Trial)) (C : Finset (Party Γ.ρ)) (Qa Qs : ℕ) (k : Public)
/-- The operations of party `i` in the last hybrid. -/
def opL (i : Party Γ.ρ) (sent : Party Γ.ρ → Bool) : (y : Op Γ) → Vault Γ × Below Γ → PMF (y.Ans × Vault Γ × Below Γ) :=
  under (topHost ν C Qa) (operating k i sent)
/-- The operations of party `i` as the simulator answers them. -/
def opR (i : Party Γ.ρ) (run : ℕ) (pair : Party Γ.ρ → B32) (sent : Party Γ.ρ → Bool) (x : Command (types Γ) ⊕ In Γ) :
    (y : Op Γ) → (Rounds Γ × Stand Γ) × Game₁ Γ → PMF (y.Ans × (Rounds Γ × Stand Γ) × Game₁ Γ) :=
  under (checkHost Qa Qs) (relay ν C i run pair sent x)
/-- The pools of the check and the table of the oracles. -/
abbrev Under (Γ : Setting) := (Sid → Option (Pool Γ)) × Tab (Hashes Γ)
/-- The calls of party `i` in the game over the check. -/
def callG (i : Party Γ.ρ) : (y : (Bytes ⊕ Ora Γ) ⊕ Ask Γ) → Under Γ → PMF (Two (Hashes Γ) Ask.Ans y × Under Γ) :=
  under (envHost Γ) ((scheme Γ).link (fun _ => False) i)
/-- The operations of party `i` in the game over the check. -/
def opG (i : Party Γ.ρ) : (y : Op Γ) → Vault Γ × Under Γ → PMF (y.Ans × Vault Γ × Under Γ) := under (callG i) (operate k i)
variable {ν}
/-- The step may run. -/
abbrev Runs (w : Log (pooled Γ ν)) (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ In₂ Γ) : Prop :=
  i ∉ C ∧ (model₂ Γ _ _ Qa Qs).allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t)

theorem lawWith_within (i run sent x) (o : Own Γ) (b : Below Γ) : lawWith (topHost ν C Qa) (within k i run sent x o) b =
    (lawWith (opL ν C Qa k i sent) (control k i run x o.1) (o.2, b)).map fun r => ((r.1.1, r.1.2, r.2.1), r.2.2) := by
  rw [within, lawWith_map, lawWith_under, PMF.map_comp]; rfl
theorem left_refused {i run x} {s : Left Γ ν} (h : ¬ Runs C Qa Qs s.log i run x) :
    left ν C Qa Qs k (.step i run x) s = .pure (none, s) := by
  simp only [left, under, calling]
  rw [if_neg h, lawWith_pure, PMF.pure_map]
theorem right_refused {i run x} {t : Right Γ ν} (h : ¬ Runs C Qa Qs t.log i run x) :
    right ν C Qa Qs k (.step i run x) t = .pure (none, t) := by
  simp only [right, under, standing]
  rw [if_neg h, lawWith_pure, PMF.pure_map]
theorem left_step {i run x} {s : Left Γ ν} (h : Runs C Qa Qs s.log i run x) :
    left ν C Qa Qs k (.step i run x) s = (lawWith (topHost ν C Qa) (stepping k i run x (s.1.2 i)) s.2).map fun r =>
      (some (r.1.1, []), (s.log.add (.step i run x r.1.1 []), update s.1.2 i r.1.2), r.2) := by
  simp only [left, under, calling]
  rw [if_pos h, lawWith_map, PMF.map_comp]; rfl
/-- A step whose outer part is one call of a step over the check. -/
theorem right_inner {i run x} {t : Right Γ ν} (h : Runs C Qa Qs t.log i run x) (hx : ∀ id l, x ≠ .inr (.toss id l))
    {sent y} {f : Said Γ × State₂ Γ → Said₂ Γ}
    (e : outer i x (t.st i) = (fun r => (f r, r.2)) <$> call (R := Steps.Ans Γ) (.inr (sent, y, t.st i))) :
    right ν C Qa Qs k (.step i run x) t = (lawWith (checkHost Qa Qs) (ahead i run y t.stand) t.2).bind fun z =>
      (lawWith (opR ν C Qa Qs i run (t.st i).1.2.2.pair sent y) (control k i run y (t.st i).1.2.1) (((t.st i).2, z.1), z.2)).map fun r =>
        let s : State₂ Γ := (((t.st i).1.1, r.1.2, (t.st i).1.2.2), r.2.1.1)
        (some (f (r.1.1, s), []), (t.log.add (.step i run x (f (r.1.1, s)) []), update t.st i s, r.2.1.2), r.2.2) := by
  simp only [right, under, standing]
  rw [if_pos h, e, serve_map, serve_call]
  simp only [bind_map_left, bind_assoc, lawWith_seq, PMF.map_bind, lawWith_under, PMF.bind_map]
  refine congrArg _ (funext fun z => ?_)
  simp only [Function.comp, lawWith_pure, PMF.pure_bind, PMF.pure_map]
  rfl
theorem check_step {i run x} {g : Game₁ Γ} (h : ¬ g.1.log.Corrupt i ∧ (model Γ Qa Qs).allows g.1.log i run x ∧
      (x.isLeft → ∀ t, ¬ g.1.log.Started i run t)) :
    checkHost Qa Qs (.step i run x) g =
      (lawWith (opG (g.1.state i).1 i) (control (g.1.state i).1 i run x (g.1.state i).2.1) ((g.1.state i).2.2, g.1.shared, g.2)).map
        fun r => (some (r.1.1, []), ⟨g.1.log.add (.step i run x r.1.1 []), update g.1.state i ((g.1.state i).1, r.1.2, r.2.1),
          r.2.2.1⟩, r.2.2.2) := by
  simp only [checkHost, under, Model.answer]
  rw [if_pos h, lawWith_sample_seq, show (scheme Γ).link g.1.log.Corrupt i = (scheme Γ).link (fun _ => False) i from
    funext fun y => by cases y <;> rfl]
  refine (congrArg _ (PMF.pure_bind ..)).trans ?_
  simp only [lawWith_seq, lawWith_under, lawWith_map, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp, lawWith_pure,
    PMF.pure_map]
  unfold opG callG PMF.map
  congr 1; funext a; simp only [Function.comp]; congr!
theorem check_oracle (y) (g : Game₁ Γ) : checkHost Qa Qs (.oracle y) g =
    ((envHost Γ) y g.2).map fun r => (r.1, g.1, r.2) := by
  simp only [checkHost, under, Model.answer]
  rw [lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem check_ideal {c x} {g : Game₁ Γ} (h : ∀ i ∈ c, g.1.log.Corrupt i) : checkHost Qa Qs (.ideal c x) g =
    (lawWith (envHost Γ) (check c x g.1.shared) g.2).map fun r => (some r.1.1, { g.1 with shared := r.1.2 }, r.2) := by
  simp only [checkHost, under, Model.answer]
  rw [if_pos h, lawWith_map, PMF.map_comp]; rfl

end Glaze.Game.Joined.Hybrid
