import Graupel.Adaptive.Keygen.Proof.Plan
import Graupel.Keygen.Whole.Proof.IdealRun.Plant
import Graupel.Adaptive.Keys.Proof.HiddenNames
/-! # The game with one party: planted streams, and the calls of the reduction under the ideal game -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Bridge
open Classical Finset Function Common Common.Threshold
open Common.Hop (leaves_bind leaves_true)
open Graupel.Keygen.Whole (Public Stream)
open Graupel.Keygen.Whole.Bridge (ro_update alone put)
open Graupel.Release (Entry)

/-! ## Planted streams -/
variable (P : Public)
/-- The table with the three answers on the last three coins. -/
def sow (t : Answers) : Answers :=
  update (update (update t (.inr (.projection (P.coin 1))) (some P.bits)) (.inr (.claims (P.coin 2))) (some P.weights))
    (.inr (.forms (P.coin 3))) (some P.factors)
/-- The three answers are given with no call. -/
def plant : (z : Ask) → Code z.Ans
  | .inl z => call (Sum.inl z)
  | .inr (.projection ω) => if ω = P.coin 1 then pure P.bits else call (Sum.inr (Stream.projection ω))
  | .inr (.claims ω) => if ω = P.coin 2 then pure P.weights else call (Sum.inr (Stream.claims ω))
  | .inr (.forms ω) => if ω = P.coin 3 then pure P.factors else call (Sum.inr (Stream.forms ω))
theorem ro_sow {z : Ask} (h1 : z ≠ .inr (.projection (P.coin 1))) (h2 : z ≠ .inr (.claims (P.coin 2)))
    (h3 : z ≠ .inr (.forms (P.coin 3))) (t : Answers) : (ro dist z t).map (fun r => (r.1, sow P r.2)) = ro dist z (sow P t) := by
  rw [sow, ← ro_update dist h3, ← ro_update dist h2, ← ro_update dist h1, PMF.map_comp, PMF.map_comp]; rfl
theorem plant_sow (z : Ask) (t : Answers) :
    (lawWith (ro dist) (plant P z) t).map (fun r => (r.1, sow P r.2)) = ro dist z (sow P t) := by
  rcases z with z | ω | ω | ω
  · rw [plant, lawWith_call]; exact ro_sow P (z := .inl z) nofun nofun nofun t
  all_goals
    rw [plant]
    split_ifs with h
    · subst h; rw [lawWith_pure, PMF.pure_map]; exact (ro_some dist (by simp [sow])).symm
    · rw [lawWith_call]; exact ro_sow P (by simp [h]) (by simp [h]) (by simp [h]) t
theorem law_sow {α : Type} (p : Code α) (t : Answers) :
    (lawWith (ro dist) (p.via (plant P)) t).map (fun r => (r.1, sow P r.2)) = lawWith (ro dist) p (sow P t) := by
  rw [lawWith_via]; exact lawWith_abs (sow P) (plant_sow P) p t
theorem plant_onQuery {α : Type} (p : Prog Query Query.Ans α) : (onQuery p).via (plant P) = onQuery p := by
  rw [onQuery, via_via]; exact congrArg (Prog.via · p) (funext fun x => via_call _ _)
/-- Two programs that read one program, on the table with the three answers and with the answers given at once. -/
theorem coupled_code {α β γ : Type} {Rel : β × Answers → γ × Answers → Prop} (p : Code α) (f : α → β) (g : α → γ) (t : Answers)
    (h : ∀ a t', (a, sow P t') ∈ (lawWith (ro dist) p (sow P t)).support → Rel (f a, sow P t') (g a, t')) :
    Coupled Rel 1 0 (lawWith (ro dist) (f <$> p) (sow P t)) (lawWith (ro dist) (g <$> p.via (plant P)) t) := by
  refine .of_joint ((lawWith (ro dist) (p.via (plant P)) t).map fun r => ((f r.1, sow P r.2), (g r.1, r.2))) ?_ ?_ fun c hc => ?_
  · rw [lawWith_map, ← law_sow, PMF.map_comp, PMF.map_comp]; rfl
  · rw [lawWith_map, PMF.map_comp]; rfl
  · obtain ⟨r, hr, rfl⟩ := (PMF.mem_support_map_iff ..).1 hc
    exact h r.1 r.2 (law_sow P p t ▸ (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)

/-! ## A step of signing keeps the secrets -/
section
variable {Q Q' α σ : Type} {R : Q → Type} {R' : Q' → Type} {I : α → Prop} {p : Prog Q R α}
theorem leaves_via (l : Leaves I p) (r : (x : Q) → Prog Q' R' (R x)) : Leaves I (p.via r) := by
  induction p with
  | ret a => exact l
  | draw q k ih => exact fun b => ih b (l b)
  | ask x k ih => exact leaves_bind (leaves_true (r x)) fun v _ => ih v (l v)
theorem leaves_serve (l : Leaves I p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) : Leaves (fun r => I r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact l
  | draw q k ih => exact fun b => ih b (l b) s
  | ask x k ih => exact leaves_bind (leaves_true (h x s)) fun v _ => ih v.1 (l v.1) v.2
end
variable (T N : ℕ) {E : Evaluator} (F : Primitives E)
theorem alone_secrets (i run x w) (s : State E × List (State E)) (z) :
    Leaves (fun o => ∀ y ∈ o, (y.1.2 : State E × List (State E)).1.secrets = s.1.secrets) (alone (model F T N) i run x w s z) := by
  unfold alone
  split_ifs
  · refine leaves_bind (leaves_true _) fun c _ => leaves_bind
      (leaves_serve (I := fun y : _ × State E × List (State E) => y.2.1.secrets = s.1.secrets) ?_ _ _) fun y hy _ e => ?_
    swap
    · cases e; exact hy
    refine leaves_via ?_ _
    cases input s.1.secrets x
    · rfl
    · exact leaves_bind (leaves_via (After.Hidden.Names.secrets ..) _) fun _ e => e
  · nofun

/-! ## The calls of the reduction -/
theorem onQuery_map {α β : Type} (f : α → β) (p : Prog Query Query.Ans α) : onQuery (f <$> p) = f <$> onQuery p := via_map ..
theorem below_oracle (z : Query) (u : After.Play F T N) :
    below T N F (.inl (.inl (.inl (.oracle z)))) u = (·, u) <$> (call (Sum.inl z) : Code _) := by
  obtain ⟨a, b, k, g, l⟩ := u
  cases b <;> rfl
theorem below_relay (z : Ask) (u : After.Play F T N) : (relay T N F P z).serve (below T N F) u = (·, u) <$> plant P z := by
  rcases z with z | ω | ω | ω
  · rw [relay, pass, serve_call, below_oracle]; rfl
  all_goals
    rw [relay, plant]
    split_ifs
    · rfl
    · rw [serve_call]; rfl
theorem below_via {α : Type} (p : Code α) (u : After.Play F T N) :
    (p.via (relay T N F P)).serve (below T N F) u = (·, u) <$> p.via (plant P) := by
  rw [serve_via, ← serve_still]
  exact congrArg (Prog.serve · p u) (funext₂ (below_relay P T N F))
theorem below_change (d : Tamper.Change) (k : Keys) (g : Config (scheme F T N)) (l : List Entry) :
    below T N F (.inl (.inl (.inr d))) ⟨true, false, k, g, l⟩ = pure ((), ⟨true, true, d.moved k, After.changed F T N d k g, l⟩) := rfl
theorem below_late (x : Move (scheme F T N)) (k : Keys) (g : Config (scheme F T N)) (l : List Entry) :
    below T N F (.inl (.inl (.inl x))) ⟨true, true, k, g, l⟩ =
      (fun r => (r.1, ⟨true, true, k, r.2, After.entries F T N Tamper.Release.Answered k g x r.1 ++ l⟩)) <$>
        onQuery ((model F T N).answer x g) := onQuery_map ..
theorem below_early (x : Move (scheme F T N)) (k : Keys) (g : Config (scheme F T N)) (l : List Entry) :
    below T N F (.inl (.inl (.inl x))) ⟨true, false, k, g, l⟩ =
      (fun r => (r.1, ⟨true, false, k, r.2, l⟩)) <$> onQuery (After.early F T N x g) := onQuery_map ..
end Graupel.Adaptive.Keygen.Bridge
