import Graupel.Turns.Keys.Proof.FormZero.Runs
import Graupel.Turns.Keys.Proof.Tokens.BarredRun
import Graupel.Turns.Keys.Proof.Tokens.Plan
import Graupel.Turns.Whole.Proof.Pass.Real
/-! # After key generation, Graupel with tokens: the real game as a run, the split, and the goal barred -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens.Upper
open Classical Function Common Common.Threshold Common.Hop Graupel.Proof.Hops.Tool
open Graupel.Proof.Text (via_twice map_twice map_then then_assoc lazy_of_fixed leaves_then leaves_via)
open Graupel.Turns.Whole (Answers Inside stepping hosting_via hosting_step)
open Graupel.Turns.Keys.FormZero
open Graupel.Tamper.Release (Test Opens)
open scoped ENNReal
attribute [local irreducible] Tamper.Short
section
variable {Aux Mark O D N N' α β σ τ Z : Type} {RO : O → Type} {S : Scheme (terms Aux Mark) O RO} (K : Dealt S D) (o : Origin)
  (C : Finset Party) {V : Z → Type} (ora : (z : O) → Prog Z V (RO z)) (u : σ) (host : Runs.Host S V σ) (note : Noting S N)
/-- The run up to its last step. -/
def reached (A : Player o S D α) : Prog Z V (α × Staged (Dealt.Held S σ N)) :=
  K.begun C ora u >>= fun y => (A y.1).serve (K.hosted o host note fun _ u => u) y.2
theorem run_reached (last : α → List N → Config S × σ → Prog Z V β) (lost A) : Runs.run K o C ora u host note last lost (fun _ u => u) A =
    reached K o C ora u host note A >>= fun r => Runs.closing lost last r.1 r.2 := (then_assoc ..).symm
/-- A run that reads images of the side state and of the record is the run on these images. -/
theorem run_onto {host' : Runs.Host S V τ} {note' : Noting S N'} (π : σ → τ) (ψ : List N → List N')
    (e : ∀ x s, host' x (s.1, π s.2) = (fun r => (r.1, r.2.1, π r.2.2)) <$> host x s) (start : ψ [] = [])
    (next : ∀ κ g x r l, ψ (note κ g x r ++ l) = note' κ g x r ++ ψ l) (last : α → List N' → Config S × τ → Prog Z V β) (lost A) :
    Runs.run K o C ora (π u) host' note' last lost (fun _ u => u) A =
      Runs.run K o C ora u host note (fun a l s => last a (ψ l) (s.1, π s.2)) lost (fun _ u => u) A := by
  refine Tamper.play_abs (fun s => (s.1, s.2.1, (s.2.2.1.1, s.2.2.1.2.1, π s.2.2.1.2.2), ψ s.2.2.2)) ?_ (fun x s => ?_) (fun a s => ?_) A
  · simp only [Dealt.begun, map_twice, start]
  · rcases x with (x | d) | c <;> simp only [staged] <;> split_ifs <;> try rfl
    simp only [Dealt.kept, e, map_twice, next]
  · obtain ⟨t, _ | b, s⟩ := s <;> rfl
variable {K C ora u host note}
theorem leaves_reached {J : Config S × σ → Prop} {P} (first : Leaves P (K.begun (N := N) C ora u)) (start : ∀ y, P y → J y.2.2.2.1.2)
    (step : ∀ x s, J s → Leaves (J ·.2) (host x s)) (fill : ∀ b s, J s → J (K.filled b s.1, s.2))
    (change : ∀ d κ s, J s → J (K.changed d κ s.1, s.2)) (A : Player o S D α) :
    Leaves (J ·.2.2.2.1.2) (reached K o C ora u host note A) := by
  refine leaves_bind first fun y h => Whole.leaves_serve (I := fun s : Staged (Dealt.Held S σ N) => J s.2.2.1.2) (fun x s j => ?_) _ _ (start y h)
  rcases x with (x | d) | c <;> simp only [staged] <;> split_ifs
  exacts [leaves_then (leaves_then (step x _ j) fun _ u => u) fun _ u => u, j, change _ _ _ j, j, fun _ => fill _ _ j, j]
end

/-! ## The real game -/
variable {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {E : Evaluator} (F : Whole.Primitives E) (Z : Whole.Sizes) (o : Origin)
  (C : Finset Party) (test : Test E) (win : Whole.Pass.Aim F Z α)
/-- The verdict of the goal. -/
def judge {σ : Type} (ora : (z : Whole.Oracle) → Prog Q R z.Ans) (a : α) (l : List Whole.Pass.Entry) (g : Whole.Conf F Z × σ) :
    Prog Q R Bool := (fun b => decide b) <$> (win l a g.1).via ora
/-- The run of the game with these answers to oracle calls and to the parties' calls. -/
def run (ora : (z : Whole.Oracle) → Prog Q R z.Ans) (answer : Answers E R) (A : Caller F Z o α) : Prog Q R Bool :=
  Runs.run (dealt F Z C) o C ora () (Whole.hosting F Z (fun z _ u => (·, u) <$> ora z) (stepping Z answer)) (noting F Z test)
    (judge F Z win ora) false (fun _ u => u) A
theorem judge_via {σ : Type} (f : (x : Q) → Prog Q' R' (R x)) (ora a l) (g : Whole.Conf F Z × σ) :
    (judge F Z win ora a l g).via f = judge F Z win (fun z => (ora z).via f) a l g := by simp only [judge, Hop.via_map, via_twice]
theorem run_via (f : (x : Q) → Prog Q' R' (R x)) (ora answer A) : (run F Z o C test win ora answer A).via f =
    run F Z o C test win (fun z => (ora z).via f) (fun p x => (answer p x).via f) A := by
  simp only [run, Runs.run_via, Hop.via_map, hosting_via, judge_via, stepping, via_twice]; rfl
theorem chance_run (A : Caller F Z o α) : chance F Z o C test win A =
    (lazy Whole.Oracle.dist (run F Z o C test win call (fun p => Whole.primitives F p.keys) A) (fun _ => none) true).toReal := by
  rw [chance, Runs.chance_eq, run]
  refine congrArg ENNReal.toReal (le_antisymm (lazy_of_fixed _ fun g => ?_) (lazy_of_fixed _ fun g => ?_))
  all_goals
    rw [Runs.fixed_run, Runs.fixed_run]
    refine avg_le_avg fun y _ => Runs.hosted_le o (Rel := Eq) (fun _ _ _ e => by rw [e]) ?_ (fun _ _ _ e => by rw [e])
      (fun _ _ _ _ e => by rw [e]) (fun _ _ _ _ e => by rw [e, judge, via_self]) rfl _ _ _ rfl
    rintro x ⟨c, _⟩ _ G G' rfl le
    rw [Whole.answer_eq, fixed_map]
    exact avg_le_avg fun y _ => le _ _ _ rfl

/-! ## The goal barred -/
theorem inside_step (no : Z.approvers = false) (x) (s : Whole.Conf F Z × Unit) (i : Inside F Z s.1.log) :
    Leaves (Inside F Z ·.2.1.log) (Whole.hosting F Z (fun z _ u => (·, u) <$> call z) (stepping Z fun p => Whole.primitives F p.keys) x s) := by
  obtain ⟨g, u⟩ := s
  rcases x with z | ⟨j, r, x⟩ | j | ⟨_, x⟩
  · exact leaves_map _ fun _ => i
  · rw [hosting_step]
    split_ifs
    swap; · exact i
    refine leaves_then (P := fun y => ∀ cmd S msg rid I view A masked gates, x = .inl cmd →
      Crew.asked cmd = some (S, msg, rid, I) → y.1.1 = .openers view A masked gates → S ⊆ A) ?_
      fun y k c run cmd S msg rid I view A masked gates a m => ?_
    swap
    · rcases List.mem_cons.1 m with e | m
      · injection e with _ _ e₁ e₂; exact k _ _ _ _ _ _ _ _ _ e₁.symm a e₂.symm
      · exact i _ _ _ _ _ _ _ _ _ _ _ a m
    cases e : Whole.input Z (g.state j : Whole.State E).secrets x with
    | none => exact nofun
    | some y =>
      refine leaves_then (leaves_via (Whole.leaves_step Z (g.state j) r y) _) fun v k => ?_
      rintro cmd S msg rid I view A masked gates rfl a o
      obtain rfl := Whole.input_opening Z a e
      cases k <;> cases o
      next e' _ opens => cases e'; exact opens.2.1.resolve_left (by simp [no])
  · exact i
  · exact x.elim
theorem never_barred (no : Z.approvers = false) (A : Caller F Z o α) :
    Leaves (· = false) (run F Z o C test (barred F Z) call (fun p => Whole.primitives F p.keys) A) := by
  rw [run, run_reached]
  refine leaves_bind (leaves_reached o (J := (Inside F Z ·.1.log)) (Barred.leaves_begun _ _) ?_ (inside_step F Z no)
    (fun _ _ => id) (fun _ _ _ => id) A) ?_
  · rintro _ ⟨κ, g, h, e⟩ _ _ _ _ _ _ _ _ _ _ _ _ m
    rw [e, h.1] at m
    obtain ⟨_, -, e⟩ := List.mem_map.1 m; cases e
  rintro ⟨a, t, _ | b, s⟩ i
  · rfl
  refine leaves_then (P := (· = false)) (leaves_then (P := Not) (leaves_via (leaves_bind (leaves_true _) fun μ _ => ?_) _)
    fun _ h => decide_eq_false h) fun _ h => by simp [h]
  rintro ⟨c, run, cmd, S, msg, rid, I, view, D, masked, gates, o, x, earlier, a, m, -, j, js, -⟩
  exact (Finset.mem_sdiff.1 js).2 (i _ _ _ _ _ _ _ _ _ _ _ a m (Finset.mem_sdiff.1 js).1)
end Upper
open Classical Common Common.Hop Graupel.Proof.Hops.Tool Upper
theorem split : Split := fun _ F Z o C A _ _ => by
  beta_reduce
  rw [forge, chance_run, chance_run, chance_run, add_comm, ← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩) ?_
  refine (lazy_le Whole.Oracle.dist _ _ _ 1 0 fun g => ?_).trans_eq (by rw [one_mul, add_zero])
  simp only [run, run_reached, FormZero.Runs.closing, fixed_bind, bind_true, one_mul, add_zero, ← Hyb.avg_add, fixed_ended, worth]
  refine avg_le_avg fun r _ => ?_
  split_ifs
  swap; · exact zero_le
  simp only [judge, via_self]
  rw [Whole.fixed_decide, Whole.fixed_decide, Whole.fixed_decide]
  simp only [barred, Whole.Pass.clean, seq_eq_bind_map, Proof.Text.map_then, fixed_bind, fixed_map, Hyb.avg_bind', avg_map]
  rw [← avg_const (fixed g (Whole.Pass.goal F Z ..)) (avg (fixed g (Whole.barred F Z ..)) _), ← Hyb.avg_add]
  refine avg_le_avg fun a _ => ?_
  rw [← Hyb.avg_add, ← avg_const (fixed g (Whole.barred F Z ..)) (indB _)]
  refine avg_le_avg fun b _ => ?_
  by_cases h : a <;> by_cases hb : b <;> simp [indB, h, hb]
theorem Barred.unread : Barred.Unread := fun _ F Z o C _ A test => by
  refine ⟨?_, fun no => ?_⟩
  · have e (t) := run_onto (dealt F Z C) o C call () (Whole.hosting F Z (fun z _ u => (·, u) <$> call z)
      (Whole.stepping Z fun p => Whole.primitives F p.keys)) (noting F Z t) (note' := fun _ _ _ _ => []) id (fun _ => [])
      (fun _ _ => (id_map _).symm) rfl (fun _ _ _ _ _ => rfl) (judge F Z (barred F Z) call) false A
    rw [chance_run, chance_run]
    exact congrArg (fun p => (lazy _ p _ true).toReal) ((e test).symm.trans (e _))
  · rw [chance_run]
    refine (congrArg ENNReal.toReal (le_antisymm ?_ zero_le)).trans ENNReal.toReal_zero
    simpa [lazy_pure] using lazy_le Whole.Oracle.dist _ (pure false) (pure false) 0 0 fun g => le_of_eq_of_le
      ((PMF.apply_eq_zero_iff _ _).2 fun m => nomatch Crew.mem_fixed (never_barred F Z o C test no A) g _ m) zero_le
end Graupel.Turns.Keys.WithTokens
