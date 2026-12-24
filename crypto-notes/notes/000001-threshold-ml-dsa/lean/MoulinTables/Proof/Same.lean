import MoulinTables.Proof.Fresh
import Common.Tools.Law

/-! # The simulator for three rounds is that of the statement -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Chal bits)
open scoped ENNReal
variable {p : Profile}

namespace Same
theorem fixed_each_call {Z W β : Type} (g : Z → W) (f : W → β) {n : ℕ} (z : Fin n → Z) :
    fixed (V := fun _ => W) g (each n fun j => f <$> call (z j)) = .pure fun j => f (g (z j)) := by
  induction n with
  | zero => exact congrArg PMF.pure (funext fun j => j.elim0)
  | succ n ih =>
    simp only [each, fixed_bind, fixed_map, fixed_call, PMF.pure_map, PMF.pure_bind, ih, fixed_pure]
    exact congrArg PMF.pure (funext fun j => by cases j using Fin.cases <;> rfl)
def tuple (π : Plan) : Name × Chal × Fp × Bool := (π.attempt, π.chal, π.mask, π.pass)
/-- The state of the statement's simulator, as that of the simulator for any form. -/
def abs (s : Sim p) : Blind (three p.seeds) p := ⟨s.covers, s.faces, s.ahead, fun κ => (s.plans κ).map tuple, s.shifts⟩
theorem walk_eq (A : Mat) (l : Listing p) (κ : Toss) (xs : List Position) (i : ℕ) (live : Bool) (s : Sim p) :
    (walk A l κ xs i live s).map (fun w => (w.1.take xs.length, abs w.2)) = blindWalk A l κ xs i live (abs s) := by
  induction xs generalizing i live s with
  | nil => exact PMF.pure_map ..
  | cons x xs ih =>
    simp only [walk, blindWalk, bind, pure, PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    have tail (o D b) : ((walk A l κ xs (i + 1) ((live && (s.ahead x.attempt).chal.isSome) && !b) { s with
        shifts := r.2, plans := if (live && (s.ahead x.attempt).chal.isSome) = true then
          update s.plans x.kit (some ⟨x.attempt, (s.ahead x.attempt).chal.getD 0, D, b⟩) else s.plans }).bind fun w =>
        (PMF.pure ((l.msg, List.ofFn fun j => (p.candidate A x.commit r.1 j, o j)) :: w.1, w.2)).map
          fun w : Writes × Sim p => (w.1.take (x :: xs).length, abs w.2)) =
        (blindWalk A l κ xs (i + 1) ((live && (s.ahead x.attempt).chal.isSome) && !b) { abs s with
          shifts := r.2, plans := if (live && (s.ahead x.attempt).chal.isSome) = true then
            update (abs s).plans x.kit (some (x.attempt, (s.ahead x.attempt).chal.getD 0, D, b)) else (abs s).plans }).bind fun w =>
          PMF.pure (opened A l x r.1 o :: w.1, w.2) := by
      have e : ({ abs s with
          shifts := r.2, plans := if (live && (s.ahead x.attempt).chal.isSome) = true then
            update (abs s).plans x.kit (some (x.attempt, (s.ahead x.attempt).chal.getD 0, D, b)) else (abs s).plans } : Blind (three p.seeds) p) =
          abs { s with
            shifts := r.2, plans := if (live && (s.ahead x.attempt).chal.isSome) = true then
              update s.plans x.kit (some ⟨x.attempt, (s.ahead x.attempt).chal.getD 0, D, b⟩) else s.plans } := by
        simp only [abs]
        congr 1
        split_ifs
        · funext k; by_cases h : k = x.kit
          · subst h; simp [tuple]
          · simp [update_of_ne h]
        · rfl
      rw [e, ← ih, PMF.bind_map]
      exact congrArg _ (funext fun w => PMF.pure_map ..)
    cases live
    · simp only [Bool.false_eq_true, if_false, PMF.map_bind] at tail ⊢
      exact congrArg _ (funext fun o => congrArg _ (funext fun D => congrArg _ (funext fun b => tail o D b)))
    · simp only [if_true, PMF.map_bind] at tail ⊢
      exact congrArg _ (funext fun o => congrArg _ (funext fun D => congrArg _ (funext fun b => tail o D b)))
theorem walk_length (A : Mat) (l : Listing p) (κ : Toss) (xs : List Position) (i : ℕ) (live : Bool) (s : Sim p) :
    ∀ w ∈ (walk A l κ xs i live s).support, w.1.length = xs.length := by
  induction xs generalizing i live s with
  | nil => intro w hw; rw [(PMF.mem_support_pure_iff ..).1 hw]; rfl
  | cons x xs ih =>
    intro w hw
    cases live <;> simp only [walk, bind, pure, Bool.false_eq_true, if_false, if_true, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hw <;>
    · obtain ⟨_, -, _, -, _, -, _, -, v, hv, rfl⟩ := hw
      exact congrArg (· + 1) (ih _ _ _ v hv)
theorem response_eq (s : Split p) (C : Finset p.Party) (a : Name) : s.response C a = (s.moves C a).response .three := by
  simp only [Split.response, Moves.response, Split.moves, add_assoc]
theorem step_eq (ball : Seed → Out) (k : Public) (x : Ask p) (s : Sim p) :
    (fixed ball (simulate k x s)).map (fun r => (r.1, abs r.2)) = through (blind ball k) x (abs s) := by
  cases x with
  | key | coin => simp only [simulate, through, blind, Ask.use, fixed_pure, Fresh.pure_eq, PMF.monad_map_eq_map, PMF.pure_map, Ask.down]
  | verdict a κ c D =>
    simp only [simulate, through, blind, Ask.use, fixed_pure, Fresh.pure_eq, PMF.monad_map_eq_map, PMF.pure_map, abs, Ask.down]
    cases s.plans κ <;> rfl
  | nonce a v | kit a v | plus κ l i =>
    simp only [simulate, through, blind, Ask.use, fixed_map, fixed_sample, PMF.monad_map_eq_map, PMF.map_comp]; rfl
  | mask a κ c =>
    simp only [simulate, through, blind, Ask.use, fixed_map, fixed_sample, PMF.monad_map_eq_map, PMF.map_comp]
    refine congrArg (PMF.map · (unif Fp)) (funext fun D => ?_)
    simp only [abs, Ask.down, comp]
    cases s.plans κ <;> rfl
  | commit a C v =>
    simp only [simulate, through, blind, Ask.use, fixed_bind, fixed_sample, fixed_each_call, fixed_pure, PMF.pure_bind, response_eq,
      Fresh.pure_eq, Fresh.seq_eq, PMF.monad_map_eq_map, PMF.map_bind, PMF.pure_map]
    rfl
  | complete l =>
    simp only [simulate, through, blind, Ask.use, fixed_bind, fixed_sample, fixed_pure, Fresh.seq_eq, PMF.monad_map_eq_map, PMF.map_bind,
      PMF.pure_map, ← walk_eq, PMF.map_comp]
    refine congrArg _ (funext fun κ => bind_congr_support _ fun w hw => ?_)
    have := walk_length _ _ _ _ _ _ _ w hw
    simp only [comp, Ask.down]
    rw [List.take_of_length_le this.le, List.take_of_length_le (this.trans_le (List.length_take_le ..))]
end Same

theorem stepSame : StepSame := by
  intro p ball k D
  have e := lawWith_abs (h := fun x s => fixed ball (simulate k x s)) Same.abs (Same.step_eq (p := p) ball k) D {}
  simp only [Run.odds]
  rw [show (through (blind ball k) : (x : Ask p) → _) = through (blind ball k) from rfl, show ({} : Blind (three p.seeds) p) = Same.abs {} from rfl,
    ← e, PMF.toOuterMeasure_map_apply]
  rfl

end MoulinTables
