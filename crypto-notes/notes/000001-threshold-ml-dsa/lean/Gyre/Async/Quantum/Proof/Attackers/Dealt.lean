import Gyre.Async.Quantum.Proof.Attackers.DealtSize
import Gyre.Async.Quantum.Proof.Attackers.DealtStep
import Gyre.Async.Quantum.Statement.Solvers
open Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Quantum.Ideal
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Digests Gyre.Async.Basic Classical
variable {L : Type} [Field L] [Algebra Fq L] (p : Game.Setup L)
def entryOf (x : Proc ℕ (V L)) : Fact ℕ (V L) → Option (Dealing L)
  | .dealt s ks H => some (s, H.b, positionOf x s, ks) | _ => none
def dealings (xs : List (Proc ℕ (V L))) : List (Dealing L) := xs.flatMap fun x => x.mem.filterMap (entryOf x)
theorem length_dealings (xs : List (Proc ℕ (V L))) : (dealings xs).length = count xs := by
  simp only [dealings, count, List.length_flatMap, List.length_filterMap_eq_countP]
  refine congrArg _ (List.map_congr_left fun x _ => List.countP_congr fun y _ => ?_)
  cases y <;> rfl
theorem behindIn_dealings (xs : List (Proc ℕ (V L))) : behindIn p (dealings xs) = behind p xs := by
  funext lf
  unfold behindIn behind partOf dealings
  congr 2
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.findSome?_append, List.findSome?_cons, ih]
    have e : (x.mem.filterMap (entryOf x)).findSome? (fun d : Dealing L => if (d.1, d.2.1, d.2.2.1) = (lf.sid, lf.b, lf.i) then
        some (nodes.interp (List.range (lf.sid.f + 1)) ((Ctx.keyOf d.2.2.2 lf.l).getD · 0) lf.h) else none) =
        ((x.dealtKeys lf.sid lf.b).filter fun _ => positionOf x lf.sid = lf.i).map fun ks =>
          nodes.interp (List.range (lf.sid.f + 1)) ((Ctx.keyOf ks lf.l).getD · 0) lf.h := by
      unfold Proc.dealtKeys Proc.dealtAt
      generalize x.mem = l
      induction l with
      | nil => rfl
      | cons y l ih =>
        cases y
        case dealt s ks H =>
          simp only [List.filterMap_cons, entryOf, List.findSome?_cons, Prod.mk.injEq]
          by_cases h : s = lf.sid ∧ H.b = lf.b
          · obtain ⟨rfl, h⟩ := h
            by_cases k : positionOf x lf.sid = lf.i
            · simp [h, k]
            · have no (o : Option (List (List (V L)))) : o.filter (fun _ => decide (positionOf x lf.sid = lf.i)) = none := by
                cases o <;> simp [k]
              rw [no] at ih ⊢
              simpa only [k, and_false, if_false, Prod.mk.injEq] using ih
          · have : ¬ (s = lf.sid ∧ H.b = lf.b ∧ positionOf x s = lf.i) := fun k => h ⟨k.1, k.2.1⟩
            simpa only [h, this, if_false, Prod.mk.injEq] using ih
        all_goals exact ih
    rw [e]
    cases Option.map _ _ <;> rfl
theorem play_loc {u H τ τ' υ π m pid b} {σ σ' : State ℕ (V L)} (h : p.play u H τ τ' υ π m (.loc pid b) σ = some σ') :
    count σ'.procs ≤ count σ.procs + 1 := by
  obtain ⟨x, hx, h₁⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨r, h₂, e⟩ := Option.map_eq_some_iff.1 h₁
  exact e ▸ count_add hx (act_dealt h₂)
theorem move_count {u H τ τ' υ ς π m a} {σ σ' : State ℕ (V L)} (h : p.move τ ς (p.play u H τ τ' υ π m) a σ = some σ') :
    count σ'.procs ≤ count σ.procs + 1 := by
  obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.1 (filter_some h)
  cases b
  case loc pid b => exact play_loc p h
  all_goals (unfold Setup.play at h; exact step_count h)
theorem count_hide (σ : State ℕ (V L)) : count (p.hide σ).procs = count σ.procs := by
  simp only [count, Setup.hide, Setup.blank₂, blank, List.map_map]
  refine congrArg _ (List.map_congr_left fun x _ => ?_)
  simp only [Function.comp, List.map_map, List.countP_map]
  refine List.countP_congr fun y _ => ?_
  cases y <;> rfl
theorem small_loc {u H τ τ' υ π m pid b} {σ σ' : State ℕ (V L)} (h : p.play u H τ τ' υ π m (.loc pid b) σ = some σ')
    (hσ : AllSmall σ.procs) : AllSmall σ'.procs := by
  obtain ⟨x, hx, h₁⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨r, h₂, e⟩ := Option.map_eq_some_iff.1 h₁
  refine e ▸ small_add hσ hx (act_small h₂ ?_ ?_ (small_running hσ hx)) <;> split <;> rfl
theorem move_small {u H τ τ' υ ς π m a} {σ σ' : State ℕ (V L)} (h : p.move τ ς (p.play u H τ τ' υ π m) a σ = some σ')
    (hσ : AllSmall σ.procs) : AllSmall σ'.procs := by
  obtain ⟨b, -, h⟩ := Option.bind_eq_some_iff.1 (filter_some h)
  cases b
  case loc pid b => exact small_loc p h hσ
  all_goals (unfold Setup.play at h; exact step_small h hσ)
theorem small_hide {σ : State ℕ (V L)} (h : AllSmall σ.procs) : AllSmall (p.hide σ).procs := by
  simp only [AllSmall, Setup.hide, Setup.blank₂, blank, List.map_map, List.forall_mem_map, Function.comp]
  intro x hx y hy
  have := h x hx y hy
  cases y <;> exact this
theorem small_dealings {xs : List (Proc ℕ (V L))} (h : AllSmall xs) :
    ∀ d ∈ dealings xs, d.2.2.2.length ≤ 128 ∧ ∀ k ∈ d.2.2.2, k.length ≤ 128 := by
  intro d hd
  obtain ⟨x, hx, hd⟩ := List.mem_flatMap.1 hd
  obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 hd
  have := h x hx y hy
  cases y <;> cases e
  exact this
end Gyre.Async.Quantum.Ideal
