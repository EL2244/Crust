import Ogive.Proof.Core.EarlyList
import Common.Tools.Prog
/-! # The kernel from states that hold nonces to states that hold plans -/
noncomputable section
namespace Ogive.Core.Early
open Classical Function Common Common.Hop
open Finset hiding image
open scoped ENNReal
variable {ρ : Row} {M : Model ρ} (Λ : Laws M) (w : Start) (G : Bytes → Out)

def shownOf (k : M.Kind) (y : Fin 3 → Pair) (i : Fin 3) : ρ.Value := if i ∈ M.hidden k then ρ.value (image w.a.2 (y i)) else 0
/-- What is left of a plan once the nonces y and the sum v are fixed. -/
def late (r : M.Rest) (k : M.Kind) (x : M.Known) (y : Fin 3 → Pair) (v : Vec 6 Fq) : PMF (Plan M) := do
  let u ← M.shift; let o ← unif (Fin 8 → Out)
  let p := u.bind fun u => pickAt (ρ := ρ) M.f w.g (vector w.a.2 w.s r) (Sim.cellsAt (ρ := ρ) w.a.2 v u) o
  let b ← p.elim (pure false) fun p => Λ.verdict w.a.2 r w.s k x p.c y
  pure ⟨shownOf w k y, v, u, o, p, if b then p.map fun p => (∑ i, y i).1 + scale p.c w.s.1 else none⟩
def lift (key : Option M.Rest) : M.Kind × M.Known × Stage → PMF (M.Kind × M.Known × Sim.Stage M)
  | (k, x, .tossed) => .pure (k, x, .tossed)
  | (k, x, .complete y v) => key.elim (.pure (k, x, .placed none)) fun r => (late Λ w r k x y v).map fun p => (k, x, .planned p)
  | (k, x, .passed z) => .pure (k, x, .placed (some z))
  | (k, x, .done) => .pure (k, x, .placed none)
def mk (s : State M × Cover) (l : List (M.Kind × M.Known × Sim.Stage M)) : Sim.State M :=
  ⟨s.1.key.map fun r => (r, image w.a.2 w.s), l, s.1.placed, s.2, false⟩
def kernel (s : State M × Cover) : PMF (Sim.State M) := (draws (lift Λ w s.1.key) s.1.attempts).map (mk w s)
def Inv (s : State M × Cover) : Prop := s.1.key = none → s.1.attempts = []
/-- The host that takes its plans from realPlan. -/
abbrev plans : (c : Call M) → Sim.State M → P (c.Reply × Sim.State M) :=
  Sim.answerBy w.a.2 (base w.g) (fun _ => image w.a.2 w.s) fun r k x off => some <$> sample (realPlan Λ w.a.2 w.g r w.s k x off)
/-- One call under the kernel. -/
def Step (c : Call M) (s : State M × Cover) : Prop := ∀ F : c.Reply × Sim.State M → ℝ≥0∞,
  (mean (fixed G (freshAnswer Λ w c s)) fun y => mean (kernel Λ w y.2) fun t => F (y.1, t)) =
    mean (draws (lift Λ w s.1.key) s.1.attempts) fun l => mean (fixed G (plans Λ w c (mk w s l))) F
variable {Λ w G}
theorem step_still {c : Call M} {s : State M × Cover} (a : c.Reply) (h : freshAnswer Λ w c s = pure (a, s))
    (h' : ∀ l ∈ (draws (lift Λ w s.1.key) s.1.attempts).support, plans Λ w c (mk w s l) = pure (a, mk w s l)) : Step Λ w G c s := fun F => by
  rw [h, fixed_pure, mean_pure, kernel, mean_map]
  exact mean_congr _ fun l hl => by rw [h' l hl, fixed_pure, mean_pure]
theorem step_hash (y : Bytes) (s : State M × Cover) : Step Λ w G (.hash y) s := fun F => by
  have e (l) : plans Λ w (.hash y) (mk w s l) = (·, mk w s l) <$> look w.g s.2 y := rfl
  simp only [e, freshAnswer, fixed_map, mean_map, kernel]
  exact mean_comm ..
theorem step_deal (r : M.Rest) (s : State M × Cover) (hs : Inv s) : Step Λ w G (.deal r) s := by
  obtain ⟨⟨key, l, pl⟩, T⟩ := s
  cases key with
  | some r' => exact step_still none rfl fun _ _ => rfl
  | none =>
    obtain rfl : l = [] := hs rfl
    intro F
    have e : freshAnswer Λ w (.deal r) (⟨none, [], pl⟩, T) = pure (some (image w.a.2 w.s), ⟨some r, [], pl⟩, T) := rfl
    have e' : plans Λ w (.deal r) (mk w (⟨none, [], pl⟩, T) []) = pure (some (image w.a.2 w.s), mk w (⟨some r, [], pl⟩, T) []) := rfl
    simp only [e, e', fixed_pure, mean_pure, kernel, mean_map, draws]
theorem step_toss (k : M.Kind) (s : State M × Cover) : Step Λ w G (.toss k) s := by
  obtain ⟨⟨key, l, pl⟩, T⟩ := s
  have e (t) (ht : t ∈ (draws (lift Λ w key) l).support) : plans Λ w (.toss k) (mk w (⟨key, l, pl⟩, T) t) =
      if key.isSome ∧ l.length < M.cap then (fun x => (some x, mk w (⟨key, l, pl⟩, T) (t ++ [(k, x, .tossed)]))) <$> sample M.known
      else pure (none, mk w (⟨key, l, pl⟩, T) t) := by
    simp only [plans, Sim.answerBy, Sim.answer, mk, Option.isSome_map, (draws_at _ ht).1]
  by_cases h : key.isSome ∧ l.length < M.cap
  · intro F
    refine Eq.trans ?_ (mean_congr _ fun t ht => by rw [e t ht, if_pos h]).symm
    simp only [freshAnswer, answer, if_pos h, Common.via_map, Common.via_sample, fixed_map, fixed_sample', mean_map, kernel, draws_append,
      lift, mean_pure]
    exact mean_comm ..
  · exact step_still none (by simp only [freshAnswer, answer, if_neg h]; rfl) fun t ht => by rw [e t ht, if_neg h]
theorem at_none {key : Option M.Rest} {l : List (M.Kind × M.Known × Stage)} {t} (ht : t ∈ (draws (lift Λ w key) l).support) {j : ℕ}
    (h : l[j]? = none) : t[j]? = none := by
  rw [List.getElem?_eq_none_iff] at h ⊢; rwa [(draws_at _ ht).1]
theorem step_release (j : ℕ) (s : State M × Cover) : Step Λ w G (.release j) s := by
  obtain ⟨⟨key, l, pl⟩, T⟩ := s
  refine step_still (match l[j]? with | some (_, _, .passed z) => some z | _ => none) rfl fun t ht => ?_
  suffices (match t[j]? with | some (_, _, .placed z) => z | _ => none) =
      (match l[j]? with | some (_, _, .passed z) => some z | _ => none : Option (Vec 5 ℤ)) from congrArg (fun z => pure (z, _)) this
  rcases h : l[j]? with _ | ⟨k, x, st⟩
  · rw [at_none ht h]
  obtain ⟨b, hb, e⟩ := (draws_at _ ht).2 j _ h
  rw [e]
  rcases st with _ | ⟨y, v⟩ | z | _
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; rfl
  · cases key with
    | none => obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; rfl
    | some r => obtain ⟨p, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hb; rfl
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; rfl
  · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; rfl
end Ogive.Core.Early
