import Common.Hops.Proof.LawVia
import Rime.Mldsa87.Proof.EndFlipStep
open Common.Hop Rime.Constants Rime.Mldsa87.Stamped
noncomputable section
namespace Rime.Mldsa87.Ideal.Flipping
open Classical Finset Function Shared.Games Common
open Rime.Mldsa87.Box (head Named)
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn)

def after (m : Mode) (s : State ρ T) (d : Data ρ) (tk : Fin T) (mu : Dig) (i : Fin ρ.n) (v : View ρ) :
    X ρ T Cn ((Call.peek (ρ := ρ) tk mu i).Reply × State ρ T) := do
  let mark (r : Option Dig) := update s.used tk (update (s.used tk) i (some r))
  let p ← each ρ.K fun k => pick (read O m s.slots) ρ.filt (v.x k)
  let β ← cell (.coins (addr m d tk mu))
  let out (k : Fin ρ.K) : Prop := (p k).isSome ∧ d.All β k ∧ ∀ j ∈ d.a.H, mark (some mu) tk j = some (some mu)
  if m ≠ .first ∧ ∃ k, out k ∧ ¬ v.Lone k then pure (none, { s with lost := true }) else do
    let z ← sample (each ρ.K fun k => ((p k).filter fun _ => out k).elim (pure none) fun y =>
      (fun Z => some (modq Z.1 + scale y.c ((ρ.L : Fq)⁻¹ • modq d.a.e.1))) <$>
        if m = .planted then pure (((v.r k).bind (·.2)).getD 0) else d.law O k (v.u k) y.c)
    pure (some (some fun k => ((p k).isSome && heads ρ (β k i), z k)),
      { s with used := mark (some mu), given := ((List.finRange ρ.K).filter (out ·)).map v.x ++ s.given })
theorem answer_peek (m : Mode) (s : State ρ T) (tk : Fin T) (mu : Dig) (i : Fin ρ.n) (d : Data ρ) (h : s.slots tk = some d) :
    answer O m (.peek tk mu i) s = if ¬ s.lost ∧ d.a.fits ∧ i ∈ d.a.H ∧ s.used tk i = none then do
        if Named tk mu (← cell (.gm (head mu))) then do
          let v ← view O m d tk mu; let fail ← sample (each ρ.K fun _ => coin O.φ)
          if i = d.a.lead ∧ ∃ k, (v.r k).elim (fail k) (·.2.isNone) then
            pure (some none, { s with used := update s.used tk (update (s.used tk) i (some none)) })
          else after O m s d tk mu i v
        else pure (none, s)
      else pure (none, s) := by
  simp only [answer, h]
  rfl
variable (G G' : (z : Cell ρ T) → z.Ans Cn)
theorem after_congr (s : State ρ T) (d : Data ρ) (tk : Fin T) (mu : Dig) (i : Fin ρ.n) (v : View ρ)
    (hp : ∀ y, pk G' y = pk G y)
    (hout : ∀ k, ((pk G' (v.x k)).isSome = true ∧ d.All (G' (.coins (some d, tk, mu))) k ∧
        ∀ j ∈ d.a.H, update s.used tk (update (s.used tk) i (some (some mu))) tk j = some (some mu)) ↔
      ((pk G (v.x k)).isSome = true ∧ d.All (G (.coins (some d, tk, mu))) k ∧
        ∀ j ∈ d.a.H, update s.used tk (update (s.used tk) i (some (some mu))) tk j = some (some mu)))
    (hflag : ∀ k, ((pk G' (v.x k)).isSome && heads ρ (G' (.coins (some d, tk, mu)) k i)) =
      ((pk G (v.x k)).isSome && heads ρ (G (.coins (some d, tk, mu)) k i))) :
    fixed G' (after O .plain s d tk mu i v) = fixed G (after O .plain s d tk mu i v) := by
  have picks (H : (z : Cell ρ T) → z.Ans Cn) : fixed H (each ρ.K fun k => pick (read O .plain s.slots) ρ.filt (v.x k)) =
      .pure fun k => pk H (v.x k) := by
    rw [read_plain]
    exact (fixed_eval (g := H) (noDraw_each fun k => noDraw_pick _)).trans (by simp [pk])
  have coins (H : (z : Cell ρ T) → z.Ans Cn) : fixed H (cell (ρ := ρ) (T := T) (Cn := Cn) (.coins (addr .plain d tk mu))) =
      .pure (H (.coins (some d, tk, mu))) := by rw [addr_plain]; rfl
  simp only [after, fixed_bind, picks, coins, PMF.pure_bind, ne_eq, reduceCtorEq, not_false_eq_true, true_and, reduceIte]
  simp only [hout, hflag]
  by_cases c : ∃ k, ((pk G (v.x k)).isSome = true ∧ d.All (G (.coins (some d, tk, mu))) k ∧
      ∀ j ∈ d.a.H, update s.used tk (update (s.used tk) i (some (some mu))) tk j = some (some mu)) ∧ ¬ v.Lone k
  · simp only [c, if_true]
    rw [fixed_pure, fixed_pure]
  · simp only [c, if_false]
    rw [fixed_bind, fixed_bind]
    simp only [show ∀ (H : (z : Cell ρ T) → z.Ans Cn) (q : PMF (Fin ρ.K → Option (Vec 7 Fq))), fixed H (sample q : X ρ T Cn _) = q
      from fun H q => PMF.bind_pure q, fixed_pure]
    simp only [hp]
theorem fixed_answer_peek (s : State ρ T) (tk : Fin T) (mu : Dig) (i : Fin ρ.n) (d : Data ρ) (h : s.slots tk = some d) :
    fixed G (answer O .plain (.peek tk mu i) s) = if ¬ s.lost ∧ d.a.fits ∧ i ∈ d.a.H ∧ s.used tk i = none then
      (if Named tk mu (G (.gm (head mu))) then (each ρ.K fun _ => coin O.φ).bind fun fail =>
        if i = d.a.lead ∧ ∃ k, ((vw O G d tk mu).r k).elim (fail k) (·.2.isNone) then
          PMF.pure (some none, { s with used := update s.used tk (update (s.used tk) i (some none)) })
        else fixed G (after O .plain s d tk mu i (vw O G d tk mu))
      else PMF.pure (none, s))
    else PMF.pure (none, s) := by
  rw [answer_peek O .plain s tk mu i d h]
  split_ifs with gd nm
  · rw [fixed_bind, show fixed G (cell (ρ := ρ) (T := T) (Cn := Cn) (.gm (head mu))) = .pure (G (.gm (head mu))) from rfl,
      PMF.pure_bind, if_pos nm, fixed_bind, fixed_view, PMF.pure_bind, fixed_bind,
      show fixed G (sample (each ρ.K fun _ => coin O.φ) : X ρ T Cn _) = each ρ.K fun _ => coin O.φ from PMF.bind_pure _]
    refine congrArg _ (funext fun fail => ?_)
    split_ifs <;> rfl
  · rw [fixed_bind, show fixed G (cell (ρ := ρ) (T := T) (Cn := Cn) (.gm (head mu))) = .pure (G (.gm (head mu))) from rfl,
      PMF.pure_bind, if_neg nm]
    rfl
  · rfl
theorem after_support (s : State ρ T) (d : Data ρ) (tk : Fin T) (mu : Dig) (i : Fin ρ.n) (v : View ρ) (r)
    (hr : r ∈ (fixed G (after O .plain s d tk mu i v)).support) : r.2.lost ∨ r.2.used tk i = some (some mu) := by
  have picks : fixed G (each ρ.K fun k => pick (read O .plain s.slots) ρ.filt (v.x k)) = .pure fun k => pk G (v.x k) := by
    rw [read_plain]
    exact (fixed_eval (g := G) (noDraw_each fun k => noDraw_pick _)).trans (by simp [pk])
  simp only [after, fixed_bind, picks, PMF.pure_bind, ne_eq, reduceCtorEq, not_false_eq_true, true_and, reduceIte] at hr
  rw [show fixed G (cell (ρ := ρ) (T := T) (Cn := Cn) (.coins (addr .plain d tk mu))) = .pure (G (.coins (some d, tk, mu))) by
    rw [addr_plain]; rfl, PMF.pure_bind] at hr
  split_ifs at hr
  · left; rw [fixed_pure, PMF.mem_support_pure_iff] at hr; rw [hr]
  · right
    rw [fixed_bind, show ∀ q : PMF (Fin ρ.K → Option (Vec 7 Fq)), fixed G (sample q : X ρ T Cn _) = q from fun q => PMF.bind_pure q,
      PMF.mem_support_bind_iff] at hr
    obtain ⟨z, -, hr⟩ := hr
    rw [fixed_pure, PMF.mem_support_pure_iff] at hr
    rw [hr]; simp
end Rime.Mldsa87.Ideal.Flipping
