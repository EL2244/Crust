import Common.Hops.Proof.LawVia
import Rime.Mldsa87.Proof.EndFlipStep
import Shared.Games.Base.MeanRime
open Common.Hop Rime.Constants
noncomputable section
namespace Rime.Mldsa87.Ideal.Flipping
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Mldsa87.Box (head Named)
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn) (g : (z : Cell ρ T) → z.Ans Cn)

abbrev mark (s : State ρ T) (tk : Fin T) (i : Fin ρ.n) (r : Option Dig) : Fin T → Fin ρ.n → Option (Option Dig) :=
  update s.used tk (update (s.used tk) i (some r))
abbrev Out (s : State ρ T) (d : Data ρ) (tk : Fin T) (mu : Dig) (i : Fin ρ.n) (β : Fin ρ.K → Fin ρ.n → Fin (2 ^ 128))
    (k : Fin ρ.K) : Prop :=
  (pk g ((vw O g d tk mu).x k)).isSome ∧ d.All β k ∧ ∀ j ∈ d.a.H, mark s tk i (some mu) tk j = some (some mu)
theorem vw_r (d : Data ρ) (tk : Fin T) (mu : Dig) (k : Fin ρ.K) : (vw O g d tk mu).r k = none := by
  simp [vw, view, hidden_plain, opened]
theorem peek_support (s : State ρ T) (tk : Fin T) (mu : Dig) (i : Fin ρ.n) (r) (hr : r ∈ (fixed g (answer O .plain (.peek tk mu i) s)).support) :
    r.2 = s ∨ ∃ d, s.slots tk = some d ∧ ¬ s.lost ∧ d.a.fits ∧ i ∈ d.a.H ∧ s.used tk i = none ∧
      (r.2 = { s with used := mark s tk i none } ∨ r.2 = { s with lost := true } ∨
        ∃ G, r.2 = { s with used := mark s tk i (some mu), given := G ++ s.given } ∧
          ∀ k, Out O g s d tk mu i (g (.coins (some d, tk, mu))) k → (vw O g d tk mu).x k ∈ G) := by
  have picks (d : Data ρ) : fixed g (each ρ.K fun k => Stamped.pick (read O .plain s.slots) ρ.filt ((vw O g d tk mu).x k)) =
      .pure fun k => pk g ((vw O g d tk mu).x k) := by
    rw [read_plain]
    exact (fixed_eval (g := g) (noDraw_each fun k => noDraw_pick _)).trans (by simp [pk])
  have pu {γ : Type} (a : γ) {r : γ} (h : r ∈ (fixed g (pure a : X ρ T Cn γ)).support) : r = a :=
    (PMF.mem_support_pure_iff _ _).1 h
  rcases h : s.slots tk with _ | d
  · simp only [answer, h] at hr
    exact .inl (by rw [pu _ hr])
  simp only [answer, h] at hr
  by_cases gd : ¬ s.lost ∧ d.a.fits ∧ i ∈ d.a.H ∧ s.used tk i = none
  swap
  · rw [if_neg gd] at hr
    exact .inl (by rw [pu _ hr])
  rw [if_pos gd] at hr
  rw [fixed_bind, show fixed g (cell (ρ := ρ) (T := T) (Cn := Cn) (.gm (head mu))) = .pure (g (.gm (head mu))) from rfl,
    PMF.pure_bind] at hr
  by_cases nm : Named tk mu (g (.gm (head mu)))
  swap
  · rw [if_neg nm] at hr
    exact .inl (by rw [pu _ hr])
  rw [if_pos nm, fixed_bind, fixed_view, PMF.pure_bind, fixed_bind,
    show fixed g (sample (each ρ.K fun _ => coin O.φ) : X ρ T Cn _) = each ρ.K fun _ => coin O.φ from PMF.bind_pure _,
    PMF.mem_support_bind_iff] at hr
  obtain ⟨fail, -, hr⟩ := hr
  refine .inr ⟨d, rfl, gd.1, gd.2.1, gd.2.2.1, gd.2.2.2, ?_⟩
  simp only [vw_r, Option.elim] at hr
  by_cases ab : i = d.a.lead ∧ ∃ k, fail k
  · rw [if_pos ab] at hr
    exact .inl (by rw [pu _ hr])
  rw [if_neg ab, fixed_bind, picks, PMF.pure_bind, fixed_bind,
    show fixed g (cell (ρ := ρ) (T := T) (Cn := Cn) (.coins (addr .plain d tk mu))) = .pure (g (.coins (some d, tk, mu))) by
      rw [addr_plain]; rfl, PMF.pure_bind] at hr
  simp only [ne_eq, reduceCtorEq, not_false_eq_true, true_and, reduceIte] at hr
  split_ifs at hr with lc
  · exact .inr (.inl (by rw [pu _ hr]))
  · rw [fixed_bind, show ∀ q : PMF (Fin ρ.K → Option (Vec 7 Fq)), fixed g (sample q : X ρ T Cn _) = q from fun q => PMF.bind_pure q,
      PMF.mem_support_bind_iff] at hr
    obtain ⟨z, -, hr⟩ := hr
    refine .inr (.inr ⟨_, by rw [pu _ hr], fun k o => ?_⟩)
    simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact ⟨k, o, rfl⟩
theorem other_support (x : Call ρ T) (hx : ∀ tk mu i, x ≠ .peek tk mu i) (s : State ρ T) (r)
    (hr : r ∈ (fixed g (answer O .plain x s)).support) : r.2.lost = s.lost ∧ r.2.used = s.used ∧ r.2.given = s.given ∧
      (∀ tk, s.slots tk ≠ none → r.2.slots tk = s.slots tk) ∧
      ∀ tk d, r.2.slots tk = some d → s.slots tk = none → d.a.fits → d.a.lead ∈ d.a.H := by
  have pu {γ : Type} (a : γ) {r : γ} (h : r ∈ (fixed g (pure a : X ρ T Cn γ)).support) : r = a :=
    (PMF.mem_support_pure_iff _ _).1 h
  have same (h : r.2 = s) : r.2.lost = s.lost ∧ r.2.used = s.used ∧ r.2.given = s.given ∧
      (∀ tk, s.slots tk ≠ none → r.2.slots tk = s.slots tk) ∧
      ∀ tk d, r.2.slots tk = some d → s.slots tk = none → d.a.fits → d.a.lead ∈ d.a.H :=
    ⟨by rw [h], by rw [h], by rw [h], fun _ _ => by rw [h], fun tk d e n => by rw [h, n] at e; cases e⟩
  have mapped (h : r ∈ (fixed g ((·, s) <$> reading O .plain s.slots x)).support) : r.2 = s := by
    rw [fixed_map, PMF.support_map] at h
    obtain ⟨a, -, rfl⟩ := h
    rfl
  cases x with
  | f y => exact same (mapped hr)
  | gm y => exact same (mapped hr)
  | digits tk mu k => exact same (mapped hr)
  | offset tk mu k => exact same (mapped hr)
  | deal u =>
    simp only [answer] at hr
    split_ifs at hr
    · have e := pu _ hr; rw [e]; exact ⟨rfl, rfl, rfl, fun _ _ => rfl, fun tk d e n => by rw [n] at e; cases e⟩
    · exact same (by rw [pu _ hr])
  | plant tk a =>
    simp only [answer] at hr
    rcases hd : s.dealt with _ | t
    · simp only [hd] at hr; exact same (by rw [pu _ hr])
    · simp only [hd] at hr
      split_ifs at hr with c
      · have e := pu _ hr
        rw [e]
        refine ⟨rfl, rfl, rfl, fun u hu => ?_, fun u d' e' n => ?_⟩
        · have : u ≠ tk := fun h => hu (h ▸ c.1)
          simp [update_of_ne this]
        · by_cases hu : u = tk
          · subst hu
            simp only [update_self, Option.some.injEq] at e'
            subst e'
            exact fun f => (c.2 f).1
          · simp only [update_of_ne hu] at e'; rw [n] at e'; cases e'
      · exact same (by rw [pu _ hr])
  | peek tk mu i => exact absurd rfl (hx tk mu i)
end Rime.Mldsa87.Ideal.Flipping
