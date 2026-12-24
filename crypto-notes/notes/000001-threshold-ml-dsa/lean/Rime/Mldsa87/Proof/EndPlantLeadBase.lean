import Rime.Mldsa87.Proof.EndPlantMid
import Rime.Mldsa87.Proof.EndPlantSame
import Rime.Mldsa87.Proof.EndPlantTwo
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Finset Function Shared.Games Common Rime.Tool Rime.Kit
open Rime.Mldsa87.Box (head Named)
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn α : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn)

theorem named_eq (hT : T ≤ 2 ^ 72) {γ : B 55 → B 9} {sl : Slots ρ T} {mu : Dig} {tk : Fin T} {d : Data ρ}
    (h : Named tk mu (γ (head mu))) (hs : sl tk = some d) : named γ sl mu = some (tk, d) := by
  have ex : ∃ x : Fin T × Data ρ, Named x.1 mu (γ (head mu)) ∧ sl x.1 = some x.2 := ⟨(tk, d), h, hs⟩
  unfold named; rw [dif_pos ex]
  obtain ⟨h₁, h₂⟩ := ex.choose_spec
  have e₁ : ex.choose.1 = tk := named_unique hT h₁ h
  have e₂ : ex.choose.2 = d := by rw [e₁, hs] at h₂; exact (Option.some.inj h₂).symm
  exact congrArg some (Prod.ext e₁ e₂)
theorem spot_eq {d : Data ρ} {c : Coins ρ} {x : Fin ρ.K → Bytes} {k : Fin ρ.K} (ha : d.All c k) (hl : Lone x k) :
    spot d c x (x k) = some k := by
  have ex : ∃ k', d.All c k' ∧ Lone x k' ∧ x k' = x k := ⟨k, ha, hl, rfl⟩
  unfold spot; rw [dif_pos ex]
  exact congrArg some (hl _ ex.choose_spec.2.2)
theorem map_false {p : PMF α} {f : α → Bool} (h : ∀ a, f a = false) : p.map f = .pure false :=
  (congrArg (PMF.map · p) (funext h)).trans (PMF.map_const ..)
theorem mark_eq (s : State ρ T) (tk : Fin T) (i : Fin ρ.n) (r : Option Dig) (tk' : Fin T) (i' : Fin ρ.n) :
    s.mark tk i r tk' i' = if tk' = tk ∧ i' = i then some r else s.used tk' i' := by
  unfold State.mark
  by_cases a : tk' = tk
  · subst a; rw [update_self]
    by_cases b : i' = i
    · subst b; rw [update_self, if_pos ⟨rfl, rfl⟩]
    · rw [update_of_ne b, if_neg fun e => b e.2]
  · rw [update_of_ne a, if_neg fun e => a e.1]
theorem step_eq {F F' : Tabs ρ T} {s : State ρ T} (γ : F.γ = F'.γ) (rd : F.read s.slots = F'.read s.slots)
    (st : F.stops ↔ F'.stops) (parts : ∀ tk d, s.slots tk = some d → ∀ mu, F.u d tk mu = F'.u d tk mu ∧
      F.offs d tk mu = F'.offs d tk mu ∧ F.coins d tk mu = F'.coins d tk mu ∧ (d.a.fits → F.halt d tk mu = F'.halt d tk mu))
    (sums : ∀ tk d mu i, s.slots tk = some d → d.a.fits → Named tk mu (F.γ (head mu)) →
      false ∈ (F.halt d tk mu (i = d.a.lead)).support → ∀ p c, p = (fun k => pickOf ρ.filt (F.read s.slots) (F.x d tk mu k)) →
      c = F.coins d tk mu → ¬ (F.stops ∧ ∃ k, s.Due d tk mu i c p k ∧ ¬ Lone (F.x d tk mu) k) → ∀ q : Fin ρ.K → Option Pick,
      (∀ k y, q k = some y → p k = some y ∧ s.Due d tk mu i c p k) → F.sums d tk mu q = F'.sums d tk mu q)
    (x : Call ρ T) : step O F x s = step O F' x s := by
  cases x with
  | peek tk mu i =>
    simp only [step]
    cases c : s.slots tk with
    | none => rfl
    | some d =>
      obtain ⟨eu, eo, ec, eh⟩ := parts tk d c mu
      have ex : F.x d tk mu = F'.x d tk mu := by unfold Tabs.x; rw [eu, eo]
      dsimp only
      rw [← γ, ← rd, ← ex, ← ec]
      by_cases a : (¬ s.lost ∧ d.a.fits ∧ i ∈ d.a.H ∧ s.used tk i = none) ∧ Named tk mu (F.γ (head mu))
      swap; · rw [if_neg a, if_neg a]
      rw [if_pos a, if_pos a, ← eh a.1.2.1]
      refine bind_congr_on fun b hb => ?_
      by_cases t : b = true
      · rw [if_pos t, if_pos t]
      rw [if_neg t, if_neg t]
      obtain rfl : b = false := by simpa using t
      by_cases v : F.stops ∧ ∃ k, s.Due d tk mu i (F.coins d tk mu) (fun k => pickOf ρ.filt (F.read s.slots) (F.x d tk mu k)) k ∧
          ¬ Lone (F.x d tk mu) k
      · rw [if_pos v, if_pos ⟨st.1 v.1, v.2⟩]
      rw [if_neg v, if_neg fun e => v ⟨st.2 e.1, e.2⟩, sums tk d mu i c a.1.2.1 a.2 hb _ _ rfl rfl v _ fun k y e => ?_]
      rw [Option.filter_eq_some_iff] at e
      exact ⟨e.1, of_decide_eq_true e.2⟩
  | f y => show PMF.pure (F.read s.slots y, s) = PMF.pure (F'.read s.slots y, s); rw [rd]
  | gm h => show PMF.pure (F.γ h, s) = PMF.pure (F'.γ h, s); rw [γ]
  | digits tk mu k =>
    show PMF.pure (F.ora s.slots (.digits tk mu k), s) = PMF.pure (F'.ora s.slots (.digits tk mu k), s)
    simp only [Tabs.ora]
    cases c : s.slots tk with
    | none => rw [Option.elim_none, Option.elim_none]
    | some d => rw [Option.elim_some, Option.elim_some, (parts tk d c mu).1]
  | offset tk mu k =>
    show PMF.pure (F.ora s.slots (.offset tk mu k), s) = PMF.pure (F'.ora s.slots (.offset tk mu k), s)
    simp only [Tabs.ora]
    cases c : s.slots tk with
    | none => rw [Option.elim_none, Option.elim_none]
    | some d => rw [Option.elim_some, Option.elim_some, (parts tk d c mu).2.1]
  | deal _ => rfl
  | plant tk a => rfl

variable (g : (z : Deep ρ T) → z.Ans Cn) (ω : Whole)
abbrev chalAt (d : Data ρ) (tk : Fin T) (mu : Dig) : Fin ρ.K → Option Challenge :=
  chalW ω d (g (.coins (ω, d, tk, mu))) fun k => g (.own (ω, d, tk, mu) k)
theorem good_slot {s : State ρ T} (hk : Kept O s) (hl : ¬ s.lost) {tk d} (c : s.slots tk = some d) : Lemmas.OneRound.Lat.Good ρ.V d.A :=
  (hk.2 tk d c).1 ▸ hk.1 hl
theorem fit_slot {s : State ρ T} (hk : Kept O s) (hl : ¬ s.lost) {tk d} (c : s.slots tk = some d) (f : d.a.fits) : Fit O d :=
  ⟨good_slot O hk hl c, f, (hk.2 tk d c).2 f⟩
theorem entVal_fz {d : Data ρ} (h : Fit O d) (tk : Fin T) (mu : Dig) (k : Fin ρ.K) :
    (entVal O g true (ω, d, tk, mu)).2.2.2.2 k = (chalAt g ω d tk mu k).map fun ch => if g (.fail (ω, d, tk, mu)) k then none
      else some (g (.zed (ω, d, tk, mu) k (g (.seed (ω, d, tk, mu)) k).1 ch)) := by
  unfold entVal; dsimp only; rw [if_pos ⟨rfl, h⟩]
theorem parts_lead {d : Data ρ} (h : d.a.fits → Fit O d) (tk : Fin T) (mu : Dig) :
    (tabsM O g ω true).u d tk mu = (tabsE O g ω true).u d tk mu ∧ (tabsM O g ω true).offs d tk mu = (tabsE O g ω true).offs d tk mu ∧
    (tabsM O g ω true).coins d tk mu = (tabsE O g ω true).coins d tk mu ∧
    (tabsM O g ω true).own d tk mu = (tabsE O g ω true).own d tk mu := by
  dsimp only [tabsM, tabsE]; unfold entVal; dsimp only
  by_cases hf : Fit O d
  · rw [if_pos ⟨rfl, hf⟩]; exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [if_neg fun e => hf e.2]
    refine ⟨funext fun k => ?_, rfl, rfl, rfl⟩
    have e : chalAt g ω d tk mu k = none := if_neg fun a => hf (h a.1)
    show _ = ((chalAt g ω d tk mu k).map _).elim _ _
    rw [e]; rfl
theorem place_lead {s : State ρ T} (hk : Kept O s) (hl : ¬ s.lost) (y : Bytes) :
    (tabsM O g ω true).place s.slots y = (tabsE O g ω true).place s.slots y := by
  unfold Tabs.place
  by_cases l : y.length = 1088
  swap; · rw [if_neg l, if_neg l]
  rw [if_pos l, if_pos l]
  refine Option.bind_congr fun a c => ?_
  have hs := named_mem c
  obtain ⟨e1, e2, e3, e4⟩ := parts_lead O g ω (fit_slot O hk hl hs) a.1 (toDig y)
  have ex : (tabsM O g ω true).x a.2 a.1 (toDig y) = (tabsE O g ω true).x a.2 a.1 (toDig y) := by unfold Tabs.x; rw [e1, e2]
  rw [if_pos (show (tabsM O g ω true).may a.2 from good_slot O hk hl hs), if_pos (show (tabsE O g ω true).may a.2 from trivial),
    e3, e4, ex]
theorem read_lead {s : State ρ T} (hk : Kept O s) (hl : ¬ s.lost) :
    (tabsM O g ω true).read s.slots = (tabsE O g ω true).read s.slots := by
  funext y; unfold Tabs.read
  rw [if_pos (show (tabsM O g ω true).plants from trivial), if_pos (show (tabsE O g ω true).plants from trivial),
    place_lead O g ω hk hl]
  rfl
theorem halt_lead {d : Data ρ} (hf : Fit O d) (tk : Fin T) (mu : Dig) :
    (tabsM O g ω true).halt d tk mu = (tabsE O g ω true).halt d tk mu := by
  funext l
  dsimp only [tabsM, tabsE]
  rw [← PMF.bind_pure_comp (p := each ρ.K fun _ => Constants.coin O.φ)]
  refine congrArg (PMF.bind _) (funext fun f' => ?_)
  by_cases hl : l
  · rw [if_pos ⟨rfl, hl⟩, PMF.pure_map]
    refine congrArg PMF.pure (decide_eq_decide.2 (and_congr Iff.rfl (exists_congr fun k => ?_)))
    rw [entVal_fz O g ω hf]
    show (if (chalAt g ω d tk mu k).isSome = true then _ else _) ↔ _
    cases chalAt g ω d tk mu k with
    | none => simp
    | some ch => by_cases q : g (.fail (ω, d, tk, mu)) k = true <;> simp [q]
  · rw [map_false fun _ => decide_eq_false fun a => hl a.1]
    exact congrArg PMF.pure (decide_eq_false fun a => hl a.1).symm
def Clear (d : Data ρ) (tk : Fin T) (mu : Dig) : Prop := ∀ k, (chalAt g ω d tk mu k).isSome → g (.fail (ω, d, tk, mu)) k = false
theorem clear_of_halt {d : Data ρ} {tk : Fin T} {mu : Dig} {l : Prop} (h : false ∈ ((tabsM O g ω true).halt d tk mu l).support)
    (hl : l) : Clear g ω d tk mu := by
  dsimp only [tabsM] at h
  rw [PMF.mem_support_bind_iff] at h
  obtain ⟨f', -, h⟩ := h
  rw [if_pos ⟨rfl, hl⟩, PMF.pure_map, PMF.mem_support_pure_iff] at h
  intro k hk
  by_contra ne
  exact of_decide_eq_false h.symm ⟨hl, k, by rw [if_pos hk]; simpa using ne⟩
theorem sums_lead {d : Data ρ} (hf : Fit O d) (tk : Fin T) (mu : Dig) (q : Fin ρ.K → Option Pick)
    (h : ∀ k y, q k = some y → chalAt g ω d tk mu k = some y.c ∧ g (.fail (ω, d, tk, mu)) k = false) :
    (tabsM O g ω true).sums d tk mu q = (tabsE O g ω true).sums d tk mu q := by
  dsimp only [tabsM, tabsE]; unfold keptZ
  refine congrArg (each ρ.K) (funext fun k => ?_)
  cases e : q k with
  | none => rw [Option.elim_none, Option.elim_none]
  | some y =>
    obtain ⟨h1, h2⟩ := h k y e
    rw [Option.elim_some, Option.elim_some, if_pos rfl, entVal_fz O g ω hf, h1, Option.map_some, h2]
    rfl
end Rime.Mldsa87.Ideal
