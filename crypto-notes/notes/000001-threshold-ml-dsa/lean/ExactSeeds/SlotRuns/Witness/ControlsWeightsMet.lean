import ExactSeeds.SlotRuns.Witness.ControlsWeightsFolds
import ExactSeeds.SlotRuns.Witness.ControlsOpenMet
/-! # The control on weights at the sizes of the design -/
noncomputable section
namespace ExactSeeds.SlotRuns.Witness
open Classical Finset Function Common Engine
variable {Γ : Profile} {κ : ℕ} {C : Finset (Fin Γ.N)}

/-- The engine in which the row of Shift on the test slot `x'` takes the weight of the row on `x`. All else stays. -/
@[reducible] def twinned (G : Engine Γ) (x x' : Seat Γ.σ) : Engine Γ :=
  { G with weight := fun | .short => fun w y => G.weight .short w (if y = .shift x' then .shift x else y) | c => G.weight c }
theorem twinned_same (G : Engine Γ) (x x' : Seat Γ.σ) (w) :
    (twinned G x x').weight .short w (.shift x) = (twinned G x x').weight .short w (.shift x') := by
  simp only [if_true, ite_self]
theorem twinned_folding {G : Engine Γ} (V : G.Valid) (slow : Γ.fast = false) (x x' : Seat Γ.σ) : Folding (twinned G x x') :=
  have F := folding V slow
  ⟨F.nodes, fun w s h => (congrArg (G.weight .short w) (if_neg nofun)).trans (F.joined w s h), F.folds⟩
/-- Errors at Shift on the low part stand under check 1 in both schedules. -/
theorem rows_twin {G : Engine Γ} {A d t} {s : G.Seen} {x x' : Seat Γ.σ} {δ : Fp} (short) {k} (hk : k = .first ∨ k = .early) (l : x.1 = .low)
    (l' : x'.1 = .low) (h : ∀ c y, rowAt A d t s c y = G.up c (twinAt (c := .short) (.shift x) (.shift x') δ c y)) (c) :
    Rows A d t s short k c (twinAt (c := .short) (.shift x) (.shift x') δ c) := by
  refine ⟨fun y _ => h c y, fun y n => ?_⟩
  by_cases e : c = .short
  · subst e
    rw [twinAt, Pi.single_eq_same]
    refine twin_off _ ?_ ?_ <;> rintro rfl <;> rcases hk with rfl | rfl
    exacts [n trivial, n l, n trivial, n l']
  · rw [twinAt, Pi.single_eq_of_ne e, Pi.zero_apply]

/-- **False replies pass at the sizes of the design.** Take a valid profile, with or without folds, and an engine at the sizes of the design that
meets all premises. Let the rows of Shift on two test slots share a weight. The engine is then not valid. For all values, named points, streams
and errors `δ` there is a view at a check, with the two rows in two slots and of the values `δ` and `-δ`, on which the honest sums pass at each
online party. -/
theorem one_weight_met (h : TwoSlots Γ κ C) : ∃ (G : Engine Γ) (x x' : Seat Γ.σ), Unpacked G κ C ∧ ¬ (twinned G x x').Valid ∧
    ∀ A t₀ (d : Dealt (twinned G x x')) t (δ : Fp), ∃ (u : (twinned G x x').Sight) (k : Check), #u.req.O = Γ.T ∧ u.check t₀ = some (k, 0) ∧
      u.Tests t₀ .short ∧ (u.seen 0).home .short (.shift x) ≠ (u.seen 0).home .short (.shift x') ∧
      rowAt A d t (u.seen 0) .short (.shift x) = δ ∧ rowAt A d t (u.seen 0) .short (.shift x') = -δ ∧
      ∀ v ∈ u.req.O, Passes A t₀ d t u v (heardBy A t₀ d t u v) := by
  obtain ⟨G, e⟩ := h.engine
  obtain ⟨n, n', ne⟩ := e.slots h
  obtain ⟨O, hO⟩ := h.online
  let x : Seat Γ.σ := ⟨.low, 0, (h.count _).le⟩
  let x' : Seat Γ.σ := ⟨.low, 1, h.count _⟩
  have apart : (.shift x : ShortPlace Γ.σ) ≠ .shift x' := fun k => by simp [x, x'] at k
  refine ⟨G, x, x', e, one_weight_invalid (c := .short) (short := false) (k := .first) apart trivial trivial (twinned_same G x x')
    (e.sized.short ▸ by norm_num), fun A t₀ d t δ => ?_⟩
  let s : (twinned G x x').Seen := seenOn ⟨shortOn fun _ j => if j = 1 then n' else n, e.admits _⟩ (Classical.arbitrary _)
  obtain ⟨g, hg⟩ := rows_exist A d t (twinAt (c := .short) (.shift x) (.shift x') δ) s e.fits.engine.bits
  have row {s : (twinned G x x').Seen} (hg : ∀ c y, rowAt A d t s c y = (twinned G x x').up c (twinAt (c := .short) (.shift x) (.shift x') δ c y)) :
      rowAt A d t s .short (.shift x) = δ ∧ rowAt A d t s .short (.shift x') = -δ := by
    simp only [hg, twinAt, twin, Pi.single_eq_same, Pi.sub_apply, Pi.single_eq_of_ne apart, Pi.single_eq_of_ne apart.symm, sub_zero, zero_sub]
    exact ⟨rfl, rfl⟩
  have v := h.valid
  cases f : Γ.fast
  · obtain ⟨l, o, ans⟩ := answers_exist A { s with got := g } true d t
    have hg' (c y) : rowAt A d t (refolded { s with got := g } l o) c y = _ :=
      (sum_congr rfl fun m _ => refolded_row A _ l o _ m c y).trans (hg c y)
    have q := first_exists f t₀ (sightOn O 1 (refolded { s with got := g } l o)) rfl nofun 0 0 0
    exact ⟨_, _, hO, q, ⟨_, _, q, .shift x, trivial⟩, ne, (row hg').1, (row hg').2, fun v' hv => (one_weight_folds
      (twinned_folding e.fits.engine f x x') f q (hO ▸ v.online.1) (twinned_same G x x' _)
      (fun c _ => ⟨rows_twin _ (.inl rfl) rfl rfl hg' c, ans c⟩) hv).2⟩
  · have q := early_exists f t₀ (sightOn O 1 { s with got := g }) rfl 0 0 0
    exact ⟨_, _, hO, q, ⟨_, _, q, .shift x, rfl⟩, ne, (row hg).1, (row hg).2, fun v' hv => (one_weight_passes q (fun _ k => by cases k.2.1)
      (hO ▸ v.fast f) (twinned_same G x x' _) (rows_twin _ (.inr rfl) rfl rfl hg) hv).2⟩
end ExactSeeds.SlotRuns.Witness
