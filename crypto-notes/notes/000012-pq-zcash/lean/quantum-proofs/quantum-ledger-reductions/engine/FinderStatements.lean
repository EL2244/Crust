import QuantumEngine.KeyFinders
/-! Engine side: p_Θ on a use, Lv and the three finders.
Definitions used: dep, all, ampU, lev, twoKeys, open2, openRun, NumK, FullK, uni, dec, tq, KeyD, WK, AdvK. -/
open Finset hiding dens
open QuantumRewinding QueryEngine Classical
noncomputable section
namespace EngineResults
/-- A finder runs the program, prepares v b on fresh registers and succeeds on fl; in its case it succeeds with
chance at least 1/y.  Then a(1 − 1.1a) times the chance of the case, with a = (4m² − 1)/(3y) ≤ 1/4, is at most the success of the amplified finder. -/
theorem lev_Lv {B An Key : Type} [Fintype B] [Fintype An] [Fintype Key] {π : Key → ℝ} (π0 : ∀ κ, 0 ≤ π κ) (φ : Key → Reg B ℂ) (hφ : ∀ κ, ‖φ κ‖ ^ 2 = 1) (v : Key → B → Reg An ℂ)
    (hv : ∀ κ b, ‖v κ b‖ ^ 2 = 1) (fl : Key → B × An → Prop) (case : Key → B → Prop) {y a X : ℝ} (y0 : 0 < y) {m : ℕ}
    (hm : 0 < m) (e : a = (4 * m ^ 2 - 1) / (3 * y)) (a1 : a ≤ 1 / 4)
    (h : ∀ κ b, case κ b → y⁻¹ ≤ ‖pj (fun x => fl κ (b, x)) (v κ b)‖ ^ 2)
    (hX : ∑ κ, π κ * (lev (dep (φ κ) (v κ)) (fl κ) m).pr (fl κ) 1 ≤ X) :
    (∀ κ c, (lev (dep (φ κ) (v κ)) (fl κ) m).wt c ≤ ‖c‖ ^ 2) ∧ ∑ κ, π κ * ‖pj (case κ) (φ κ)‖ ^ 2 ≤ X / (a * (1 - 1.1 * a)) :=
  ⟨fun κ => lev_wt (dep_unit (hφ κ) (hv κ)) _ hm, lv π0 φ hφ v hv fl case y0 hm e a1 h hX⟩
variable {Gs Fm Ky ι : Type} [Fintype Gs] [Nonempty Gs] [Fintype Ky] [Nonempty Ky] {key : Fm → Ky → Prop} {j m : ℕ}
/-- Two keys of one form: y = 16 |Gs|. -/
theorem finder_two_keys (hm : (Fintype.card Ky : ℝ) ≤ 2 * m ^ 2) (f : Gs → Fm) (k0 : Ky) : ‖twoKeys key m f k0‖ ^ 2 = 1 ∧
    ((∃ g k k', key (f g) k ∧ key (f g) k' ∧ k ≠ k') → (16 * Fintype.card Gs : ℝ)⁻¹
      ≤ ‖pj (fun x => key (f x.1) x.2.1.2 ∧ key (f x.1) x.2.2.2 ∧ x.2.2.2 ≠ x.2.1.2) (twoKeys key m f k0)‖ ^ 2) := twoKeys_spec hm f k0
/-- The second part of X, and the first part by guessing both forms: y = |Gs|. -/
theorem finder_open_two (hj : tq Ky j ^ 2 ≤ 1) (f : Gs → Fm) (f' : Gs → Ky → Fm) (hit : Gs → Ky → Ky → Prop) : ‖open2 key j f f'‖ ^ 2 = 1 ∧
    ((∃ g k k', (∀ y, key (f g) y ↔ y = k) ∧ (∀ y, key (f' g k) y ↔ y = k') ∧ hit g k k') → (Fintype.card Gs : ℝ)⁻¹
      ≤ ‖pj (fun x => hit x.1 x.2.1.1 x.2.2.1) (open2 key j f f')‖ ^ 2) := open2_spec hj f f' hit
/-- The first part of X by opening a run and searching all forms: y = 4 |Gs|. -/
theorem finder_open_run (hj : tq Ky j ^ 2 ≤ 1) [Fintype ι] [DecidableEq ι] {Tg : Type} [Fintype Tg] [Nonempty Tg]
    (hm : (Fintype.card Tg : ℝ) ≤ 2 * m ^ 2) (f : Gs → ι → Fm) (f' : Tg → Fm) (hit : Gs → (ι → Ky) → Tg → Ky → Prop) :
    ‖openRun key j m f f' hit‖ ^ 2 = 1 ∧
    ((∃ g k t k', (∀ i y, key (f g i) y ↔ y = k i) ∧ (∀ y, key (f' t) y ↔ y = k') ∧ hit g k t k') →
      (4 * Fintype.card Gs : ℝ)⁻¹ ≤ ‖pj (fun x => hit x.1 (fun i => (x.2.1 i).1) x.2.2.2.1 x.2.2.2.2.1)
        (openRun key j m f f' hit)‖ ^ 2) := openRun_spec hj hm f f' hit
/-- decider_bound with Seek, in the two-oracle model. -/
theorem seek_bound_two {W X Y Pt K Rs Pl Key : Type} {k : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Pt]
    [DecidableEq Pt] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [DecidableEq Y]
    [Nonempty Y] [LinearOrder X] [Nonempty Rs] [Fintype Key] {pl : X → Pl} {π : Key → ℝ}
    {𝒯 : Key → Two W X Y Pt (Vl K k Rs)} (π0 : ∀ κ, 0 ≤ π κ) (π1 : ∑ κ, π κ = 1) {ν : NumK} {U : ∀ κ, Use (𝒯 κ) pl ν.Γ ν.β}
    {D : ∀ κ, KeyD (U κ).M Ky} (h : FullK π ν U D) :
    ∑ κ, π κ * ‖pj (fun b => ∃ u, ((D κ).sound u ∧ ∀ k, ¬ (D κ).valid u k) ∧ (U κ).M.occ u b) (𝒯 κ).comp.φ‖ ^ 2
      ≤ ν.bound (Fintype.card Y) := h.bound π0 π1

end EngineResults
