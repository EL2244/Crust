import Ml87.Glaze.Groups.Proof.Seeds.Reads
/-! # The distribution of one deal with its table -/
noncomputable section
namespace Glaze.Game.Joined.Groups.Sown
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian JointTest Classical Function Seeding
open Finset hiding image
open scoped ENNReal
variable {ρ : Row} {α : Type}

/-- The group is the window of a copy. -/
def Win (G : Finset (Party ρ)) : Prop := ∃ x : Copy ρ, x.window = G
/-- The table with the roots of all windows under the seeds `l`, where `κ` gives those that `T` lacks. -/
def pre (l : SeedList ρ) (κ : Finset (Party ρ) → Dig) (T : Tab (Ora₄.Ans (ρ := ρ))) : Tab (Ora₄.Ans (ρ := ρ))
  | .root G l' => if Win G ∧ l' = under l G then some ((T (.root G l')).getD (κ G)) else T (.root G l')
  | z => T z
theorem redraw {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [Nonempty β] [Fintype (ι → β)] (i : ι) (F : (ι → β) → ℝ≥0∞) :
    mean (Common.unif β) (fun v => mean (Common.unif (ι → β)) fun κ => F (update κ i v)) = mean (Common.unif (ι → β)) F := by
  let f (p : β × (ι → β)) : β × (ι → β) := (p.2 i, update p.2 i p.1)
  have inv : Involutive f := fun p => by simp [f]
  have := mean_unif_equiv inv.toPerm fun p => F p.2
  rw [mean_unif_prod, mean_unif_prod] at this
  exact this.trans (mean_const (Common.unif β) (mean (Common.unif (ι → β)) F))
/-- The roots may be drawn before a run. -/
theorem roots_early (l : SeedList ρ) (p : Drawing ρ α) (T) (φ : α × Tab (Ora₄.Ans (ρ := ρ)) → ℝ≥0∞) :
    mean (lawWith (ro Ora₄.law) p T) (fun r => mean (Common.unif _) fun κ => φ (r.1, pre l κ r.2)) =
      mean (Common.unif _) fun κ => mean (lawWith (ro Ora₄.law) p (pre l κ T)) φ := by
  induction p generalizing T with
  | ret a => simp only [lawWith, mean_pure]
  | draw q k ih => simp only [lawWith, mean_bind, ih]; exact mean_comm ..
  | ask z k ih =>
    simp only [lawWith, mean_bind, ih]
    rcases e : T z with _ | v
    · by_cases c : ∃ G, Win G ∧ z = .root G (under l G)
      · obtain ⟨G, w, rfl⟩ := c
        have now (κ) : pre l κ T (.root G (under l G)) = some (κ G) := by simp [pre, w, e]
        simp only [ro_none _ e, mean_map, ro_some _ (now _), mean_pure]
        refine .trans ?_ (redraw G fun κ => mean (lawWith (ro Ora₄.law) (k (κ G)) (pre l κ T)) φ)
        refine congrArg _ (funext fun v => congrArg _ (funext fun κ => ?_))
        rw [update_self]
        refine congrArg (fun T => mean (lawWith _ _ T) φ) (funext fun y => ?_)
        by_cases d : y = .root G (under l G)
        · subst d; simp [pre, w, e]
        · cases y <;> simp only [pre, update_of_ne d]
          next G' l' =>
          split
          · next h => rw [update_of_ne fun g => d (by rw [h.2, g])]
          · rfl
      · have now (κ) : pre l κ T z = none := by
          cases z <;> simp only [pre, e]
          exact if_neg fun h => c ⟨_, h.1, by rw [h.2]⟩
        simp only [ro_none _ e, ro_none _ (now _), mean_map]
        refine (mean_comm ..).trans (congrArg _ (funext fun κ => congrArg _ (funext fun v => ?_)))
        refine congrArg (fun T => mean (lawWith _ _ T) φ) (funext fun y => ?_)
        by_cases d : y = z
        · subst d
          cases y <;> simp only [pre, update_self]
          exact if_neg fun h => c ⟨_, h.1, by rw [h.2]⟩
        · cases y <;> simp only [pre, update_of_ne d]
    · have now (κ) : pre l κ T z = some v := by cases z <;> simp [pre, e]
      simp only [ro_some _ e, ro_some _ (now _), mean_pure]
def copyPlace : Ora₄ ρ → Option (Copy ρ) | .copy x _ => some x | _ => none
def centrePlace : Ora₄ ρ → Option (Party ρ) | .centre i _ => some i | _ => none
def copyCell (κ : Finset (Party ρ) → Dig) (x : Copy ρ) (y : Pair) : Tab (Ora₄.Ans (ρ := ρ))
  | .copy _ k => if k = κ x.window then some y else none
  | _ => none
def centreCell (b : Party ρ → Dig) (i : Party ρ) (y : Pair) : Tab (Ora₄.Ans (ρ := ρ))
  | .centre _ k => if k = b i then some y else none
  | _ => none
theorem copy_cell (κ : Finset (Party ρ) → Dig) (x) (T : Tab Ora₄.Ans) (h : ∀ z, copyPlace z = some x → T z = none) :
    lawWith (ro Ora₄.law) (ora (.copy x (κ x.window))) T = (gauss₂ √(ρ.steps #x.set ρ.width.1) √(ρ.steps #x.set ρ.width.2)).map
      fun y : Pair => (y, atop (copyPlace · = some x) (copyCell κ x y) T) := by
  refine ext_mean fun φ => ?_
  rw [mean_new _ (h _ rfl), mean_map]
  refine congrArg _ (funext fun y => congrArg φ (Prod.ext rfl (funext fun z => ?_)))
  by_cases e : z = .copy x (κ x.window)
  · subst e; simp [copyPlace, atop, copyCell]
  · simp only [atop, update_of_ne e]; split
    · next a => cases z <;> cases a; exact (h _ rfl).trans (if_neg fun c => e (by rw [c])).symm
    · rfl
theorem centre_cell (b : Party ρ → Dig) (i) (T : Tab Ora₄.Ans) (h : ∀ z, centrePlace z = some i → T z = none) :
    lawWith (ro Ora₄.law) (ora (.centre i (b i))) T = (gauss₂ √(8192 * ρ.m ^ 2) √(8192 * ρ.m ^ 2)).map
      fun y : Pair => (y, atop (centrePlace · = some i) (centreCell b i y) T) := by
  refine ext_mean fun φ => ?_
  rw [mean_new _ (h _ rfl), mean_map]
  refine congrArg _ (funext fun y => congrArg φ (Prod.ext rfl (funext fun z => ?_)))
  by_cases e : z = .centre i (b i)
  · subst e; simp [centrePlace, atop, centreCell]
  · simp only [atop, update_of_ne e]; split
    · next a => cases z <;> cases a; exact (h _ rfl).trans (if_neg fun c => e (by rw [c])).symm
    · rfl
/-- All copies, from a table with no root and no copy. -/
theorem mean_copies (l : SeedList ρ) (T : Tab Ora₄.Ans) (r₀ : ∀ G l, T (.root G l) = none) (c₀ : ∀ x k, T (.copy x k) = none) (φ) :
    mean (lawWith (ro Ora₄.law) (every (copied l)) T) φ = mean (Common.unif _) fun κ =>
      mean (indep fun x : Copy ρ => gauss₂ √(ρ.steps #x.set ρ.width.1) √(ρ.steps #x.set ρ.width.2)) fun n =>
        φ (n, fun z => (copyPlace z).elim (pre l κ T z) fun x => copyCell κ x (n x) z) := by
  have full : mean (lawWith (ro Ora₄.law) (every (copied l)) T) φ =
      mean (lawWith (ro Ora₄.law) (every (copied l)) T) fun r => mean (Common.unif _) fun κ => φ (r.1, pre l κ r.2) := by
    refine mean_congr _ fun r hr => (mean_const _ _).symm.trans (congrArg _ (funext fun κ => congrArg φ (Prod.ext rfl (funext fun z => ?_))))
    cases z <;> simp only [pre]
    split
    · next h =>
      obtain ⟨⟨x, rfl⟩, rfl⟩ := h
      obtain ⟨k, a, -⟩ := holds_copies l hr x
      rw [a]; rfl
    · rfl
  rw [full, roots_early]
  refine congrArg _ (funext fun κ => ?_)
  rw [every_congr (g := fun x => ora (.copy x (κ x.window))) fun x T' k => by
    rw [copied, lawWith_seq, read_call (k _ (κ x.window) (by simp [pre, r₀, show Win x.window from ⟨x, rfl⟩])), PMF.pure_bind]]
  exact law_every copyPlace (copy_cell κ) _ (fun z a => by cases z <;> first | exact (a rfl).elim | exact c₀ ..) φ

/-- The fresh bytes, the seeds, the secrets of the noises and the roots. -/
abbrev Names (ρ : Row) := Dig × SeedTable ρ × (Party ρ → Dig) × (Finset (Party ρ) → Dig)
abbrev Coefs (ρ : Row) := Fin (ρ.T - 1) → Response
/-- The draws of a deal, and the deal that they give. -/
abbrev Raw (ρ : Row) := (Copy ρ → Pair) × (Party ρ → Pair) × Coefs ρ
def raw (ρ : Row) : PMF (Raw ρ) := do
  let n ← indep fun x : Copy ρ => gauss₂ √(ρ.steps #x.set ρ.width.1) √(ρ.steps #x.set ρ.width.2)
  let ψ ← indep fun _ : Party ρ => gauss₂ √(8192 * ρ.m ^ 2) √(8192 * ρ.m ^ 2)
  pure (n, ψ, ← Common.unif (Coefs ρ))
def built (y : Raw ρ) : Deal ρ := ⟨y.1, y.2.1, fun i => modp (Deal.mk y.1 y.2.1 0).secret.1 + ∑ e, xAt i ^ (e.val + 1) • y.2.2 e⟩
theorem mean_deal (φ : Deal ρ → ℝ≥0∞) : mean (deal ρ) φ = mean (raw ρ) fun y => φ (built y) := by
  simp only [deal, raw, mean_bind', mean_pure']; rfl
/-- The table after one deal. -/
def table (d : Deal ρ) (c : Coefs ρ) (r : Rest ρ) (a : Names ρ) : Tab (Ora₄.Ans (ρ := ρ))
  | .stream x => if x = a.1 then some (a.2.1, a.2.2.1, c, r) else none
  | .root G l => if Win G ∧ l = under (entire a.2.1) G then some (a.2.2.2 G) else none
  | .copy x k => if k = a.2.2.2 x.window then some (d.copy x) else none
  | .centre i k => if k = a.2.2.1 i then some (d.noise i) else none
  | .matrix _ => none
/-- The table after the first call of a deal. -/
def first (m : Dig) (x : Expanded ρ) : Tab (Ora₄.Ans (ρ := ρ)) | .stream a => if a = m then some x else none | _ => none
theorem mean_first (m : Dig) (φ) : mean (lawWith (ro Ora₄.law) (ora (ρ := ρ) (.stream m)) fun _ => none) φ =
    mean (Common.unif (Expanded ρ)) fun x => φ (x, first m x) := by
  refine (mean_new _ rfl φ).trans (congrArg _ (funext fun x => congrArg φ (Prod.ext rfl (funext fun z => ?_))))
  by_cases e : z = .stream m
  · subst e; simp [first]
  · simp only [update_of_ne e]
    cases z <;> first | rfl | exact (if_neg fun c => e (by rw [c])).symm
/-- **One deal**: the values come first, then uniform names, and the table holds the values at these names. -/
theorem mean_dealing (φ) : mean (lawWith (ro Ora₄.law) (dealing ρ) fun _ => none) φ =
    mean (raw ρ) fun y => mean (Common.unif (Rest ρ)) fun r => mean (Common.unif (Names ρ)) fun a =>
      φ ((built y, a.2.1, a.2.2.1, y.2.2, r), table (built y) y.2.2 r a) := by
  let N := indep fun x : Copy ρ => gauss₂ √(ρ.steps #x.set ρ.width.1) √(ρ.steps #x.set ρ.width.2)
  let Ψ := indep fun _ : Party ρ => gauss₂ √(8192 * ρ.m ^ 2) √(8192 * ρ.m ^ 2)
  let ψ (n ν) (m : Dig) (x : Expanded ρ) (κ) := φ ((built (n, ν, x.2.2.1), x), table (built (n, ν, x.2.2.1)) x.2.2.1 x.2.2.2 (m, x.1, x.2.1, κ))
  have start : mean (lawWith (ro Ora₄.law) (dealing ρ) fun _ => none) φ = mean (Common.unif Dig) fun m =>
      mean (Common.unif (Expanded ρ)) fun x => mean (Common.unif _) fun κ => mean N fun n => mean Ψ fun ν => ψ n ν m x κ := by
    simp only [dealing, mean_lawWith_sample_seq]
    refine congrArg _ (funext fun m => ?_)
    rw [mean_lawWith_seq, mean_first]
    refine congrArg _ (funext fun x => ?_)
    rw [mean_lawWith_seq, mean_copies _ _ (fun _ _ => rfl) fun _ _ => rfl]
    refine congrArg _ (funext fun κ => congrArg _ (funext fun n => ?_))
    rw [mean_lawWith_seq, law_every centrePlace (centre_cell x.2.1) _ fun z a => by cases z <;> first | exact (a rfl).elim | rfl]
    refine congrArg _ (funext fun ν => ?_)
    rw [mean_lawWith_pure]
    refine congrArg φ (Prod.ext rfl (funext fun z => ?_))
    cases z <;> simp [centrePlace, copyPlace, table, centreCell, copyCell, first, pre, built]
  let e : Dig × Expanded ρ × (Finset (Party ρ) → Dig) ≃ Coefs ρ × Rest ρ × Names ρ :=
    ⟨fun y => (y.2.1.2.2.1, y.2.1.2.2.2, y.1, y.2.1.1, y.2.1.2.1, y.2.2), fun y => (y.2.2.1, (y.2.2.2.1, y.2.2.2.2.1, y.1, y.2.1), y.2.2.2.2.2),
      fun _ => rfl, fun _ => rfl⟩
  have flat : (mean (Common.unif Dig) fun m => mean (Common.unif (Expanded ρ)) fun x => mean (Common.unif _) fun κ => mean N fun n => mean Ψ fun ν => ψ n ν m x κ) =
      mean (Common.unif (Dig × Expanded ρ × (Finset (Party ρ) → Dig))) fun y => mean N fun n => mean Ψ fun ν => ψ n ν y.1 y.2.1 y.2.2 := by
    rw [mean_unif_prod]; exact congrArg _ (funext fun m => (mean_unif_prod fun y : Expanded ρ × _ => mean N fun n => mean Ψ fun ν => ψ n ν m y.1 y.2).symm)
  rw [start, flat, mean_comm]
  simp only [raw, mean_bind', mean_pure']
  refine congrArg _ (funext fun n => (mean_comm ..).trans (congrArg _ (funext fun ν => ?_)))
  have := mean_unif_congr e fun y => φ ((built (n, ν, y.1), y.2.2.2.1, y.2.2.2.2.1, y.1, y.2.1), table (built (n, ν, y.1)) y.1 y.2.1 y.2.2)
  refine this.trans ((mean_unif_prod _).trans (congrArg _ (funext fun c => mean_unif_prod _)))

end Glaze.Game.Joined.Groups.Sown
