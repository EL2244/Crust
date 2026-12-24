import Ml87.Glaze.Centred.Proof.Plants.MasksSafe
import Ml87.Glaze.Centred.Proof.Plants.Tidy
-- A copy of `Glaze.Centred.Proof.Plants.MasksReads` at the constants of ML-DSA-87.
/-! # Reads of masks: early, repeated and fresh -/
noncomputable section
namespace Glaze.Game.Generated.Plants.Masking
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Gyre.Links (Primitives closed Nil)
open scoped ENNReal
variable {Γ : Setting} {π : Primitives} {D : Draws Γ.Δ Γ.R} {R R₀ : ℕ} {α β σ ι : Type} {C : Finset (Party Γ.ρ)}
variable {z : Stock Γ π R₀} {u : Link Γ R₀ → Shared32} {H : (x : Ext D R) → σ → PMF (x.Ans × σ)} {V : Bool → ℝ≥0∞} {b : Notes π Γ.ρ} {T T' : Table π Γ R₀} {s : σ}

theorem val_low {y : Chan π Γ} (p : ¬ (y matches .peek | .put ..)) {x : Low π Γ R₀} (e : x.Ans = y.Ans) (h : code C 5 z u y b = (fun a => (cast e a, b)) <$> low x)
    (F : y.Ans × Safe π Γ R₀ × σ → ℝ≥0∞) : val (world C 5 z u H) V (safe y) F ((b, T), s) =
      if b.Open C R₀ y then mean (ro Low.law x T) fun r => F (cast e r.1, (b, r.2), s) else V false := by
  have : step C 5 z u y (b, T) = (lawWith (ro Low.law) (code C 5 z u y b) T).map fun r => (r.1.1, r.1.2, r.2) := by cases y <;> first | rfl | exact (p rfl).elim
  rw [safe, val_safe, this, h, mean_map, mean_lawWith_map, low, lawWith_call]
variable (b) in
/-- The point of the root of `G` for a run. -/
def rootPoint (i : Party Γ.ρ) (cm : Dig) (G : Finset (Party Γ.ρ)) : Low π Γ R₀ := .pub (.root ((b.sec (i, cm)).sid.getD 0) G (among (b.sec (i, cm)).seeds G))
theorem val_fetch (i cm salt G) (F : Residue × Safe π Γ R₀ × σ → ℝ≥0∞) : val (world C 5 z u H) V (fetch C i cm (.mask salt G)) F ((b, T), s) =
    if Disjoint G C then (if b.Open C R₀ (.use i cm (.mask salt G)) then
      mean (ro Low.law (.cell ((b.sec (i, cm)).sid.getD 0) (.mask salt G)) T) fun r => F (r.1, (b, r.2), s) else V false)
    else if b.Open C R₀ (.root i cm G) then mean (ro Low.law (rootPoint b i cm G) T) fun r =>
      mean (ro Low.law (.pub (.mask salt G r.1)) r.2) fun r' => F (r'.1, (b, r'.2), s) else V false := by
  unfold fetch
  by_cases c : Disjoint G C
  · rw [if_pos c, if_pos (show Disjoint (Use.mask salt G).group C from c)]
    exact val_low (y := .use i cm (.mask salt G)) (by simp) (x := .cell _ (.mask salt G)) rfl rfl F
  · rw [if_neg c, if_neg (show ¬ Disjoint (Use.mask salt G).group C from c), val_seq]
    refine (val_low (y := .root i cm G) (by simp) (x := rootPoint b i cm G) rfl rfl _).trans (if_congr .rfl (congrArg _ (funext fun r => ?_)) rfl)
    exact (val_low (y := .pub (.mask salt G r.1)) (by simp) (x := .pub (.mask salt G r.1)) rfl rfl F).trans (if_pos trivial)
variable (C b T) in
/-- The table holds `v` as the mask of the group `G` for a run. -/
def Holds (i : Party Γ.ρ) (cm salt : Dig) (G : Finset (Party Γ.ρ)) (v : Residue) : Prop :=
  if Disjoint G C then T (.cell ((b.sec (i, cm)).sid.getD 0) (.mask salt G)) = some v else ∃ x, T (rootPoint b i cm G) = some x ∧ T (.pub (.mask salt G x)) = some v
theorem Holds.stays {i cm salt G v} {b' : Notes π Γ.ρ} (h : Holds C b T i cm salt G v) (k : Stays (b, T) (b', T')) (n : (b.sec (i, cm)).sid ≠ none) : Holds C b' T' i cm salt G v := by
  unfold Holds rootPoint at *
  rw [(k.2 _ n).1, (k.2 _ n).2]
  split at h
  · next c => rw [if_pos c]; exact k.1 _ _ trivial h
  · next c => rw [if_neg c]; exact let ⟨x, e, e'⟩ := h; ⟨x, k.1 _ _ trivial e, k.1 _ _ trivial e'⟩
theorem Holds.grows {i cm salt G v} (h : Holds C b T i cm salt G v) (g : Grows T T') : Holds C b T' i cm salt G v := by
  unfold Holds at *
  split at h
  · next c => rw [if_pos c]; exact g _ _ trivial h
  · next c => rw [if_neg c]; exact let ⟨x, e, e'⟩ := h; ⟨x, g _ _ trivial e, g _ _ trivial e'⟩

/-! ## Repeated reads -/
theorem fetch_held {i cm salt G v} (h : Holds C b T i cm salt G v) (hi : i ∉ C) (st : (b.sec (i, cm)).stage = 4) (sid : (b.sec (i, cm)).sid ≠ none) (m : i ∈ G)
    (small : #G ≤ Γ.ρ.m) (F) : val (world C 5 z u H) V (fetch C i cm (.mask salt G)) F ((b, T), s) = F (v, (b, T), s) := by
  rw [val_fetch]; unfold Holds at h
  split at h
  · next c => rw [if_pos c, if_pos ⟨hi, st, m, c, small⟩, ro_some _ h, mean_pure]
  · next c => obtain ⟨x, e, e'⟩ := h; rw [if_neg c, if_pos ⟨hi, sid, c⟩, ro_some _ e, mean_pure, ro_some _ e', mean_pure]
theorem each_held {Q τ : Type} {A : Q → Type} {h : Host A τ} {t : τ} {l : ℕ} {f : Fin l → Prog Q A α} {a : Fin l → α} (e : ∀ i F, val h V (f i) F t = F (a i, t)) (F) :
    val h V (each l f) F t = F (a, t) := by
  induction l with
  | zero => exact (val_pure _).trans (congrArg (fun v => F (v, t)) (Subsingleton.elim ..))
  | succ l ih => rw [each_succ, val_seq, e, val_seq, ih fun i => e i.succ, val_pure]; exact congrArg (fun v => F (v, t)) (Fin.cons_self_tail a)
theorem across_held [Fintype ι] {Q τ : Type} {A : Q → Type} {h : Host A τ} {t : τ} {f : ι → Prog Q A α} {a : ι → α} (e : ∀ i F, val h V (f i) F t = F (a i, t)) (F) :
    val h V (across f) F t = F (a, t) := by
  rw [across, val_map, each_held fun i => e _]; exact congrArg (fun v => F (v, t)) (funext fun i => by simp)

/-! ## Early reads -/
/-- The value does not fall below its mean after a read. -/
def Early (g : Safe π Γ R₀ × σ → ℝ≥0∞) : Prop := ∀ (y : Low π Γ R₀) b T s, Firm y → mean (ro Low.law y T) (fun r => g ((b, r.2), s)) ≤ g ((b, T), s)
variable (C z u H b s) in
/-- The program only reads, and its result meets `P`. -/
def Reads (f : Code π D R α) (P : α → Table π Γ R₀ → Prop) : Prop := ∀ (G : α × Safe π Γ R₀ × σ → ℝ≥0∞) g, Early g → ∀ T,
  (∀ a T', Grows T T' → P a T' → G (a, (b, T'), s) ≤ g ((b, T'), s)) → val (world C 5 z u H) early₁ f G ((b, T), s) ≤ g ((b, T), s)
theorem early_false : early₁ false = 0 := ind_neg (by simp)
theorem Reads.pure {a : α} {P : α → Table π Γ R₀ → Prop} (h : ∀ T, P a T) : Reads C z u H b s (pure a) P := fun _ _ _ T e => (val_pure _).trans_le (e a T (fun _ _ _ => id) (h T))
theorem ro_holds {y} {r} (hr : r ∈ (ro (Low.law (π := π) (Γ := Γ) (R₀ := R₀)) y T).support) : r.2 y = some r.1 := by rw [(mem_ro _ hr).1, update_self]
theorem Reads.fetch (i cm salt G) : Reads C z u H b s (fetch C i cm (.mask salt G)) fun v T => Holds C b T i cm salt G v := fun F g ea T e => by
  rw [val_fetch]
  split <;> split <;> try exact early_false.trans_le zero_le
  · next c _ => exact (mean_mono _ fun r hr => e _ _ (.ro hr) ((if_pos c).mpr (ro_holds hr))).trans (ea _ _ _ _ trivial)
  · next c _ =>
    refine (mean_mono _ fun r hr => (mean_mono _ fun r' hr' => e _ _ (fun y v f x => Grows.ro hr' y v f (Grows.ro hr y v f x)) ?_).trans
      (ea (.pub (.mask salt G r.1)) _ _ _ trivial)).trans (ea (rootPoint b i cm G) _ _ _ trivial)
    exact (if_neg c).mpr ⟨r.1, Grows.ro hr' _ _ trivial (ro_holds hr), ro_holds hr'⟩
theorem Reads.each {l : ℕ} {f : Fin l → Code π D R α} {P : Fin l → α → Table π Γ R₀ → Prop} (h : ∀ i, Reads C z u H b s (f i) (P i))
    (mono : ∀ i a T T', P i a T → Grows T T' → P i a T') : Reads C z u H b s (each l f) fun v T => ∀ i, P i (v i) T := by
  induction l with
  | zero => exact .pure fun _ i => i.elim0
  | succ l ih =>
    intro G g ea T e
    rw [each_succ, val_seq]
    refine h 0 _ g ea T fun a T₁ g₁ p => ?_
    rw [val_seq]
    refine ih (fun i => h i.succ) (fun i => mono i.succ) _ g ea T₁ fun v T₂ g₂ q => (val_pure _).trans_le ?_
    exact e _ _ (fun y v f x => g₂ y v f (g₁ y v f x)) fun i => Fin.cases (mono 0 _ _ _ p g₂) q i

/-! ## Fresh reads -/
/-- Reads of distinct empty cells give uniform values and change no other cell. -/
theorem each_fresh {l : ℕ} {P : Fin l → Prop} {i : Fin l → Party Γ.ρ} {cm : Fin l → Dig} {G : Fin l → Finset (Party Γ.ρ)} {sid salt : Dig}
    (apart : ∀ x, P x → Disjoint (G x) C ∧ (b.sec (i x, cm x)).sid = some sid) (inj : ∀ x y, P x → P y → G x = G y → x = y) (W : Table π Γ R₀)
    (new : ∀ x, P x → W (.cell sid (.mask salt (G x))) = none) (F : (Fin l → Residue) × Safe π Γ R₀ × σ → ℝ≥0∞) (g : (Fin l → Residue) → ℝ≥0∞)
    (e : ∀ w W', (∀ sid' ≠ sid, ∀ y, W' (.cell sid' y) = W (.cell sid' y)) → F (fun x => if P x then w x else 0, (b, patch W' T), s) ≤ g w) :
    val (world C 5 z u H) early₁ (each l fun x => if P x then fetch C (i x) (cm x) (.mask salt (G x)) else pure 0) F ((b, patch W T), s) ≤ mean (each l fun _ => Common.unif Residue) g := by
  induction l generalizing W with
  | zero => exact (val_pure _).trans_le (le_mean _ fun w _ => (congrArg (fun v => F (v, _)) (Subsingleton.elim ..)).trans_le (e w W fun _ _ _ => rfl))
  | succ l ih =>
    have rest (v : Residue) (W₁ : Table π Γ R₀) (same : ∀ y, y ≠ .cell sid (.mask salt (G 0)) ∨ ¬ P 0 → W₁ y = W y) : val (world C 5 z u H) early₁
        (each l fun x => if P x.succ then fetch C (i x.succ) (cm x.succ) (.mask salt (G x.succ)) else pure 0)
        (fun r => F (Fin.cons (if P 0 then v else 0) r.1, r.2)) ((b, patch W₁ T), s) ≤ mean (each l fun _ => Common.unif Residue) fun w => g (Fin.cons v w) := by
      refine ih (fun x => apart x.succ) (fun x y p q c => Fin.succ_injective _ (inj _ _ p q c)) W₁ (fun x p => (same _ ?_).trans (new _ p)) _ _ fun w W' c => ?_
      · by_contra! d; exact Fin.succ_ne_zero x (inj _ _ p d.2 (by simpa using d.1))
      · refine (congrArg (fun v => F (v, _)) (funext fun x => by cases x using Fin.cases <;> rfl)).trans_le (e _ W' fun sid' n y => (c sid' n y).trans (same _ (.inl ?_)))
        simp [n]
    rw [each_succ, val_seq, each_succ, mean_bind']
    simp only [val_seq, val_pure, mean_bind', mean_pure']
    by_cases p : P 0
    · have e₀ : patch W T (.cell sid (.mask salt (G 0))) = none := (if_pos trivial).trans (new 0 p)
      rw [if_pos p, val_fetch, if_pos (apart 0 p).1, (apart 0 p).2, Option.getD_some, ro_none _ e₀, mean_map]
      split
      · refine mean_mono _ fun v _ => le_trans (le_of_eq ?_) (rest v (update W (.cell sid (.mask salt (G 0))) (some v)) fun y c => update_of_ne (c.resolve_right (not_not.2 p)) ..)
        rw [if_pos p]
        refine congrArg (fun t => val _ _ _ _ ((b, t), s)) (funext fun y => ?_)
        by_cases c : y = .cell sid (.mask salt (G 0))
        · subst c; simp [patch, Masked]
        · simp [patch, update_of_ne c]
      · exact early_false.trans_le zero_le
    · rw [if_neg p, val_pure]
      exact le_mean _ fun v _ => le_trans (by rw [if_neg p]) (rest v W fun _ _ => rfl)

end Glaze.Game.Generated.Plants.Masking
