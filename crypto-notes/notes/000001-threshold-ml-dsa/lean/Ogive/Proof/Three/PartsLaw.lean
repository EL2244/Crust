import Ogive.Proof.Three.BaseCalls
import Common.Tools.Given
/-! # The draws of a hidden group, read in parts -/
noncomputable section
namespace Ogive.Three.Proof.PartsStep
open Classical Function Common Common.Hop
open scoped ENNReal
variable {Γ : Setting} {α β : Type}

theorem split_law (p : PMF α) (q : PMF β) (E : α → Prop) (E' : β → Prop) (bad : α × β → Prop) (hb : ∀ x, bad x ↔ ¬ E x.1 ∨ ¬ E' x.2) (f : PMF Bool)
    (hf : f = (p.bind fun a => q.bind fun b => .pure (a, b)).map fun x => decide (bad x)) (φ : α × β → ℝ≥0∞) :
    mean f (fun b => mean (given (p.bind fun a => q.bind fun b => .pure (a, b)) bad) fun j => mean (given p E) fun c => mean (given q E') fun x =>
      φ (if b then j else (c, x))) = mean p fun a => mean q fun b => φ (a, b) := by
  set r := p.bind fun a => q.bind fun b => PMF.pure (a, b) with hr
  have mr (ψ : α × β → ℝ≥0∞) : mean r ψ = mean p fun a => mean q fun b => ψ (a, b) := by simp only [hr, mean_bind, mean_pure]
  have two (X Y : ℝ≥0∞) : mean f (fun b => if b then X else Y) = r.toOuterMeasure {x | bad x} * X + r.toOuterMeasure {x | ¬ bad x} * Y := by
    rw [hf, mean_map, ← mean_ind, ← mean_ind, ← mean_mul_const, ← mean_mul_const, ← mean_add]
    exact mean_congr _ fun x _ => by by_cases h : bad x <;> simp [h]
  have good : r.toOuterMeasure {x | ¬ bad x} = p.toOuterMeasure {a | E a} * q.toOuterMeasure {b | E' b} := by
    rw [← mean_ind, ← mean_ind, ← mean_ind, mr, ← mean_mul_const]
    refine mean_congr _ fun a _ => ?_
    rw [← mean_mul]
    exact mean_congr _ fun b _ => by rw [← ind_and]; exact ind_congr (by rw [hb]; tauto)
  have e (b : Bool) : (mean (given r bad) fun j => mean (given p E) fun c => mean (given q E') fun x => φ (if b then j else (c, x))) =
      if b then mean (given r bad) φ else mean (given p E) fun c => mean (given q E') fun x => φ (c, x) := by cases b <;> simp
  simp only [e]
  rw [two, good, mul_mean_given, mul_comm (p.toOuterMeasure _), mul_assoc, mul_mean_given, ← mean_mul, mr, ← mean_add]
  refine mean_congr _ fun a _ => ?_
  by_cases h : E a
  · rw [if_pos h, mul_mean_given, ← mean_add]
    exact mean_congr _ fun b _ => by by_cases h' : E' b <;> simp [hb, h, h']
  · rw [if_neg h, mul_zero, add_zero]
    exact mean_congr _ fun b _ => by simp [hb, h]
/-- The four parts give coins and noise. -/
theorem parts_law (ev : Bool) (A : Mat) (y : Spot Γ) (φ : Γ.D.Coins × Option Γ.D.Noise → ℝ≥0∞) :
    mean (Cell.law ev (.fail A y)) (fun b => mean (Cell.law ev (.junk A y)) fun j => mean (Cell.law ev (.coins A y)) fun c => mean (Cell.law ev (.noise y)) fun x =>
      φ (if b then j else (c, x))) = mean Γ.D.coins fun a => mean Γ.D.noise fun b => φ (a, b) :=
  split_law Γ.D.coins Γ.D.noise _ _ _ (fun x => by simp) _ (by
    show (Γ.D.coins.bind fun a => Γ.D.noise.bind fun b => PMF.pure _) = _
    simp only [PMF.map_bind, PMF.pure_map, true_and]
    congr!) φ
variable (A : Mat)
/-- Nonce and noise of a hidden group are read from the parts. -/
def route : (z : Cell Γ) → L Γ z.Ans
  | .str pid G x => hidden A pid G .split x
  | z => cell z
/-- The cells that are no parts. -/
def Whole : Cell Γ → Prop | .fail .. | .junk .. | .coins .. | .noise _ => False | _ => True
abbrev nonceAt (y : Spot Γ) : Cell Γ := .str y.1 y.2.1 (.nonce y.2.2.1 y.2.2.2)
abbrev noiseAt (y : Spot Γ) : Cell Γ := .str y.1 y.2.1 (.noise y.2.2.1 y.2.2.2)
/-- Coins and noise from the parts. -/
def joined (b : Bool) (j : Γ.D.Coins × Option Γ.D.Noise) (c : Γ.D.Coins) (x : Option Γ.D.Noise) : Γ.D.Coins × Option Γ.D.Noise := if b then j else (c, x)
/-- Both tables are empty at a spot, or both are filled with values that fit. -/
def Fits (T T' : Drawn Γ) (y : Spot Γ) : Prop :=
  (T (nonceAt y) = none ∧ T (noiseAt y) = none ∧ T' (.fail A y) = none ∧ T' (.junk A y) = none ∧ T' (.coins A y) = none ∧ T' (.noise y) = none) ∨
  ∃ b j c x, T' (.fail A y) = some b ∧ T' (.junk A y) = some j ∧ T' (.coins A y) = some c ∧ T' (.noise y) = some x ∧
    T (nonceAt y) = some (joined b j c x).1 ∧ T (noiseAt y) = some (joined b j c x).2
def Rel (T T' : Drawn Γ) : Prop := (∀ y, Fits A T T' y) ∧ ∀ z, Whole z → (∀ y, z ≠ nonceAt y ∧ z ≠ noiseAt y) → T z = T' z
variable {A} {ev : Bool} {T T' : Drawn Γ}
theorem Rel.fill (h : Rel A T T') (y : Spot Γ) (b j c x) : Rel A
    (update (update T (nonceAt y) (some (joined b j c x).1)) (noiseAt y) (some (joined b j c x).2))
    (update (update (update (update T' (.fail A y) (some b)) (.junk A y) (some j)) (.coins A y) (some c)) (.noise y) (some x)) := by
  refine ⟨fun y' => ?_, fun z w k => ?_⟩
  · by_cases e : y' = y
    · subst e
      refine .inr ⟨b, j, c, x, ?_, ?_, ?_, update_self .., ?_, update_self ..⟩
      · rw [update_of_ne (by simp), update_of_ne (by simp), update_of_ne (by simp), update_self]
      · rw [update_of_ne (by simp), update_of_ne (by simp), update_self]
      · rw [update_of_ne (by simp), update_self]
      · rw [update_of_ne (by simp), update_self]
    · have a : nonceAt y' ≠ nonceAt y := fun k => e (by simp only [nonceAt, Cell.str.injEq, Use.nonce.injEq] at k; ext <;> simp [k])
      have a' : noiseAt y' ≠ noiseAt y := fun k => e (by simp only [noiseAt, Cell.str.injEq, Use.noise.injEq] at k; ext <;> simp [k])
      have n : nonceAt y' ≠ noiseAt y := by simp
      have n' : noiseAt y' ≠ nonceAt y := by simp
      unfold Fits
      simp only [update_of_ne a, update_of_ne a', update_of_ne n, update_of_ne n', ne_eq, Cell.fail.injEq, Cell.junk.injEq, Cell.coins.injEq, Cell.noise.injEq, e,
        and_false, not_false_eq_true, update_of_ne, reduceCtorEq]
      exact h.1 y'
  · have (z' : Cell Γ) (o : ¬ Whole z') : z ≠ z' := fun e => o (e ▸ w)
    rw [update_of_ne (k y).2, update_of_ne (k y).1, update_of_ne (this _ id), update_of_ne (this _ id), update_of_ne (this _ id), update_of_ne (this _ id)]
    exact h.2 z w k
theorem Rel.plain (h : Rel A T T') {z : Cell Γ} (w : Whole z) (k : ∀ y, z ≠ nonceAt y ∧ z ≠ noiseAt y) (v : z.Ans) :
    Rel A (update T z (some v)) (update T' z (some v)) := by
  refine ⟨fun y => ?_, fun z' w' k' => ?_⟩
  · have (z' : Cell Γ) (o : ¬ Whole z') : z' ≠ z := fun e => o (e ▸ w)
    unfold Fits
    rw [update_of_ne (k y).1.symm, update_of_ne (k y).2.symm, update_of_ne (this _ id), update_of_ne (this _ id), update_of_ne (this _ id), update_of_ne (this _ id)]
    exact h.1 y
  · by_cases e : z' = z
    · subst e; rw [update_self, update_self]
    · rw [update_of_ne e, update_of_ne e]; exact h.2 z' w' k'
theorem fill_true (p : L Γ Bool) {z : Cell Γ} (h : T z = none) :
    lazy (Cell.law ev) p T true = mean (z.law ev) fun v => lazy (Cell.law ev) p (update T z (some v)) true := by
  rw [← fill p h]; exact bind_true _ _
/-- At an empty spot both sides may be filled first. -/
theorem fill_spot (p p' : L Γ Bool) (h : Rel A T T') (y : Spot Γ)
    (k : ∀ T T', Rel A T T' → T (nonceAt y) ≠ none → lazy (Cell.law ev) p' T' true = lazy (Cell.law ev) p T true) :
    lazy (Cell.law ev) p' T' true = lazy (Cell.law ev) p T true := by
  rcases h.1 y with ⟨a, b, c, d, e, f⟩ | ⟨_, _, _, _, _, _, _, _, a, _⟩
  · rw [fill_true p a, fill_true p' c]
    have l (v) : lazy (Cell.law ev) p (update T (nonceAt y) (some v)) true = mean Γ.D.noise fun x =>
        lazy (Cell.law ev) p (update (update T (nonceAt y) (some v)) (noiseAt y) (some x)) true :=
      fill_true p ((update_of_ne (by simp) ..).trans b)
    simp only [l]
    refine Eq.trans (mean_congr _ fun b _ => ?_) (parts_law ev A y fun u =>
      lazy (Cell.law ev) p (update (update T (nonceAt y) (some u.1)) (noiseAt y) (some u.2)) true)
    rw [fill_true p' (z := .junk A y) ((update_of_ne (by simp) ..).trans d)]
    refine mean_congr _ fun j _ => ?_
    rw [fill_true p' (z := .coins A y) ((update_of_ne (by simp) ..).trans ((update_of_ne (by simp) ..).trans e))]
    refine mean_congr _ fun c _ => ?_
    rw [fill_true p' (z := .noise y) ((update_of_ne (by simp) ..).trans ((update_of_ne (by simp) ..).trans ((update_of_ne (by simp) ..).trans f)))]
    refine mean_congr _ fun x _ => ?_
    exact k _ _ (h.fill y b j c x) (by rw [update_of_ne (by simp), update_self]; nofun)
  · exact k T T' h (by rw [a]; nofun)
theorem lazy_route (p : L Γ Bool) (w : Within Whole p) : ∀ T T', Rel A T T' → lazy (Cell.law ev) (p.via (route A)) T' true = lazy (Cell.law ev) p T true := by
  induction p with
  | ret a => exact fun _ _ _ => rfl
  | draw q k ih => exact fun T T' h => (bind_true _ _).trans ((congrArg _ (funext fun b => ih b (w b) T T' h)).trans (bind_true _ _).symm)
  | ask z k ih =>
    intro T T' h
    by_cases s : ∃ y, z = nonceAt y ∨ z = noiseAt y
    · obtain ⟨y, s⟩ := s
      refine fill_spot _ _ h y fun T T' h n => ?_
      obtain ⟨a, -⟩ | ⟨b, j, c, x, e₁, e₂, e₃, e₄, e₅, e₆⟩ := h.1 y
      · exact absurd a n
      rcases s with rfl | rfl
      · rw [lazy_ask_some _ e₅, ← ih _ (w.2 _) T T' h]
        show lazy _ (.ask (Cell.fail A y) _) T' true = _
        rw [lazy_ask_some _ e₁]
        cases b
        exacts [congrArg (· true) (lazy_ask_some _ e₃), congrArg (· true) (lazy_ask_some _ e₂)]
      · rw [lazy_ask_some _ e₆, ← ih _ (w.2 _) T T' h]
        show lazy _ (.ask (Cell.fail A y) _) T' true = _
        rw [lazy_ask_some _ e₁]
        cases b
        exacts [congrArg (· true) (lazy_ask_some _ e₄), congrArg (· true) (lazy_ask_some _ e₂)]
    · have s' (y) : z ≠ nonceAt y ∧ z ≠ noiseAt y := ⟨fun e => s ⟨y, .inl e⟩, fun e => s ⟨y, .inr e⟩⟩
      have r : route A z = cell z := by
        cases z with
        | str pid G x => cases x <;> first | rfl | exact absurd rfl (s' (pid, G, _, _)).1 | exact absurd rfl (s' (pid, G, _, _)).2
        | _ => rfl
      show lazy _ (route A z >>= fun v => (k v).via (route A)) T' true = _
      rw [r]
      show lazy _ (.ask z fun v => (k v).via (route A)) T' true = _
      have e := h.2 z w.1 s'
      cases t : T z with
      | some v => rw [lazy_ask_some _ t, lazy_ask_some _ (e ▸ t)]; exact ih v (w.2 v) T T' h
      | none =>
        rw [lazy_ask_none _ t, lazy_ask_none _ (e ▸ t), bind_true, bind_true]
        exact congrArg _ (funext fun v => ih v (w.2 v) _ _ (h.plain w.1 s' v))
end Ogive.Three.Proof.PartsStep
