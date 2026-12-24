import Model.QM.Coll2
namespace Skel.Q.Co
open Skel Skel.Dist Classical
set_option linter.unusedSectionVars false
variable {X Y Z B β : Type} [DecidableEq X] {uY : List Y} {zs : List X} {uB : List B}

theorem sq_two (p q : Rat) : (p - q) * (p - q) ≤ 2 * (p * p) + 2 * (q * q) := by
  have h := sqn (p + q)
  have e : 2 * (p * p) + 2 * (q * q) = (p - q) * (p - q) + (p + q) * (p + q) := by grind
  rw [e]; generalize (p - q) * (p - q) = u at *; generalize (p + q) * (p + q) = w at *; grind
theorem sq_split {τ : Rat} (hτ : 0 < τ) (a b : Rat) : (a + b) * (a + b) ≤ (τ + 1) * τ⁻¹ * (a * a) + (τ + 1) * (b * b) := by
  have e : τ * τ⁻¹ = 1 := Rat.mul_inv_cancel τ (by grind)
  have h := Rat.mul_nonneg (inv_nonneg' (Rat.le_of_lt hτ)) (sqn (a - τ * b))
  generalize τ⁻¹ = s at *
  have e2 : (τ + 1) * s * (a * a) + (τ + 1) * (b * b) = (a + b) * (a + b) + s * ((a - τ * b) * (a - τ * b)) := by grind
  rw [e2]; generalize (a + b) * (a + b) = u at *; generalize s * ((a - τ * b) * (a - τ * b)) = w at *; grind
theorem ite01_nonneg (p : Prop) [Decidable p] : (0 : Rat) ≤ if p then 1 else 0 := by split <;> decide

noncomputable def oth (zs : List X) (x : X) (D : Db X Y) : Rat := lsum zs fun z => if z = x ∨ D z = none then 0 else 1
def inL (φ : Y → Z) (zs : List X) (x : X) (D : Db X Y) (y : Y) : Prop := ∃ z ∈ zs, z ≠ x ∧ ∃ y', D z = some y' ∧ φ y' = φ y
noncomputable def ell (φ : Y → Z) (zs : List X) (x : X) (t : Rat) (D : Db X Y) (y : Y) : Rat :=
  if inL φ zs x D y ∧ oth zs x D ≤ t then 1 else 0
theorem ell_nonneg (φ : Y → Z) (x : X) (t : Rat) (D : Db X Y) (y : Y) : 0 ≤ ell φ zs x t D y := ite01_nonneg _

theorem oth_le_cnt (x : X) (D : Db X Y) (c : Option Y) : oth zs x D ≤ cnt zs (setAt D x c) := by
  unfold oth cnt
  refine lsum_le fun z _ => ?_
  by_cases e : z = x
  · rw [if_pos (Or.inl e)]; split <;> decide
  · rw [setAt_ne D c e]
    by_cases h : D z = none
    · rw [if_pos (Or.inr h), if_pos h]; exact Rat.le_refl
    · rw [if_neg (fun o => o.elim e h), if_neg h]; exact Rat.le_refl

theorem ell_mean (φ : Y → Z) (hne : uY ≠ []) {μ t : Rat} (hμ : ∀ y', (unif uY).E (fun y => if φ y = φ y' then 1 else 0) ≤ μ)
    (ht : 0 ≤ t) (x : X) (D : Db X Y) : (unif uY).E (ell φ zs x t D) ≤ t * μ := by
  obtain ⟨y0, _⟩ := List.exists_mem_of_ne_nil uY hne
  have μ0 : 0 ≤ μ := Rat.le_trans (E_nonneg _ fun y => ite01_nonneg _) (hμ y0)
  by_cases ho : oth zs x D ≤ t
  · let k : X → Y → Rat := fun z y => if z = x then 0 else (D z).elim 0 fun y' => if φ y = φ y' then 1 else 0
    have k0 : ∀ z y, 0 ≤ k z y := fun z y => by
      simp only [k]; split
      · exact Rat.le_refl
      · cases D z with
        | none => exact Rat.le_refl
        | some y' => exact ite01_nonneg _
    have h1 : (unif uY).E (ell φ zs x t D) ≤ (unif uY).E fun y => lsum zs fun z => k z y := E_mono _ fun y => by
      unfold ell
      by_cases hy : inL φ zs x D y ∧ oth zs x D ≤ t
      · rw [if_pos hy]
        obtain ⟨z, hz, hzx, y', e, e'⟩ := hy.1
        have h2 := le_lsum_of_mem (f := fun z => k z y) (fun z _ => k0 z y) hz
        have h3 : k z y = 1 := by simp only [k, if_neg hzx, e, Option.elim, if_pos e'.symm]
        simp only [h3] at h2; exact h2
      · rw [if_neg hy]; exact lsum_nonneg fun z _ => k0 z y
    rw [E_lsum] at h1
    have h2 : lsum zs (fun z => (unif uY).E (k z)) ≤ lsum zs fun z => (if z = x ∨ D z = none then (0 : Rat) else 1) * μ :=
      lsum_le fun z _ => by
        by_cases e : z = x
        · have : k z = fun _ => 0 := funext fun y => by simp only [k, if_pos e]
          rw [this, E_zero, if_pos (Or.inl e), Rat.zero_mul]; exact Rat.le_refl
        · cases h : D z with
          | none =>
            have : k z = fun _ => 0 := funext fun y => by simp only [k, if_neg e, h, Option.elim]
            rw [this, E_zero, if_pos (Or.inr rfl), Rat.zero_mul]; exact Rat.le_refl
          | some y' =>
            have : k z = fun y => if φ y = φ y' then 1 else 0 := funext fun y => by simp only [k, if_neg e, h, Option.elim]
            rw [this, if_neg (fun o => o.elim e (fun o => nomatch o)), Rat.one_mul]; exact hμ y'
    rw [lsum_mul_right] at h2
    exact Rat.le_trans h1 (Rat.le_trans h2 (Rat.mul_le_mul_of_nonneg_right ho μ0))
  · have : ell φ zs x t D = fun _ => 0 := funext fun y => if_neg fun h => ho h.2
    rw [this, E_zero]; exact Rat.mul_nonneg ht μ0

theorem col_inL {φ : Y → Z} {x : X} {D : Db X Y} {c c' : Option Y} (h : col φ zs (setAt D x c)) (h' : ¬ col φ zs (setAt D x c')) :
    ∃ y, c = some y ∧ inL φ zs x D y := by
  obtain ⟨z, hz, z', hz', hd, y, y', e, e', ep⟩ := h
  by_cases a : z = x
  · subst a
    rw [setAt_self] at e; rw [setAt_ne D c (Ne.symm hd)] at e'
    exact ⟨y, e, z', hz', Ne.symm hd, y', e', ep.symm⟩
  · rw [setAt_ne D c a] at e
    by_cases b : z' = x
    · subst b
      rw [setAt_self] at e'
      exact ⟨y', e', z, hz, a, y, e, ep⟩
    · rw [setAt_ne D c b] at e'
      exact absurd ⟨z, hz, z', hz', hd, y, y', by rw [setAt_ne D c' a]; exact e, by rw [setAt_ne D c' b]; exact e', ep⟩ h'

def line (uY : List Y) (x : X) (f : Db X Y → Rat) (D : Db X Y) : Rat := (cell uY).E fun c => f (setAt D x c) * f (setAt D x c)
theorem line_nonneg (x : X) (f : Db X Y → Rat) (D : Db X Y) : 0 ≤ line uY x f D := E_nonneg _ fun _ => sqn _
theorem M_line (hne : uY ≠ []) {x : X} (hx : x ∈ zs) (f : Db X Y → Rat) :
    (M uY zs).E (line uY x f) = (M uY zs).E fun D => f D * f D := (M_resample hne hx fun D => f D * f D).symm

namespace St
variable (S : St X Y B β zs uB) (φ : Y → Z)
def srcW (uY : List Y) (G : B → Db X Y → Rat) (o : β) (b : B) (D : Db X Y) (y : Y) : Rat :=
  (S.src o b (some y)).elim 0 fun b' => line uY (S.xB b) (G b') D
theorem srcW_nonneg (G : B → Db X Y → Rat) (o : β) (b : B) (D : Db X Y) (y : Y) : 0 ≤ S.srcW uY G o b D y := by
  unfold srcW
  cases S.src o b (some y) with
  | none => exact Rat.le_refl
  | some b' => exact line_nonneg _ _ _
theorem sel_set (G : B → Db X Y → Rat) (o : β) (b : B) (D : Db X Y) (c : Option Y) :
    S.sel uY G o b (setAt D (S.xB b) c) = (S.src o b c).elim 0 fun b' => Sc uY (fun c' => G b' (setAt D (S.xB b) c')) c := by
  unfold sel
  rw [setAt_self]
  cases S.src o b c with
  | none => rfl
  | some b' => exact Sx_set _ _ _

theorem point (hne : uY ≠ []) {t : Rat} {G : B → Db X Y → Rat} (hG : ∀ b D, G b D ≠ 0 → ¬ col φ zs D ∧ cnt zs D ≤ t)
    (o : β) (b : B) (D : Db X Y) (c : Option Y) :
    icol φ zs (setAt D (S.xB b) c) * (S.app uY G o b (setAt D (S.xB b) c) * S.app uY G o b (setAt D (S.xB b) c)) ≤
      c.elim 0 fun y => ell φ zs (S.xB b) t D y * (8 * S.srcW uY G o b D y + 8 * line uY (S.xB b) (S.sel uY G o b) D) := by
  have r0 : (0 : Rat) ≤ c.elim 0 fun y =>
      ell φ zs (S.xB b) t D y * (8 * S.srcW uY G o b D y + 8 * line uY (S.xB b) (S.sel uY G o b) D) := by
    cases c with
    | none => exact Rat.le_refl
    | some y => exact Rat.mul_nonneg (ell_nonneg ..) (Rat.add_nonneg (Rat.mul_nonneg (by decide) (S.srcW_nonneg ..))
        (Rat.mul_nonneg (by decide) (line_nonneg ..)))
  have ea : S.app uY G o b (setAt D (S.xB b) c) = Sc uY (fun c' => S.sel uY G o b (setAt D (S.xB b) c')) c := Sx_set _ _ _
  by_cases hc : col φ zs (setAt D (S.xB b) c)
  · by_cases hz : ∀ b' c', G b' (setAt D (S.xB b) c') = 0
    · have : (fun c' => S.sel uY G o b (setAt D (S.xB b) c')) = fun _ => 0 := funext fun c' => by
        rw [sel_set]
        cases S.src o b c' with
        | none => rfl
        | some b' =>
          have : (fun c'' => G b' (setAt D (S.xB b) c'')) = fun _ => 0 := funext fun c'' => hz b' c''
          show Sc uY (fun c'' => G b' (setAt D (S.xB b) c'')) c' = 0
          rw [this]; exact Sc_zero c'
      rw [ea, this, Sc_zero, Rat.mul_zero, Rat.mul_zero]; exact r0
    · obtain ⟨b0, hb0⟩ := Classical.not_forall.1 hz
      obtain ⟨c0, hc0⟩ := Classical.not_forall.1 hb0
      obtain ⟨n0, t0⟩ := hG _ _ hc0
      obtain ⟨y, rfl, hy⟩ := col_inL hc n0
      have l1 : ell φ zs (S.xB b) t D y = 1 := if_pos ⟨hy, Rat.le_trans (oth_le_cnt _ D c0) t0⟩
      have i1 : icol φ zs (setAt D (S.xB b) (some y)) = 1 := if_pos hc
      have g0 : ∀ b', G b' (setAt D (S.xB b) (some y)) = 0 := fun b' =>
        Classical.byContradiction fun h => (hG _ _ h).1 hc
      have p1 : S.sel uY G o b (setAt D (S.xB b) (some y)) * S.sel uY G o b (setAt D (S.xB b) (some y)) ≤
          4 * S.srcW uY G o b D y := by
        rw [sel_set]; unfold srcW
        cases S.src o b (some y) with
        | none => show (0 : Rat) * 0 ≤ 4 * 0; decide +kernel
        | some b' =>
          have w := wip_sq hne fun c' => G b' (setAt D (S.xB b) c')
          show (G b' (setAt D (S.xB b) (some y)) - wip uY fun c' => G b' (setAt D (S.xB b) c')) *
            (G b' (setAt D (S.xB b) (some y)) - wip uY fun c' => G b' (setAt D (S.xB b) c')) ≤ 4 * line uY (S.xB b) (G b') D
          rw [g0]; unfold line
          generalize wip uY (fun c' => G b' (setAt D (S.xB b) c')) = a at *
          have e : (0 - a) * (0 - a) = a * a := by grind
          rw [e]; exact w
      have p2 : wip uY (fun c' => S.sel uY G o b (setAt D (S.xB b) c')) * wip uY (fun c' => S.sel uY G o b (setAt D (S.xB b) c')) ≤
          4 * line uY (S.xB b) (S.sel uY G o b) D := wip_sq hne _
      have p3 := sq_two (S.sel uY G o b (setAt D (S.xB b) (some y))) (wip uY fun c' => S.sel uY G o b (setAt D (S.xB b) c'))
      rw [ea, i1, Rat.one_mul]
      show (S.sel uY G o b (setAt D (S.xB b) (some y)) - wip uY fun c' => S.sel uY G o b (setAt D (S.xB b) c')) *
        (S.sel uY G o b (setAt D (S.xB b) (some y)) - wip uY fun c' => S.sel uY G o b (setAt D (S.xB b) c')) ≤
        ell φ zs (S.xB b) t D y * (8 * S.srcW uY G o b D y + 8 * line uY (S.xB b) (S.sel uY G o b) D)
      rw [l1, Rat.one_mul]
      generalize S.sel uY G o b (setAt D (S.xB b) (some y)) = p at *
      generalize wip uY (fun c' => S.sel uY G o b (setAt D (S.xB b) c')) = q at *
      generalize (p - q) * (p - q) = u at *
      generalize p * p = pp at *
      generalize q * q = qq at *
      generalize S.srcW uY G o b D y = A at *
      generalize line uY (S.xB b) (S.sel uY G o b) D = Bv at *
      clear hG hz hb0 hc0 r0 ea g0
      grind
  · have i0 : icol φ zs (setAt D (S.xB b) c) = 0 := if_neg hc
    rw [i0, Rat.zero_mul]; exact r0

theorem ar_term {a e l tm : Rat} (h : e ≤ tm) (hl : 0 ≤ l) : (1 / 2) * (0 + (8 * a + e * (8 * l))) ≤ 4 * a + 4 * tm * l := by
  have := Rat.mul_le_mul_of_nonneg_right h hl
  have e1 : (1 / 2) * (0 + (8 * a + e * (8 * l))) = 4 * a + 4 * (e * l) := by grind
  have e2 : 4 * tm * l = 4 * (tm * l) := by grind
  rw [e1, e2]; generalize e * l = x at *; generalize tm * l = y at *; grind

theorem term (hne : uY ≠ []) {μ t : Rat} (hμ : ∀ y', (unif uY).E (fun y => if φ y = φ y' then 1 else 0) ≤ μ) (ht : 0 ≤ t)
    {G : B → Db X Y → Rat} (hG : ∀ b D, G b D ≠ 0 → ¬ col φ zs D ∧ cnt zs D ≤ t) (o : β) (b : B) :
    ((M uY zs).E fun D => icol φ zs D * (S.app uY G o b D * S.app uY G o b D)) ≤
      4 * ((M uY zs).E fun D => (unif uY).E fun y => ell φ zs (S.xB b) t D y * S.srcW uY G o b D y) +
      4 * (t * μ) * (M uY zs).E fun D => S.sel uY G o b D * S.sel uY G o b D := by
  rw [M_resample hne (S.mem b), ← M_line hne (S.mem b), ← E_mul_left, ← E_mul_left, ← E_add]
  refine E_mono _ fun D => Rat.le_trans (E_mono _ fun c => S.point φ hne hG o b D c) ?_
  rw [E_cell]
  have e : ((unif uY).E fun y => ell φ zs (S.xB b) t D y * (8 * S.srcW uY G o b D y + 8 * line uY (S.xB b) (S.sel uY G o b) D)) =
      8 * ((unif uY).E fun y => ell φ zs (S.xB b) t D y * S.srcW uY G o b D y) +
        (unif uY).E (ell φ zs (S.xB b) t D) * (8 * line uY (S.xB b) (S.sel uY G o b) D) := by
    rw [← E_mul_left, ← E_mul_right, ← E_add]
    exact E_congr _ fun y => by grind
  show (1 / 2) * (0 + (unif uY).E fun y =>
    ell φ zs (S.xB b) t D y * (8 * S.srcW uY G o b D y + 8 * line uY (S.xB b) (S.sel uY G o b) D)) ≤ _
  rw [e]
  exact ar_term (ell_mean φ hne hμ ht _ D) (line_nonneg ..)

theorem src_sum (hne : uY ≠ []) {μ t : Rat} (hμ : ∀ y', (unif uY).E (fun y => if φ y = φ y' then 1 else 0) ≤ μ) (ht : 0 ≤ t)
    (G : B → Db X Y → Rat) :
    lsum S.lo (fun o => lsum uB fun b => (M uY zs).E fun D => (unif uY).E fun y => ell φ zs (S.xB b) t D y * S.srcW uY G o b D y) ≤
      t * μ * NN uY zs uB G := by
  have e1 : lsum S.lo (fun o => lsum uB fun b => (M uY zs).E fun D => (unif uY).E fun y =>
      ell φ zs (S.xB b) t D y * S.srcW uY G o b D y) = (M uY zs).E fun D => (unif uY).E fun y =>
        lsum S.lo fun o => lsum uB fun b => ell φ zs (S.xB b) t D y * S.srcW uY G o b D y := by
    simp only [E_lsum]
  have e2 : ((M uY zs).E fun D => (unif uY).E fun y => lsum uB fun b => ell φ zs (S.xB b) t D y * line uY (S.xB b) (G b) D) =
      lsum uB fun b => (M uY zs).E fun D => (unif uY).E (ell φ zs (S.xB b) t D) * line uY (S.xB b) (G b) D := by
    simp only [E_lsum, E_mul_right]
  have h1 : ((M uY zs).E fun D => (unif uY).E fun y =>
        lsum S.lo fun o => lsum uB fun b => ell φ zs (S.xB b) t D y * S.srcW uY G o b D y) ≤
      (M uY zs).E fun D => (unif uY).E fun y => lsum uB fun b => ell φ zs (S.xB b) t D y * line uY (S.xB b) (G b) D :=
    E_mono _ fun D => E_mono _ fun y => by
      refine Rat.le_trans (le_of_eq' (lsum_congr fun o _ => lsum_congr fun b _ => ?_))
        (S.sub (fun _ => some y) (fun b => ell φ zs (S.xB b) t D y * line uY (S.xB b) (G b) D)
          fun b => Rat.mul_nonneg (ell_nonneg ..) (line_nonneg ..))
      unfold srcW
      cases h : S.src o b (some y) with
      | none => exact Rat.mul_zero _
      | some b' =>
        show ell φ zs (S.xB b) t D y * line uY (S.xB b) (G b') D = ell φ zs (S.xB b') t D y * line uY (S.xB b') (G b') D
        rw [S.cons o b _ b' h]
  rw [e1]
  refine Rat.le_trans h1 ?_
  rw [e2]; unfold NN
  rw [← lsum_mul_left]
  refine lsum_le fun b _ => ?_
  rw [← M_line hne (S.mem b), ← E_mul_left]
  exact E_mono _ fun D => Rat.mul_le_mul_of_nonneg_right (ell_mean φ hne hμ ht _ D) (line_nonneg ..)

theorem ar_part {s a b tm n : Rat} (h : s ≤ 4 * a + 4 * tm * b) (ha : a ≤ tm * n) (hb : b ≤ n) (h0 : 0 ≤ tm) : s ≤ 8 * tm * n := by
  have := Rat.mul_le_mul_of_nonneg_left hb h0
  have e1 : 4 * tm * b = 4 * (tm * b) := by grind
  have e2 : 8 * tm * n = 8 * (tm * n) := by grind
  rw [e1] at h; rw [e2]; generalize tm * b = x at *; generalize tm * n = y at *; grind

theorem fresh (hne : uY ≠ []) {μ t : Rat} (hμ : ∀ y', (unif uY).E (fun y => if φ y = φ y' then 1 else 0) ≤ μ) (ht : 0 ≤ t)
    {G : B → Db X Y → Rat} (hG : ∀ b D, G b D ≠ 0 → ¬ col φ zs D ∧ cnt zs D ≤ t) :
    lsum S.lo (fun o => CC φ uY zs uB (S.app uY G o)) ≤ 8 * (t * μ) * NN uY zs uB G := by
  obtain ⟨y0, _⟩ := List.exists_mem_of_ne_nil uY hne
  have μ0 : 0 ≤ μ := Rat.le_trans (E_nonneg _ fun y => ite01_nonneg _) (hμ y0)
  have h1 : lsum S.lo (fun o => CC φ uY zs uB (S.app uY G o)) ≤ lsum S.lo fun o => lsum uB fun b =>
      4 * ((M uY zs).E fun D => (unif uY).E fun y => ell φ zs (S.xB b) t D y * S.srcW uY G o b D y) +
      4 * (t * μ) * (M uY zs).E fun D => S.sel uY G o b D * S.sel uY G o b D :=
    lsum_le fun o _ => lsum_le fun b _ => S.term φ hne hμ ht hG o b
  simp only [lsum_add, lsum_mul_left] at h1
  exact ar_part h1 (S.src_sum φ hne hμ ht G) (S.sel_N hne G) (Rat.mul_nonneg ht μ0)

theorem app_add (F G : B → Db X Y → Rat) (o : β) (b : B) (D : Db X Y) :
    S.app uY (fun b D => F b D + G b D) o b D = S.app uY F o b D + S.app uY G o b D := by
  have e : S.sel uY (fun b D => F b D + G b D) o b = fun D => S.sel uY F o b D + S.sel uY G o b D := funext fun D => by
    unfold sel
    cases S.src o b (D (S.xB b)) with
    | none => exact (Rat.add_zero 0).symm
    | some b' => exact congrFun (Sx_add (F b') (G b')) D
  unfold app
  rw [e]; exact congrFun (Sx_add _ _) D
end St

theorem ar_fin {s a b c n n' τ e : Rat} (hτ : 0 < τ) (h : s ≤ (τ + 1) * τ⁻¹ * a + (τ + 1) * b) (ha : a ≤ c) (hb : b ≤ 8 * e * n')
    (hn : n' ≤ n) (he : 0 ≤ e) : s ≤ (τ + 1) * (τ⁻¹ * c + 8 * e * n) := by
  have t1 : 0 ≤ τ + 1 := by grind
  have a1 := Rat.mul_le_mul_of_nonneg_left ha (Rat.mul_nonneg t1 (inv_nonneg' (Rat.le_of_lt hτ)))
  have b0 := Rat.mul_le_mul_of_nonneg_left hn (Rat.mul_nonneg (by decide : (0 : Rat) ≤ 8) he)
  have b1 := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans hb b0) t1
  have e1 : (τ + 1) * (τ⁻¹ * c + 8 * e * n) = (τ + 1) * τ⁻¹ * c + (τ + 1) * (8 * e * n) := by grind
  rw [e1]
  generalize (τ + 1) * τ⁻¹ * a = x1 at *
  generalize (τ + 1) * τ⁻¹ * c = x2 at *
  generalize (τ + 1) * b = y1 at *
  generalize (τ + 1) * (8 * e * n) = y2 at *
  grind

theorem St.app_C (S : St X Y B β zs uB) (φ : Y → Z) (hne : uY ≠ []) {μ τ t : Rat}
    (hμ : ∀ y', (unif uY).E (fun y => if φ y = φ y' then 1 else 0) ≤ μ) (hτ : 0 < τ) (ht : 0 ≤ t) {F : B → Db X Y → Rat}
    (h : Small zs t F) :
    lsum S.lo (fun o => CC φ uY zs uB (S.app uY F o)) ≤ (τ + 1) * (τ⁻¹ * CC φ uY zs uB F + 8 * t * μ * NN uY zs uB F) := by
  obtain ⟨y0, _⟩ := List.exists_mem_of_ne_nil uY hne
  have μ0 : 0 ≤ μ := Rat.le_trans (E_nonneg _ fun y => ite01_nonneg _) (hμ y0)
  let Fc : B → Db X Y → Rat := fun b D => if col φ zs D then F b D else 0
  let Fn : B → Db X Y → Rat := fun b D => if col φ zs D then 0 else F b D
  have sp : F = fun b D => Fc b D + Fn b D := funext fun b => funext fun D => by
    simp only [Fc, Fn]; split
    · exact (Rat.add_zero _).symm
    · exact (Rat.zero_add _).symm
  have hG : ∀ b D, Fn b D ≠ 0 → ¬ col φ zs D ∧ cnt zs D ≤ t := fun b D hb => by
    have nc : ¬ col φ zs D := fun c => hb (if_pos c)
    refine ⟨nc, Rat.not_lt.1 fun c => hb ?_⟩
    show (if col φ zs D then 0 else F b D) = 0
    rw [if_neg nc]; exact h b D c
  have t1 : 0 ≤ (τ + 1) * τ⁻¹ := Rat.mul_nonneg (by grind) (inv_nonneg' (Rat.le_of_lt hτ))
  have h1 : lsum S.lo (fun o => CC φ uY zs uB (S.app uY F o)) ≤ lsum S.lo fun o => lsum uB fun b =>
      (τ + 1) * τ⁻¹ * ((M uY zs).E fun D => S.app uY Fc o b D * S.app uY Fc o b D) +
      (τ + 1) * (M uY zs).E fun D => icol φ zs D * (S.app uY Fn o b D * S.app uY Fn o b D) :=
    lsum_le fun o _ => lsum_le fun b _ => by
      rw [← E_mul_left, ← E_mul_left, ← E_add]
      refine E_mono _ fun D => ?_
      have e : S.app uY F o b D = S.app uY Fc o b D + S.app uY Fn o b D := by
        rw [← S.app_add, ← sp]
      rw [e]; unfold icol
      split
      · rw [Rat.one_mul, Rat.one_mul]; exact sq_split hτ _ _
      · rw [Rat.zero_mul, Rat.zero_mul, Rat.mul_zero, Rat.add_zero]; exact Rat.mul_nonneg t1 (sqn _)
  simp only [lsum_add, lsum_mul_left] at h1
  have hc : NN uY zs uB Fc = CC φ uY zs uB F := lsum_congr fun b _ => E_congr _ fun D => by
    simp only [Fc, icol]; split
    · exact (Rat.one_mul _).symm
    · rw [Rat.zero_mul, Rat.zero_mul]
  have hn : NN uY zs uB Fn ≤ NN uY zs uB F := lsum_le fun b _ => E_mono _ fun D => by
    simp only [Fn]; split
    · rw [Rat.zero_mul]; exact sqn _
    · exact Rat.le_refl
  have r := ar_fin hτ h1 (hc ▸ S.app_N hne Fc) (S.fresh φ hne hμ ht hG) hn (Rat.mul_nonneg ht μ0)
  rwa [show 8 * (t * μ) = 8 * t * μ from (Rat.mul_assoc _ _ _).symm] at r

end Skel.Q.Co
