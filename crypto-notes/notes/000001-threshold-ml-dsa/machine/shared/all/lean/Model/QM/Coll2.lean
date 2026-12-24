import Model.QM.Coll1
namespace Skel.Q.Co
open Skel Skel.Dist Classical
set_option linter.unusedSectionVars false
variable {X Y Z B β : Type} [DecidableEq X]

def col (φ : Y → Z) (zs : List X) (D : Db X Y) : Prop :=
  ∃ z ∈ zs, ∃ z' ∈ zs, z ≠ z' ∧ ∃ y y', D z = some y ∧ D z' = some y' ∧ φ y = φ y'
noncomputable def icol (φ : Y → Z) (zs : List X) (D : Db X Y) : Rat := if col φ zs D then 1 else 0
noncomputable def idiag (φ : Y → Z) (x x' : X) (D : Db X Y) : Rat :=
  if ∃ y y', D x = some y ∧ D x' = some y' ∧ φ y = φ y' then 1 else 0
noncomputable def cnt (zs : List X) (D : Db X Y) : Rat := lsum zs fun z => if D z = none then 0 else 1
def NN (uY : List Y) (zs : List X) (uB : List B) (F : B → Db X Y → Rat) : Rat :=
  lsum uB fun b => (M uY zs).E fun D => F b D * F b D
noncomputable def CC (φ : Y → Z) (uY : List Y) (zs : List X) (uB : List B) (F : B → Db X Y → Rat) : Rat :=
  lsum uB fun b => (M uY zs).E fun D => icol φ zs D * (F b D * F b D)
def Small (zs : List X) (t : Rat) (F : B → Db X Y → Rat) : Prop := ∀ b D, t < cnt zs D → F b D = 0

structure St (X Y B β : Type) (zs : List X) (uB : List B) where
  lo : List β
  xB : B → X
  src : β → B → Option Y → Option B
  mem : ∀ b, xB b ∈ zs
  cons : ∀ o b c b', src o b c = some b' → xB b' = xB b
  sub : ∀ (cf : X → Option Y) (a : B → Rat), (∀ b, 0 ≤ a b) →
    lsum lo (fun o => lsum uB fun b => (src o b (cf (xB b))).elim 0 a) ≤ lsum uB a

variable {uY : List Y} {zs : List X} {uB : List B}

theorem sqn (a : Rat) : 0 ≤ a * a := by
  rcases Rat.le_total (a := 0) (b := a) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (a := -a) (b := -a) (by grind) (by grind); grind
theorem sq_add_le {τ : Rat} (hτ : 0 < τ) (a b : Rat) : (a + b) * (a + b) ≤ (1 + τ⁻¹) * (a * a) + (1 + τ) * (b * b) := by
  have e : τ⁻¹ * τ = 1 := Rat.inv_mul_cancel _ (by grind)
  have h := Rat.mul_nonneg (inv_nonneg' (Rat.le_of_lt hτ)) (sqn (a - τ * b))
  generalize τ⁻¹ = s at e h ⊢
  have e2 : s * ((a - τ * b) * (a - τ * b)) = s * (a * a) - 2 * (a * b) + τ * (b * b) := by grind
  rw [e2] at h
  grind
theorem Sx_norm1 (hne : uY ≠ []) {x : X} (hx : x ∈ zs) (f : Db X Y → Rat) :
    ((M uY zs).E fun D => Sx uY x f D * Sx uY x f D) = (M uY zs).E fun D => f D * f D := by
  have h := Sx_norm hne hx (fun _ => 1) (fun _ _ => rfl) f
  simp only [Rat.one_mul] at h
  exact h
theorem cnt_le (hn : zs.Nodup) (D : Db X Y) (x : X) (c : Option Y) : cnt zs D ≤ cnt zs (setAt D x c) + 1 := by
  unfold cnt
  induction zs with
  | nil => simp only [lsum_nil]; decide +kernel
  | cons z l ih =>
    have hz := List.nodup_cons.1 hn
    simp only [lsum_cons]
    by_cases e : z = x
    · have e1 : lsum l (fun w => if setAt D x c w = none then (0 : Rat) else 1) = lsum l fun w => if D w = none then 0 else 1 :=
        lsum_congr fun w hw => by rw [setAt_ne D c (fun e' : w = x => hz.1 (by rw [e, ← e']; exact hw))]
      rw [e1]
      have a1 : (if D z = none then (0 : Rat) else 1) ≤ 1 := by split <;> decide +kernel
      have a2 : (0 : Rat) ≤ if setAt D x c z = none then (0 : Rat) else 1 := by split <;> decide +kernel
      generalize (if D z = none then (0 : Rat) else 1) = p at *
      generalize (if setAt D x c z = none then (0 : Rat) else 1) = p' at *
      generalize lsum l (fun w => if D w = none then (0 : Rat) else 1) = s at *
      grind
    · have h := ih hz.2
      rw [setAt_ne D c e]
      generalize (if D z = none then (0 : Rat) else 1) = p at *
      generalize lsum l (fun w => if D w = none then (0 : Rat) else 1) = s at *
      generalize lsum l (fun w => if setAt D x c w = none then (0 : Rat) else 1) = s' at *
      grind

namespace St
variable (S : St X Y B β zs uB)
def sel (uY : List Y) (F : B → Db X Y → Rat) (o : β) (b : B) (D : Db X Y) : Rat :=
  (S.src o b (D (S.xB b))).elim 0 fun b' => Sx uY (S.xB b) (F b') D
def app (uY : List Y) (F : B → Db X Y → Rat) (o : β) (b : B) : Db X Y → Rat := Sx uY (S.xB b) (S.sel uY F o b)

theorem sel_N (hne : uY ≠ []) (F : B → Db X Y → Rat) : lsum S.lo (fun o => NN uY zs uB (S.sel uY F o)) ≤ NN uY zs uB F := by
  have l : lsum S.lo (fun o => NN uY zs uB (S.sel uY F o)) =
      (M uY zs).E fun D => lsum S.lo fun o => lsum uB fun b => S.sel uY F o b D * S.sel uY F o b D := by
    rw [E_lsum]
    exact lsum_congr fun o _ => (E_lsum (M uY zs) uB fun b D => S.sel uY F o b D * S.sel uY F o b D).symm
  have r : NN uY zs uB F = (M uY zs).E fun D => lsum uB fun b => Sx uY (S.xB b) (F b) D * Sx uY (S.xB b) (F b) D := by
    rw [E_lsum]
    exact lsum_congr fun b _ => (Sx_norm1 hne (S.mem b) (F b)).symm
  rw [l, r]
  refine E_mono _ fun D => ?_
  refine Rat.le_trans (le_of_eq' ?_) (S.sub D (fun b => Sx uY (S.xB b) (F b) D * Sx uY (S.xB b) (F b) D) fun b => sqn _)
  refine lsum_congr fun o _ => lsum_congr fun b _ => ?_
  unfold sel
  cases h : S.src o b (D (S.xB b)) with
  | none => exact Rat.mul_zero 0
  | some b' => simp only [Option.elim, S.cons o b _ b' h]
theorem app_N (hne : uY ≠ []) (F : B → Db X Y → Rat) : lsum S.lo (fun o => NN uY zs uB (S.app uY F o)) ≤ NN uY zs uB F :=
  Rat.le_trans (le_of_eq' (lsum_congr fun o _ => lsum_congr fun b _ => Sx_norm1 hne (S.mem b) (S.sel uY F o b))) (S.sel_N hne F)
theorem app_small (hn : zs.Nodup) {t : Rat} {F : B → Db X Y → Rat} (h : Small zs t F) (o : β) : Small zs (t + 1) (S.app uY F o) := by
  intro b D hD
  have z : ∀ b' c, F b' (setAt D (S.xB b) c) = 0 := fun b' c => h b' _ (by
    have := cnt_le hn D (S.xB b) c
    grind)
  have e : (fun c => S.sel uY F o b (setAt D (S.xB b) c)) = fun _ => 0 := funext fun c => by
    unfold sel
    cases S.src o b (setAt D (S.xB b) c (S.xB b)) with
    | none => rfl
    | some b' =>
      show Sx uY (S.xB b) (F b') (setAt D (S.xB b) c) = 0
      rw [Sx_set, show (fun c' => F b' (setAt D (S.xB b) c')) = fun _ => 0 from funext (z b')]
      exact Sc_zero c
  show Sc uY (fun c => S.sel uY F o b (setAt D (S.xB b) c)) (D (S.xB b)) = 0
  rw [e]
  exact Sc_zero _
theorem app_T (hne : uY ≠ []) (hn : zs.Nodup) (F : B → Db X Y → Rat) (o : β) (b : B) (D : Db X Y) :
    Tl uY zs (S.app uY F o b) D = (S.src o b (D (S.xB b))).elim 0 fun b' => Tl uY zs (F b') D := by
  unfold app
  rw [Tl_erase (S.mem b), Sx_Sx hne]
  have h := Tl_sel (uY := uY) (hn.not_mem_erase (a := S.xB b))
    (fun c D => (S.src o b c).elim 0 fun b' => Sx uY (S.xB b) (F b') D)
  have e : S.sel uY F o b = fun D => (fun c D => (S.src o b c).elim 0 fun b' => Sx uY (S.xB b) (F b') D) (D (S.xB b)) D := rfl
  rw [e, h]
  show Tl uY (zs.erase (S.xB b)) (fun D' => (S.src o b (D (S.xB b))).elim 0 fun b' => Sx uY (S.xB b) (F b') D') D = _
  cases S.src o b (D (S.xB b)) with
  | none => exact congrFun Tl_zero D
  | some b' => exact (congrFun (Tl_erase (S.mem b) (F b')) D).symm
end St

theorem idiag_symm (φ : Y → Z) (x x' : X) (D : Db X Y) : idiag φ x x' D = idiag φ x' x D := by
  have : (∃ y y', D x = some y ∧ D x' = some y' ∧ φ y = φ y') ↔ ∃ y y', D x' = some y ∧ D x = some y' ∧ φ y = φ y' :=
    ⟨fun ⟨y, y', a, b, c⟩ => ⟨y', y, b, a, c.symm⟩, fun ⟨y, y', a, b, c⟩ => ⟨y', y, b, a, c.symm⟩⟩
  unfold idiag
  by_cases h : ∃ y y', D x = some y ∧ D x' = some y' ∧ φ y = φ y'
  · rw [if_pos h, if_pos (this.1 h)]
  · rw [if_neg h, if_neg fun h' => h (this.2 h')]
theorem idiag_cases (φ : Y → Z) (x x' : X) (D : Db X Y) : idiag φ x x' D = 0 ∨ idiag φ x x' D = 1 := by
  unfold idiag
  split
  · exact .inr rfl
  · exact .inl rfl

theorem cell_diag (φ : Y → Z) (hne : uY ≠ []) {μ : Rat} (hμ : ∀ y', (unif uY).E (fun y => if φ y = φ y' then 1 else 0) ≤ μ)
    (μ0 : 0 ≤ μ) {x x' : X} (hd : x ≠ x') (D : Db X Y) (v : Option Y → Rat)
    (hv : ∀ c, idiag φ x x' (setAt D x c) = 1 → v c = 0) :
    ((cell uY).E fun c => idiag φ x x' (setAt D x c) * (Sc uY v c * Sc uY v c)) ≤ 2 * μ * (cell uY).E fun c => v c * v c := by
  have n0 : 0 ≤ (cell uY).E fun c => v c * v c := E_nonneg _ fun c => sqn _
  have hw := wip_sq hne v
  generalize ((cell uY).E fun c => v c * v c) = n at n0 hw ⊢
  have p0 := Rat.mul_nonneg μ0 n0
  have hx' : ∀ c, setAt D x c x' = D x' := fun c => setAt_ne D c (Ne.symm hd)
  have z0 : idiag φ x x' (setAt D x none) = 0 := if_neg fun ⟨y, _, a, _⟩ => by rw [setAt_self] at a; cases a
  rw [E_cell, z0, Rat.zero_mul, Rat.zero_add]
  have key : ((unif uY).E fun y => idiag φ x x' (setAt D x (some y)) * (Sc uY v (some y) * Sc uY v (some y))) ≤ μ * (4 * n) := by
    cases hD : D x' with
    | none =>
      refine E_le_const _ (by grind) fun y _ => ?_
      have : idiag φ x x' (setAt D x (some y)) = 0 := if_neg fun ⟨_, _, _, b, _⟩ => by rw [hx', hD] at b; cases b
      rw [this, Rat.zero_mul]; grind
    | some y' =>
      refine Rat.le_trans (E_mono _ (g := fun y => (if φ y = φ y' then 1 else 0) * (4 * n)) fun y => ?_) ?_
      · rcases idiag_cases φ x x' (setAt D x (some y)) with h | h
        · rw [h, Rat.zero_mul]
          refine Rat.mul_nonneg ?_ (by grind)
          split <;> decide +kernel
        · have e : φ y = φ y' := by
            unfold idiag at h
            split at h
            · next g =>
              obtain ⟨a, b, g1, g2, g3⟩ := g
              rw [setAt_self] at g1; rw [hx', hD] at g2
              cases g1; cases g2; exact g3
            · exact absurd h (by decide +kernel)
          have s : Sc uY v (some y) = v (some y) - wip uY v := rfl
          rw [h, if_pos e, s, hv _ h]
          generalize wip uY v = w at *
          grind
      · rw [E_mul_right]
        exact Rat.mul_le_mul_of_nonneg_right (hμ y') (by grind)
  generalize ((unif uY).E fun y => idiag φ x x' (setAt D x (some y)) * (Sc uY v (some y) * Sc uY v (some y))) = k at key ⊢
  grind

theorem one_cell (φ : Y → Z) (hne : uY ≠ []) {μ τ : Rat} (hμ : ∀ y', (unif uY).E (fun y => if φ y = φ y' then 1 else 0) ≤ μ)
    (μ0 : 0 ≤ μ) (hτ : 0 < τ) {x x' : X} (hx : x ∈ zs) (hd : x ≠ x') (g : Db X Y → Rat) :
    ((M uY zs).E fun D => idiag φ x x' D * (Sx uY x g D * Sx uY x g D)) ≤
      (1 + τ⁻¹) * ((M uY zs).E fun D => idiag φ x x' D * (g D * g D)) + (1 + τ) * (2 * μ * (M uY zs).E fun D => g D * g D) := by
  let g1 : Db X Y → Rat := fun D => idiag φ x x' D * g D
  let g0 : Db X Y → Rat := fun D => (1 - idiag φ x x' D) * g D
  have e : Sx uY x g = fun D => Sx uY x g1 D + Sx uY x g0 D := by
    rw [← Sx_add]
    exact congrArg _ (funext fun D => by simp only [g1, g0]; grind)
  have i0 : 0 ≤ 1 + τ⁻¹ := by have := inv_nonneg' (Rat.le_of_lt hτ); grind
  have t0 : 0 ≤ 1 + τ := by grind
  have a : ((M uY zs).E fun D => idiag φ x x' D * (Sx uY x g D * Sx uY x g D)) ≤
      (1 + τ⁻¹) * ((M uY zs).E fun D => Sx uY x g1 D * Sx uY x g1 D) +
        (1 + τ) * (M uY zs).E fun D => idiag φ x x' D * (Sx uY x g0 D * Sx uY x g0 D) := by
    rw [← E_mul_left, ← E_mul_left, ← E_add, e]
    refine E_mono _ fun D => ?_
    rcases idiag_cases φ x x' D with h | h
    · have := Rat.mul_nonneg i0 (sqn (Sx uY x g1 D))
      simp only [h, Rat.zero_mul, Rat.mul_zero, Rat.add_zero]
      exact this
    · simp only [h, Rat.one_mul]
      exact sq_add_le hτ _ _
  have b : ((M uY zs).E fun D => Sx uY x g1 D * Sx uY x g1 D) = (M uY zs).E fun D => idiag φ x x' D * (g D * g D) := by
    rw [Sx_norm1 hne hx]
    refine E_congr _ fun D => ?_
    rcases idiag_cases φ x x' D with h | h <;> simp only [g1, h, Rat.zero_mul, Rat.one_mul]
  have c : ((M uY zs).E fun D => idiag φ x x' D * (Sx uY x g0 D * Sx uY x g0 D)) ≤ 2 * μ * (M uY zs).E fun D => g0 D * g0 D := by
    rw [M_resample hne hx, M_resample hne hx fun D => g0 D * g0 D, ← E_mul_left]
    refine E_mono _ fun D => ?_
    simp only [Sx_set]
    exact cell_diag φ hne hμ μ0 hd D (fun c => g0 (setAt D x c)) fun c h => by
      simp only [g0, h, Rat.sub_self, Rat.zero_mul]
  have d : ((M uY zs).E fun D => g0 D * g0 D) ≤ (M uY zs).E fun D => g D * g D := E_mono _ fun D => by
    have := sqn (g D)
    rcases idiag_cases φ x x' D with h | h <;> simp only [g0, h] <;> grind
  have d' := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans c (Rat.mul_le_mul_of_nonneg_left d (show 0 ≤ 2 * μ by grind))) t0
  rw [b] at a
  exact Rat.le_trans a (Rat.add_le_add_left.2 d')

theorem ar_last {τ a0 a1 a2 c m : Rat} (hτ : 0 < τ) (h0 : a0 ≤ c) (h1 : a1 ≤ (1 + τ⁻¹) * a0 + (1 + τ) * m)
    (h2 : a2 ≤ (1 + (τ + 1)⁻¹) * a1 + (1 + (τ + 1)) * m) : a2 ≤ (τ + 2) * (τ⁻¹ * c + 2 * m) := by
  have e : τ⁻¹ * τ = 1 := Rat.inv_mul_cancel _ (by grind)
  have e' : (τ + 1)⁻¹ * (τ + 1) = 1 := Rat.inv_mul_cancel _ (by grind)
  have s0 := inv_nonneg' (Rat.le_of_lt hτ)
  have u0 : 0 ≤ (τ + 1)⁻¹ := inv_nonneg' (by grind)
  generalize τ⁻¹ = s at *
  generalize (τ + 1)⁻¹ = u at *
  have k0 := Rat.mul_le_mul_of_nonneg_left h0 (show 0 ≤ 1 + s by grind)
  have k1 : a1 ≤ (1 + s) * c + (1 + τ) * m := by grind
  have k2 := Rat.mul_le_mul_of_nonneg_left k1 (show 0 ≤ 1 + u by grind)
  have k3 : (1 + u) * ((1 + s) * c + (1 + τ) * m) = (τ + 2) * (s * c + m) := by
    have f1 : (1 + s) * c = (τ + 1) * (s * c) := by grind
    have f2 : 1 + u = u * (τ + 2) := by grind
    rw [f1, f2]
    have f3 : u * (τ + 2) * ((τ + 1) * (s * c) + (1 + τ) * m) = (u * (τ + 1)) * ((τ + 2) * (s * c + m)) := by grind
    rw [f3, e', Rat.one_mul]
  rw [k3] at k2
  generalize s * c = z at *
  generalize (1 + u) * a1 = w at *
  grind

theorem last (φ : Y → Z) (hne : uY ≠ []) (hn : zs.Nodup) {μ τ : Rat}
    (hμ : ∀ y', (unif uY).E (fun y => if φ y = φ y' then 1 else 0) ≤ μ) (hτ : 0 < τ)
    {x x' : X} (hx : x ∈ zs) (hx' : x' ∈ zs) (hd : x ≠ x') (f : Db X Y → Rat) :
    ((M uY zs).E fun D => idiag φ x x' D * (Tl uY zs f D * Tl uY zs f D)) ≤
      (τ + 2) * (τ⁻¹ * ((M uY zs).E fun D => icol φ zs D * (f D * f D)) + 4 * μ * (M uY zs).E fun D => f D * f D) := by
  obtain ⟨y0, _⟩ := List.exists_mem_of_ne_nil uY hne
  have μ0 : 0 ≤ μ := Rat.le_trans (E_nonneg _ fun y => by split <;> decide +kernel) (hμ y0)
  have m' : x' ∈ zs.erase x := (List.mem_erase_of_ne (Ne.symm hd)).2 hx'
  rw [Tl_erase hx, Tl_erase m', Tl_norm hne (fun z hz => List.mem_of_mem_erase (List.mem_of_mem_erase hz)) (idiag φ x x')
    (fun z hz D c => by
      have a := ((hn.erase x).mem_erase_iff).1 hz
      have b := (hn.mem_erase_iff).1 a.2
      unfold idiag
      rw [setAt_ne D c (Ne.symm b.1), setAt_ne D c (Ne.symm a.1)])]
  have h2 := one_cell φ hne hμ μ0 (show 0 < τ + 1 by grind) hx' (Ne.symm hd) (Sx uY x f)
  have h1 := one_cell φ hne hμ μ0 hτ hx hd f
  simp only [idiag_symm φ x' x] at h2
  rw [Sx_norm1 hne hx] at h2
  have h0 : ((M uY zs).E fun D => idiag φ x x' D * (f D * f D)) ≤ (M uY zs).E fun D => icol φ zs D * (f D * f D) :=
    E_mono _ fun D => Rat.mul_le_mul_of_nonneg_right (by
      unfold idiag icol
      split
      · next g => rw [if_pos ⟨x, hx, x', hx', hd, g⟩]; exact Rat.le_refl
      · split <;> decide +kernel) (sqn _)
  refine Rat.le_trans (ar_last hτ h0 h1 h2) (le_of_eq' ?_)
  generalize ((M uY zs).E fun D => f D * f D) = n
  generalize τ⁻¹ * ((M uY zs).E fun D => icol φ zs D * (f D * f D)) = k
  grind

end Skel.Q.Co
