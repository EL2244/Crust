import Moulin.QSearch
import Model.Skel.Vec
/-! Tables that are mixed on a list of points, and the weight of a change on bad groups of points. -/
namespace Threshold.Moulin.Grp
open Skel Skel.Dist Skel.Prog Skel.Q
set_option linter.unusedSectionVars false
variable {X Y G : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq G] {R : Reg X Y} {uY : List Y} {zs : List X}

/-- The values of h' on l, and of h elsewhere. -/
def mix (l : List X) (h h' : X → Y) : X → Y := fun x => if x ∈ l then h' x else h x
theorem mix_off {l : List X} (h h' : X → Y) {x : X} (hx : x ∉ l) : mix l h h' x = h x := if_neg hx
theorem mix_back (l : List X) (h h' : X → Y) : mix l (mix l h h') (mix l h' h) = h := funext fun x => by
  unfold mix; split <;> rfl
theorem map_mix (l : List X) (h h' : X → Y) : l.map (mix l h h') = l.map h' := List.map_congr_left fun _ hx => if_pos hx
theorem mix_cons {l : List X} {x : X} (h h' : X → Y) : setAt (mix l h h') x (h' x) = mix (x :: l) h h' := funext fun z => by
  by_cases e : z = x
  · subst e; rw [setAt_self]; exact (if_pos List.mem_cons_self).symm
  · rw [setAt_ne _ _ e]; unfold mix; simp only [List.mem_cons, e, false_or]

theorem swap_one (hY : Full uY) (y0 : Y) (hn : zs.Nodup) {x : X} (hx : x ∈ zs) (F : (X → Y) → (X → Y) → Rat) :
    ((tabs uY y0 zs).E fun h => (tabs uY y0 zs).E fun h' => F h h') =
      (tabs uY y0 zs).E fun h => (tabs uY y0 zs).E fun h' => F (setAt h x (h' x)) (setAt h' x (h x)) := by
  have two : ∀ F : (X → Y) → (X → Y) → Rat, ((tabs uY y0 zs).E fun h => (tabs uY y0 zs).E fun h' => F h h') =
      (tabs uY y0 zs).E fun h => (tabs uY y0 zs).E fun h' => (unif uY).E fun y => (unif uY).E fun y' =>
        F (setAt h x y) (setAt h' x y') := fun F => by
    rw [tabs_resample hY y0 hn hx]
    refine E_congr _ fun h => ?_
    refine (E_congr _ fun y => tabs_resample hY y0 hn hx (F (setAt h x y))).trans ?_
    exact E_comm _ _ fun y h' => (unif uY).E fun y' => F (setAt h x y) (setAt h' x y')
  rw [two F, two fun h h' => F (setAt h x (h' x)) (setAt h' x (h x))]
  refine E_congr _ fun h => E_congr _ fun h' => ?_
  simp only [setAt_self, setAt_setAt]
  exact E_comm _ _ fun y y' => F (setAt h x y) (setAt h' x y')
theorem swap_list (hY : Full uY) (y0 : Y) (hn : zs.Nodup) (l : List X) (hl : l.Nodup) (hz : ∀ x ∈ l, x ∈ zs)
    (F : (X → Y) → (X → Y) → Rat) : ((tabs uY y0 zs).E fun h => (tabs uY y0 zs).E fun h' => F h h') =
      (tabs uY y0 zs).E fun h => (tabs uY y0 zs).E fun h' => F (mix l h h') (mix l h' h) := by
  induction l generalizing F with
  | nil => rfl
  | cons x l ih =>
    have hx := (List.nodup_cons.1 hl).1
    rw [swap_one hY y0 hn (hz x List.mem_cons_self) F,
      ih (List.nodup_cons.1 hl).2 (fun z m => hz z (List.mem_cons_of_mem _ m)) fun h h' => F (setAt h x (h' x)) (setAt h' x (h x))]
    refine E_congr _ fun h => E_congr _ fun h' => ?_
    rw [mix_off h' h hx, mix_off h h' hx, mix_cons, mix_cons]
theorem tabs_list (hY : Full uY) (y0 : Y) (hn : zs.Nodup) (l : List X) (hl : l.Nodup) (hz : ∀ x ∈ l, x ∈ zs) (F : List Y → Rat) :
    ((tabs uY y0 zs).E fun h => F (l.map h)) = (iid (unif uY) l.length).E F := by
  induction l generalizing F with
  | nil => simp only [List.map_nil, List.length_nil, iid, E_pure]; rw [E_const, tabs_mass hY, Rat.one_mul]
  | cons x l ih =>
    have hx := (List.nodup_cons.1 hl).1
    rw [tabs_resample hY y0 hn (hz x List.mem_cons_self), E_comm]
    simp only [List.length_cons, iid, E_bind, E_map]
    refine E_congr _ fun y => ?_
    rw [← ih (List.nodup_cons.1 hl).2 (fun z m => hz z (List.mem_cons_of_mem _ m)) fun ys => F (y :: ys)]
    refine E_congr _ fun h => ?_
    rw [List.map_cons, setAt_self, List.map_congr_left (f := setAt h x y) (g := h) fun z m => setAt_ne h y fun e : z = x => hx (e ▸ m)]

/-- Disjoint groups of points in zs, each bad with chance at most β. -/
structure Groups (uY : List Y) (zs : List X) (gs : List G) (P : G → List X) (bad : G → List Y → Bool) (β : Rat) : Prop where
  full : Full uY
  zn : zs.Nodup
  gn : gs.Nodup
  pn : ∀ g, (P g).Nodup
  sub : ∀ g ∈ gs, ∀ x ∈ P g, x ∈ zs
  dis : ∀ g g' x, x ∈ P g → x ∈ P g' → g = g'
  rare : ∀ g, (iid (unif uY) (P g).length).E (fun ys => ind (bad g ys)) ≤ β
  b0 : 0 ≤ β

section defs
variable (uY : List Y) (zs : List X) (gs : List G) (P : G → List X) (bad : G → List Y → Bool)
def Bx (g : G) (Ψ : Fam R) : Rat := (tabs uY R.y0 zs).E fun h => (tabs uY R.y0 zs).E fun h' =>
  ind (bad g ((P g).map h)) * R.nrm fun b => Ψ h b - Ψ (mix (P g) h h') b
def Bf (Ψ : Fam R) : Rat := lsum gs fun g => Bx uY zs P bad g Ψ
end defs
variable {gs : List G} {P : G → List X} {bad : G → List Y → Bool} {β τ : Rat}

theorem Bx_nonneg (g : G) (Ψ : Fam R) : 0 ≤ Bx uY zs P bad g Ψ :=
  E_nonneg _ fun _ => E_nonneg _ fun _ => Rat.mul_nonneg (ind_nonneg _) (R.nrm_nonneg _)
theorem Bf_nonneg (Ψ : Fam R) : 0 ≤ Bf uY zs gs P bad Ψ := lsum_nonneg fun g _ => Bx_nonneg g Ψ
theorem Bf_const (v : R.V) : Bf uY zs gs P bad (fun _ => v) = 0 := by
  have e : (fun b => v b - v b) = fun _ => (0 : Rat) := funext fun b => by grind
  have z : ∀ g, Bx uY zs P bad g (fun _ => v) = 0 := fun g => by
    show (tabs uY R.y0 zs).E (fun h => (tabs uY R.y0 zs).E fun _ => ind (bad g ((P g).map h)) * R.nrm fun b => v b - v b) = 0
    simp only [e, Reg.nrm_zero, Rat.mul_zero, E_zero]
  unfold Bf
  rw [lsum_congr (g := fun _ => 0) fun g _ => z g, lsum_zero]

theorem one_group (H : Groups uY zs gs P bad β) (x : X) {c : Rat} (hc : 0 ≤ c) :
    lsum gs (fun g => if x ∈ P g then c else 0) ≤ c := by
  by_cases e : ∃ g, x ∈ P g
  · obtain ⟨g0, h0⟩ := e
    refine Rat.le_trans (le_of_eq' (lsum_congr fun g _ => ?_)) (fam_ite_le H.gn g0 hc)
    by_cases m : x ∈ P g
    · rw [if_pos m, if_pos (H.dis _ _ x h0 m)]
    · rw [if_neg m, if_neg fun e : g0 = g => m (e ▸ h0)]
  · rw [lsum_congr (g := fun _ => 0) fun g _ => if_neg fun m => e ⟨g, m⟩, lsum_zero]; exact hc

theorem old_bad (H : Groups uY zs gs P bad β) (y0 : Y) {g : G} (hg : g ∈ gs) (F : (X → Y) → Rat) (F0 : ∀ h, 0 ≤ F h) :
    ((tabs uY y0 zs).E fun h => (tabs uY y0 zs).E fun h' => ind (bad g ((P g).map h)) * F (mix (P g) h h')) ≤
      β * (tabs uY y0 zs).E F := by
  rw [swap_list H.full y0 H.zn (P g) (H.pn g) (H.sub g hg) fun h h' => ind (bad g ((P g).map h)) * F (mix (P g) h h'), ← E_mul_left]
  refine E_mono _ fun h => ?_
  simp only [map_mix, mix_back]
  rw [E_congr _ (g := fun h' => F h * ind (bad g ((P g).map h'))) fun _ => Rat.mul_comm _ _, E_mul_left, Rat.mul_comm β,
    tabs_list H.full y0 H.zn (P g) (H.pn g) (H.sub g hg) fun ys => ind (bad g ys)]
  exact Rat.mul_le_mul_of_nonneg_left (H.rare g) (F0 h)
theorem mean_le (H : Groups uY zs gs P bad β) {g : G} (hg : g ∈ gs) (Ψ : Fam R) {a c : Rat} (c0 : 0 ≤ c)
    (W : (X → Y) → (X → Y) → Rat) (F : (X → Y) → Rat) (F0 : ∀ h, 0 ≤ F h)
    (hW : ∀ h h', W h h' ≤ a * R.nrm (fun b => Ψ h b - Ψ (mix (P g) h h') b) + c * F (mix (P g) h h')) :
    ((tabs uY R.y0 zs).E fun h => (tabs uY R.y0 zs).E fun h' => ind (bad g ((P g).map h)) * W h h') ≤
      a * Bx uY zs P bad g Ψ + c * (β * (tabs uY R.y0 zs).E F) := by
  refine Rat.le_trans ?_ (Rat.add_le_add_left.2 (Rat.mul_le_mul_of_nonneg_left (old_bad H R.y0 hg F F0) c0))
  unfold Bx
  rw [← E_mul_left, ← E_mul_left, ← E_add]
  refine E_mono _ fun h => ?_
  rw [← E_mul_left, ← E_mul_left, ← E_add]
  refine E_mono _ fun h' => ?_
  have := Rat.mul_le_mul_of_nonneg_left (hW h h') (ind_nonneg (bad g ((P g).map h)))
  grind

def mskG (l : List X) (v : R.V) : R.V := fun b => if R.pt b ∈ l then v b else 0
theorem sum_mskG (H : Groups uY zs gs P bad β) (v : R.V) : lsum gs (fun g => R.nrm (mskG (P g) v)) ≤ R.nrm v := by
  unfold Reg.nrm
  rw [lsum_comm]
  refine lsum_le fun b _ => Rat.le_trans (le_of_eq' (lsum_congr fun g _ => ?_)) (one_group H (R.pt b) (fam_sq (v b)))
  unfold mskG
  split
  · rfl
  · exact Rat.mul_zero 0
theorem orc_gap {t t' : X → Y} {l : List X} (h : ∀ z, z ∉ l → t' z = t z) (w : R.V) :
    R.nrm (fun b => R.orc t w b - R.orc t' w b) ≤ 4 * R.nrm (mskG l w) := by
  have m : ∀ s : X → Y, R.nrm (mskG l (R.orc s w)) = R.nrm (mskG l w) := fun s => by
    have e : mskG l (R.orc s w) = R.orc s (mskG l w) := funext fun b => by simp only [mskG, Reg.orc, R.pt_act]
    rw [e, Reg.nrm_orc]
  have a : R.nrm (fun b => R.orc t w b - R.orc t' w b) ≤ 2 * R.nrm (mskG l (R.orc t w)) + 2 * R.nrm (mskG l (R.orc t' w)) := by
    unfold Reg.nrm
    rw [← lsum_mul_left, ← lsum_mul_left, ← lsum_add]
    refine lsum_le fun b _ => ?_
    by_cases e : R.pt b ∈ l
    · simp only [mskG, if_pos e]
      have := fam_diff (R.orc t w b) (R.orc t' w b) 0
      grind
    · simp only [mskG, if_neg e, Reg.orc, h _ e]
      grind
  rw [m, m] at a
  grind
theorem orc_near (hτ : 0 < τ) {t t' : X → Y} {l : List X} (h : ∀ z, z ∉ l → t' z = t z) (v w : R.V) :
    R.nrm (fun b => R.orc t v b - R.orc t' w b) ≤
      (1 + τ⁻¹) * R.nrm (fun b => v b - w b) + (1 + τ) * 4 * R.nrm (mskG l w) := by
  have a := Reg.nrm_near hτ (fun b => R.orc t v b - R.orc t' w b) fun b => R.orc t w b - R.orc t' w b
  have e : (fun b => (R.orc t v b - R.orc t' w b) - (R.orc t w b - R.orc t' w b)) = R.orc t fun b => v b - w b :=
    funext fun b => by simp only [Reg.orc]; grind
  have c := orc_gap h w
  rw [e, Reg.nrm_orc] at a
  have d := Rat.mul_le_mul_of_nonneg_left c (show 0 ≤ 1 + τ by grind)
  grind
end Threshold.Moulin.Grp
