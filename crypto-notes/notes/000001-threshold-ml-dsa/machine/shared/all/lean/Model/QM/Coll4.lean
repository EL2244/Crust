import Model.QM.Coll3
import Model.QM.Bridge
namespace Skel.Q.Co
open Skel Skel.Dist Classical
set_option linter.unusedSectionVars false
variable {X Y Z : Type} [DecidableEq X] {R : Reg X Y} {uY : List Y} {zs : List X}

theorem sq_nn (a : Rat) : 0 ≤ a * a := by
  rcases Rat.le_total (a := 0) (b := a) with h | h
  · exact Rat.mul_nonneg h h
  · have := Rat.mul_nonneg (a := -a) (b := -a) (by grind) (by grind); grind
theorem lsum_perm' {ι : Type} {u v : List ι} (h : u.Perm v) (f : ι → Rat) : lsum u f = lsum v f := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [lsum_cons, ih]
  | swap x y l => simp only [lsum_cons]; grind
  | trans _ _ a b => exact a.trans b
theorem lsum_invol {ι : Type} {u : List ι} (hn : u.Nodup) (ha : ∀ b, b ∈ u) (σ : ι → ι) (hσ : ∀ b, σ (σ b) = b) (f : ι → Rat) :
    lsum u (fun b => f (σ b)) = lsum u f := by
  rw [← lsum_map u σ f]
  refine lsum_perm' ((List.perm_ext_iff_of_nodup ?_ hn).2 fun b => ⟨fun _ => ha b, fun _ => List.mem_map.2 ⟨σ b, ha _, hσ b⟩⟩) f
  refine List.pairwise_map.2 (List.Pairwise.imp (fun {a b} h e => h ?_) hn)
  rw [← hσ a, e, hσ]
theorem icol_nn (φ : Y → Z) (D : Db X Y) : 0 ≤ icol φ zs D := by unfold icol; split <;> decide
theorem idiag_nn (φ : Y → Z) (x x' : X) (D : Db X Y) : 0 ≤ idiag φ x x' D := by unfold idiag; split <;> decide
theorem NN_nn {B : Type} (uB : List B) (F : B → Db X Y → Rat) : 0 ≤ NN uY zs uB F :=
  lsum_nonneg fun _ _ => E_nonneg _ fun _ => sq_nn _
theorem CC_nn {B : Type} (φ : Y → Z) (uB : List B) (F : B → Db X Y → Rat) : 0 ≤ CC φ uY zs uB F :=
  lsum_nonneg fun _ _ => E_nonneg _ fun D => Rat.mul_nonneg (icol_nn φ D) (sq_nn _)

def Ph (uY : List Y) (zs : List X) (F : R.B → Db X Y → Rat) (D : Db X Y) : R.V := fun b => Tl uY zs (F b) D

noncomputable def readSt (R : Reg X Y) (hY : Full uY) {x : X} (hx : x ∈ zs) : St X Y R.B Y zs R.uB where
  lo := uY
  xB _ := x
  src y b c := if c.getD R.y0 = y then some b else none
  mem _ := hx
  cons _ _ _ _ _ := rfl
  sub cf a _ := by
    rw [lsum_comm]
    refine le_of_eq' (lsum_congr fun b _ => ?_)
    rw [← lsum_ite_eq hY.nodup (hY.all ((cf x).getD R.y0)) (fun _ => a b)]
    exact lsum_congr fun y _ => by split <;> rfl
theorem Ph_read (hY : Full uY) (hn : zs.Nodup) {x : X} (hx : x ∈ zs) (F : R.B → Db X Y → Rat) (y : Y) (D : Db X Y) :
    Ph uY zs ((readSt R hY hx).app uY F y) D = if tb R.y0 D x = y then Ph uY zs F D else fun _ => 0 := by
  funext b
  have hne : uY ≠ [] := List.ne_nil_of_mem (hY.all R.y0)
  show Tl uY zs ((readSt R hY hx).app uY F y b) D = _
  rw [St.app_T _ hne hn]
  show (if (D x).getD R.y0 = y then some b else none).elim 0 (fun b' => Tl uY zs (F b') D) = _
  unfold tb
  split <;> rfl

def qrySt (R : Reg X Y) (hp : ∀ x ∈ R.pts, x ∈ zs) (ov : Table X Y) : St X Y R.B Unit zs R.uB where
  lo := [()]
  xB := R.pt
  src _ b c := some (R.act ((look ov (R.pt b)).getD (c.getD R.y0)) b)
  mem b := hp _ (List.mem_map.2 ⟨b, R.all b, rfl⟩)
  cons _ b c b' h := by cases h; exact R.pt_act _ _
  sub cf a _ := by
    have := lsum_invol R.nodup R.all (fun b => R.act ((look ov (R.pt b)).getD ((cf (R.pt b)).getD R.y0)) b)
      (fun b => by simp only [R.pt_act, R.act_act]) a
    simp only [lsum_cons, lsum_nil, Rat.add_zero, Option.elim]
    exact le_of_eq' this
theorem Ph_qry (hne : uY ≠ []) (hn : zs.Nodup) (hp : ∀ x ∈ R.pts, x ∈ zs) (ov : Table X Y) (F : R.B → Db X Y → Rat) (D : Db X Y) :
    Ph uY zs ((qrySt R hp ov).app uY F ()) D = R.orc (over ov (tb R.y0 D)) (Ph uY zs F D) := by
  funext b
  show Tl uY zs ((qrySt R hp ov).app uY F () b) D = _
  rw [St.app_T _ hne hn]
  rfl

def mat (Mx : R.B → R.B → Rat) (F : R.B → Db X Y → Rat) (b : R.B) (D : Db X Y) : Rat := R.app Mx (fun c => F c D) b
theorem Ph_mat (Mx : R.B → R.B → Rat) (F : R.B → Db X Y → Rat) (D : Db X Y) : Ph uY zs (mat Mx F) D = R.app Mx (Ph uY zs F D) := by
  funext b
  exact congrFun (Tl_lsum (uY := uY) (l := zs) R.uB (Mx b) F) D
theorem mat_small {t : Rat} {F : R.B → Db X Y → Rat} (h : Small zs t F) (Mx : R.B → R.B → Rat) : Small zs t (mat Mx F) :=
  fun b D hD => by
    show lsum R.uB (fun c => Mx b c * F c D) = 0
    rw [lsum_congr (g := fun _ => 0) fun c _ => by rw [h c D hD, Rat.mul_zero], lsum_zero]
theorem mat_w {β : Type} (I : Ins R β) (m : Db X Y → Rat) (hm : ∀ D, 0 ≤ m D) (F : R.B → Db X Y → Rat) :
    lsum I.l (fun o => lsum R.uB fun b => (M uY zs).E fun D => m D * (mat (I.M o) F b D * mat (I.M o) F b D)) ≤
      lsum R.uB fun b => (M uY zs).E fun D => m D * (F b D * F b D) := by
  simp only [← E_lsum, lsum_mul_left]
  exact E_mono _ fun D => Rat.mul_le_mul_of_nonneg_left (I.le fun c => F c D) (hm D)
theorem mat_N {β : Type} (I : Ins R β) (F : R.B → Db X Y → Rat) :
    lsum I.l (fun o => NN uY zs R.uB (mat (I.M o) F)) ≤ NN uY zs R.uB F := by
  have := mat_w (uY := uY) (zs := zs) I (fun _ => 1) (fun _ => zero_le_one') F
  simp only [Rat.one_mul] at this
  exact this
theorem mat_C {β : Type} (φ : Y → Z) (I : Ins R β) (F : R.B → Db X Y → Rat) :
    lsum I.l (fun o => CC φ uY zs R.uB (mat (I.M o) F)) ≤ CC φ uY zs R.uB F := mat_w I _ (icol_nn φ) F

def cost (n : Nat) (t : Rat) : Rat := 4 * n * (2 * t + n) + 4
theorem cost_ge {t : Rat} (ht : 0 ≤ t) (n : Nat) : 4 ≤ cost n t := by
  have a : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have := Rat.mul_nonneg a (show 0 ≤ 2 * t + n by grind)
  unfold cost; grind
theorem bnd_nn {τ c k μ N : Rat} (n : Nat) (hτ : 0 < τ) (hc : 0 ≤ c) (hk : 0 ≤ k) (hμ : 0 ≤ μ) (hN : 0 ≤ N) :
    0 ≤ (n + 2 + τ) * (τ⁻¹ * c + k * μ * N) := by
  have a : (0 : Rat) ≤ n := Rat.natCast_nonneg
  exact Rat.mul_nonneg (by grind) (Rat.add_nonneg (Rat.mul_nonneg (inv_nonneg' (Rat.le_of_lt hτ)) hc)
    (Rat.mul_nonneg (Rat.mul_nonneg hk hμ) hN))
theorem sum_bnd {β : Type} (l : List β) {V C N : β → Rat} {a i k C0 N0 : Rat} (ha : 0 ≤ a) (hi : 0 ≤ i) (hk : 0 ≤ k)
    (h : ∀ o ∈ l, V o ≤ a * (i * C o + k * N o)) (hC : lsum l C ≤ C0) (hN : lsum l N ≤ N0) : lsum l V ≤ a * (i * C0 + k * N0) := by
  refine Rat.le_trans (lsum_le h) ?_
  rw [lsum_mul_left, lsum_add, lsum_mul_left, lsum_mul_left]
  have a1 := Rat.mul_le_mul_of_nonneg_left hC hi
  have a2 := Rat.mul_le_mul_of_nonneg_left hN hk
  exact Rat.mul_le_mul_of_nonneg_left (by grind) ha
theorem chain {τ t μ C N : Rat} (n : Nat) (hτ : 0 < τ) (hμ : 0 ≤ μ) (hN : 0 ≤ N) :
    ((n : Rat) + 2 + (τ + 1)) * ((τ + 1)⁻¹ * ((τ + 1) * (τ⁻¹ * C + 8 * t * μ * N)) + cost n (t + 1) * μ * N) ≤
      (((n + 1 : Nat) : Rat) + 2 + τ) * (τ⁻¹ * C + cost (n + 1) t * μ * N) := by
  have a : (0 : Rat) ≤ n := Rat.natCast_nonneg
  have e : (τ + 1)⁻¹ * (τ + 1) = 1 := Rat.inv_mul_cancel _ (by grind)
  have e2 : ((n + 1 : Nat) : Rat) = n + 1 := by rw [Rat.natCast_add]; rfl
  have p := Rat.mul_nonneg hμ hN
  rw [← Rat.mul_assoc (τ + 1)⁻¹, e, Rat.one_mul, e2, show (n : Rat) + 2 + (τ + 1) = n + 1 + 2 + τ by grind]
  refine Rat.mul_le_mul_of_nonneg_left ?_ (by grind)
  unfold cost
  rw [e2]
  generalize τ⁻¹ * C = z
  have e3 : (4 * ((n : Rat) + 1) * (2 * t + (n + 1)) + 4) * μ * N =
      8 * t * μ * N + (4 * n * (2 * (t + 1) + n) + 4) * μ * N + 4 * (μ * N) := by grind
  rw [e3]
  generalize (4 * (n : Rat) * (2 * (t + 1) + n) + 4) * μ * N = w
  generalize 8 * t * μ * N = u
  grind

end Skel.Q.Co
