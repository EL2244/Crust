import Model.QM.Coll4
namespace Skel.Q
open Skel Skel.Dist Classical
set_option linter.unusedSectionVars false
variable {X Y Z : Type} [DecidableEq X] [DecidableEq Z] {R : Reg X Y} {uY : List Y} {zs : List X}

def collF (φ : Y → Z) (o : X × X) : Prog X Y Bool :=
  .ask o.1 fun y => .ask o.2 fun y' => .ret (decide (o.1 ≠ o.2 ∧ φ y = φ y'))

namespace Co
noncomputable def VV (uY : List Y) (zs : List X) (G : QP R X Y Bool) (F : R.B → Db X Y → Rat) : Rat :=
  (M uY zs).E fun D => ful zs D * ev (tb R.y0 D) ind G (Ph uY zs F D)

theorem leaf (φ : Y → Z) (x x' : X) (hx : x ∈ zs) (hx' : x' ∈ zs) (D : Db X Y) (n : Rat) (hn : 0 ≤ n) :
    ful zs D * (n * ind (decide (x ≠ x' ∧ φ (tb R.y0 D x) = φ (tb R.y0 D x')))) ≤ idiag φ x x' D * n := by
  have p := Rat.mul_nonneg (idiag_nn φ x x' D) hn
  unfold ful
  split
  · next h =>
    by_cases c : x ≠ x' ∧ φ (tb R.y0 D x) = φ (tb R.y0 D x')
    · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (h x hx)
      obtain ⟨y', hy'⟩ := Option.ne_none_iff_exists'.1 (h x' hx')
      have e : idiag φ x x' D = 1 := if_pos ⟨y, y', hy, hy', by have := c.2; simpa only [tb, hy, hy', Option.getD_some] using this⟩
      rw [e, decide_eq_true c, ind_true, Rat.mul_one]; exact Rat.le_refl
    · rw [decide_eq_false c, ind_false, Rat.mul_zero, Rat.mul_zero]; exact p
  · rw [Rat.zero_mul]; exact p

theorem main (φ : Y → Z) (hY : Full uY) (hn : zs.Nodup) (hp : ∀ x ∈ R.pts, x ∈ zs) {μ : Rat}
    (hμ : ∀ y', (unif uY).E (fun y => if φ y = φ y' then 1 else 0) ≤ μ) (T : QP R X Y (X × X)) (n : Nat) (t τ : Rat)
    (F : R.B → Db X Y → Rat) (hT : T.Budget (fun _ => 1) 1 n) (hc : Cov zs (T.bind fun o => .ofProg (collF φ o))) (ht : 0 ≤ t)
    (hτ : 0 < τ) (hs : Small zs t F) :
    VV uY zs (T.bind fun o => .ofProg (collF φ o)) F ≤
      (n + 2 + τ) * (τ⁻¹ * CC φ uY zs R.uB F + cost n t * μ * NN uY zs R.uB F) := by
  have hne : uY ≠ [] := List.ne_nil_of_mem (hY.all R.y0)
  have μ0 : 0 ≤ μ := Rat.le_trans (E_nonneg _ fun y => by split <;> decide) (hμ R.y0)
  have hμ' : ∀ y', (unif uY).E (fun y => @ite _ (φ y = φ y') (propDecidable _) 1 0) ≤ μ := fun y' =>
    Rat.le_trans (le_of_eq' (E_congr _ fun y => by congr)) (hμ y')
  have step : ∀ {β : Type} (S : St X Y R.B β zs R.uB) (V : β → Rat) (n : Nat) (t τ : Rat) (F : R.B → Db X Y → Rat), 0 ≤ t → 0 < τ →
      Small zs t F → (∀ o, V o ≤ (n + 2 + (τ + 1)) * ((τ + 1)⁻¹ * CC φ uY zs R.uB (S.app uY F o) +
        cost n (t + 1) * μ * NN uY zs R.uB (S.app uY F o))) →
      lsum S.lo V ≤ (((n + 1 : Nat) : Rat) + 2 + τ) * (τ⁻¹ * CC φ uY zs R.uB F + cost (n + 1) t * μ * NN uY zs R.uB F) := by
    intro β S V n t τ F ht hτ hs h
    have a : (0 : Rat) ≤ n := Rat.natCast_nonneg
    have k := cost_ge (t := t + 1) (by grind) n
    exact Rat.le_trans (sum_bnd S.lo (by grind) (inv_nonneg' (by grind)) (Rat.mul_nonneg (by grind) μ0) (fun o _ => h o)
      (S.app_C φ hne hμ' hτ ht hs) (S.app_N hne F)) (chain n hτ μ0 (NN_nn _ _))
  induction T generalizing n t τ F with
  | ret o =>
    have k := cost_ge ht n
    have a : (0 : Rat) ≤ n := Rat.natCast_nonneg
    have c0 := CC_nn (uY := uY) (zs := zs) φ R.uB F
    have n0 := NN_nn (uY := uY) (zs := zs) R.uB F
    by_cases e : o.1 = o.2
    · refine Rat.le_trans (le_of_eq' ?_) (bnd_nn n hτ c0 (by grind) μ0 n0)
      refine (E_congr _ fun D => ?_).trans (E_zero _)
      show ful zs D * (_ * ind (decide (o.1 ≠ o.2 ∧ _))) = 0
      rw [decide_eq_false fun c => c.1 e, ind_false, Rat.mul_zero, Rat.mul_zero]
    · have hx : o.1 ∈ zs := hc.1
      have hx' : o.2 ∈ zs := (hc.2 R.y0).1
      have h1 : VV uY zs ((QP.ret o).bind fun o => .ofProg (collF φ o)) F ≤
          lsum R.uB fun b => (M uY zs).E fun D => idiag φ o.1 o.2 D * (Tl uY zs (F b) D * Tl uY zs (F b) D) := by
        simp only [← E_lsum, lsum_mul_left]
        exact E_mono _ fun D => leaf φ o.1 o.2 hx hx' D _ (R.nrm_nonneg _)
      have h2 := lsum_le (u := R.uB) fun b _ => last φ hne hn hμ' hτ hx hx' e (F b)
      rw [lsum_mul_left, lsum_add, lsum_mul_left, lsum_mul_left] at h2
      refine Rat.le_trans h1 (Rat.le_trans h2 ?_)
      show (τ + 2) * (τ⁻¹ * CC φ uY zs R.uB F + 4 * μ * NN uY zs R.uB F) ≤ _
      have z0 := Rat.mul_nonneg (inv_nonneg' (Rat.le_of_lt hτ)) c0
      have p := Rat.mul_nonneg μ0 n0
      have q := Rat.mul_le_mul_of_nonneg_right k p
      rw [Rat.mul_assoc 4, Rat.mul_assoc (cost n t)]
      generalize τ⁻¹ * CC φ uY zs R.uB F = z at *
      generalize μ * NN uY zs R.uB F = w at *
      exact mul_le_mul' (by grind) (by grind) (by grind) (by grind)
  | ask x k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have : 1 ≤ n := hT.1; omega⟩
    have hx : x ∈ zs := hc.1
    refine Rat.le_trans (le_of_eq' ?_) (step (readSt R hY hx)
      (fun y => VV uY zs ((k y).bind fun o => .ofProg (collF φ o)) ((readSt R hY hx).app uY F y)) m t τ F ht hτ hs fun y =>
        ih y m (t + 1) (τ + 1) _ (hT.2 y) (hc.2 y) (by grind) (by grind) ((readSt R hY hx).app_small hn hs y))
    unfold VV
    rw [← E_lsum]
    refine E_congr _ fun D => ?_
    rw [lsum_mul_left]
    refine congrArg _ ?_
    show ev _ ind ((k (tb R.y0 D x)).bind _) _ = lsum uY _
    rw [← lsum_ite_eq hY.nodup (hY.all (tb R.y0 D x))
      (fun y => ev (tb R.y0 D) ind ((k y).bind fun o => .ofProg (collF φ o)) (Ph uY zs F D))]
    refine lsum_congr fun y _ => ?_
    rw [Ph_read hY hn hx]
    split
    · rfl
    · exact (ev_zero _ _ _).symm
  | coin d k ih =>
    have kk := cost_ge ht n
    refine Rat.le_trans (le_of_eq' (b := d.E fun b => VV uY zs ((k b).bind fun o => .ofProg (collF φ o)) F) ?_)
      (E_le_const _ (bnd_nn n hτ (CC_nn _ _ _) (by grind) μ0 (NN_nn _ _)) fun b hb => ih b n t τ F (hT b hb) (hc b hb) ht hτ hs)
    unfold VV
    rw [E_comm]
    exact E_congr _ fun D => (E_mul_left _ _ _).symm
  | meas I k ih =>
    have kk := cost_ge ht n
    have a : (0 : Rat) ≤ n := Rat.natCast_nonneg
    refine Rat.le_trans (le_of_eq' (b := lsum I.l fun o => VV uY zs ((k o).bind fun o => .ofProg (collF φ o)) (mat (I.M o) F)) ?_)
      (sum_bnd I.l (by grind) (inv_nonneg' (Rat.le_of_lt hτ)) (Rat.mul_nonneg (by grind) μ0)
        (fun o ho => ih o n t τ _ (hT o) (hc o ho) ht hτ (mat_small hs _)) (mat_C φ I F) (mat_N I F))
    unfold VV
    rw [← E_lsum]
    refine E_congr _ fun D => ?_
    rw [lsum_mul_left]
    simp only [Ph_mat]
    rfl
  | qry ov k ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have : 1 ≤ n := hT.1; omega⟩
    refine Rat.le_trans (le_of_eq' ?_) (step (qrySt R hp ov)
      (fun _ => VV uY zs (k.bind fun o => .ofProg (collF φ o)) ((qrySt R hp ov).app uY F ())) m t τ F ht hτ hs fun _ =>
        ih m (t + 1) (τ + 1) _ hT.2 hc (by grind) (by grind) ((qrySt R hp ov).app_small hn hs ()))
    show _ = VV uY zs _ _ + 0
    rw [Rat.add_zero]
    unfold VV
    simp only [Ph_qry hne hn hp]
    rfl

theorem fig {v μ c : Rat} (q : Nat) (hc : 0 < c) (hμ : 0 ≤ μ) (h : c * v ≤ (q + 2 + 1) * (1⁻¹ * 0 + cost q 0 * μ * c)) :
    v ≤ 4 * ((q + 4 : Nat) : Rat) ^ 3 * μ := by
  have a : (0 : Rat) ≤ q := Rat.natCast_nonneg
  have e : ((q + 4 : Nat) : Rat) = q + 4 := by rw [Rat.natCast_add]; rfl
  have h1 : c * v ≤ c * (((q : Rat) + 3) * cost q 0 * μ) := Rat.le_trans h (le_of_eq' (by grind))
  have h2 : v ≤ ((q : Rat) + 3) * cost q 0 * μ := Rat.le_of_mul_le_mul_left h1 hc
  refine Rat.le_trans h2 (Rat.mul_le_mul_of_nonneg_right ?_ hμ)
  have s := Rat.mul_nonneg a a
  rw [e]; unfold cost
  have e2 : 4 * ((q : Rat) + 4) ^ 3 = (q + 3) * (4 * q * (2 * 0 + q) + 4) + (36 * (q * q) + 188 * q + 244) := by grind
  rw [e2]; grind
end Co

open Co in
theorem collφ (φ : Y → Z) (hY : Full uY) {μ : Rat} (hμ : ∀ y', (unif uY).E (fun y => if φ y = φ y' then 1 else 0) ≤ μ)
    (T : QP R X Y (X × X)) (q : Nat) (hT : T.Budget (fun _ => 1) 1 q) :
    val uY [] (T.bind fun o => .ofProg (collF φ o)) ≤ 4 * ((q + 4 : Nat) : Rat) ^ 3 * μ := by
  have hne : uY ≠ [] := List.ne_nil_of_mem (hY.all R.y0)
  have μ0 : 0 ≤ μ := Rat.le_trans (E_nonneg _ fun y => by split <;> decide) (hμ R.y0)
  obtain ⟨zs, hn, hp, _, hc⟩ := exists_cov hY (T.bind fun o => .ofProg (collF φ o)) []
  let F0 : R.B → Db X Y → Rat := fun b D => R.v0 b * emp zs D
  have sm : Small zs 0 F0 := fun b D hD => by
    have : emp zs D = 0 := if_neg fun h => by
      have e : cnt zs D = 0 := (lsum_congr fun z hz => if_pos (h z hz)).trans (lsum_zero _)
      rw [e] at hD; exact Rat.lt_irrefl hD
    show R.v0 b * emp zs D = 0
    rw [this, Rat.mul_zero]
  have h := main φ hY hn hp hμ T q 0 1 F0 hT hc Rat.le_refl (by decide) sm
  have eN : NN uY zs R.uB F0 = (1 / 2) ^ zs.length := by
    rw [← M_emp hne hn]
    unfold NN
    rw [← E_lsum]
    refine E_congr _ fun D => ?_
    have e : ∀ b, F0 b D * F0 b D = (R.v0 b * R.v0 b) * emp zs D := fun b => by
      show R.v0 b * emp zs D * (R.v0 b * emp zs D) = _
      unfold emp; split <;> grind
    simp only [e, lsum_mul_right]
    rw [show (lsum R.uB fun b => R.v0 b * R.v0 b) = 1 from Reg.nrm_v0, Rat.one_mul]
  have eC : CC φ uY zs R.uB F0 = 0 := by
    refine (lsum_congr fun b _ => (E_congr _ fun D => ?_).trans (E_zero _)).trans (lsum_zero _)
    show icol φ zs D * (R.v0 b * emp zs D * (R.v0 b * emp zs D)) = 0
    unfold icol emp
    split
    · next c =>
      obtain ⟨z, hz, _, _, _, y, _, e, _⟩ := c
      rw [if_neg fun h => by rw [h z hz] at e; cases e]; grind
    · exact Rat.zero_mul _
  have eV : VV uY zs (T.bind fun o => .ofProg (collF φ o)) F0 =
      (1 / 2) ^ zs.length * val uY [] (T.bind fun o => .ofProg (collF φ o)) := by
    rw [val_eq hY hn hp _ hc, ← M_ful hn]
    refine E_congr _ fun D => ?_
    have e : Ph uY zs F0 D = fun b => R.v0 b * ful zs D := funext fun b => congrFun (Tl_init hne hn (R.v0 b)) D
    rw [e, over_nil]
    unfold ful
    split
    · simp only [Rat.mul_one]
    · simp only [Rat.zero_mul]
  rw [eN, eC, eV] at h
  exact fig q (Rat.pow_pos (by decide +kernel)) μ0 h

theorem coll4 : StmtColl fun q => 4 * ((q + 4 : Nat) : Rat) ^ 3 := by
  intro X Y _ _ R uY r hY hr T q hT
  refine collφ (fun y => y) hY (fun y' => le_of_eq' ?_) T q hT
  have l : (uY.length : Rat) ≠ 0 := fun e => by rw [e, Rat.zero_mul] at hr; exact absurd hr (by decide)
  rw [E_unif, lsum_congr (g := fun y => if y' = y then (fun _ => (1 : Rat)) y else 0) (fun y _ => by
    by_cases e : y = y'
    · rw [if_pos e, if_pos e.symm]
    · rw [if_neg e, if_neg fun e' => e e'.symm]), lsum_ite_eq hY.nodup (hY.all y'), Rat.mul_one]
  have := Rat.inv_mul_cancel _ l
  grind

end Skel.Q
