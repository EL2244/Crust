import Model.PP.CoreFillA
set_option linter.unusedSectionVars false
namespace E2E.PP.Fill
open Lean.Grind MM Fields Classical
open MM.Packed MM.Packed.Lay MM.Index MM.Packed.Layout
open Par (upE)

theorem eltAt_coord {F E : Type} [Field F] [Field E] (X : Ext F E) {v : Nat → F} {o : Nat} {e : E}
    (h : ∀ x, x < X.dim → v (o + x) = X.coord e x) : eltAt X v o = e := (X.ofCoords_congr h).trans (X.ofCoords_coord e)
theorem eltAt_inj {F E : Type} [Field F] [Field E] (X : Ext F E) {v w : Nat → F} {o : Nat} (h : eltAt X v o = eltAt X w o)
    {n : Nat} (h1 : o ≤ n) (h2 : n < o + X.dim) : v n = w n := by
  have := X.ofCoords_inj h (n - o) (by omega)
  rwa [show o + (n - o) = n by omega] at this
section
variable {E : Type} [Field E]
theorem solve1 {w : E} (hw : w ≠ 0) (x r : E) : w * (w⁻¹ * (x - r)) + r = x := by
  have := Field.mul_inv_cancel hw; grind
theorem solve2 (x r : E) : x - r + r = x := by grind
theorem solve3 (x r : E) : x + r - r = x := by grind
theorem canc1 {w x y r : E} (hw : w ≠ 0) (e : w * x + r = w * y + r) : x = y := by
  have := Field.mul_inv_cancel hw; grind
theorem canc2 {x y r : E} (e : x - r = y - r) : x = y := by grind
theorem canc3 {x y r : E} (e : x + r = y + r) : x = y := by grind
end
theorem dimP : XP.dim = 12 := spec_fields.1.1
theorem dimQ : XQ.dim = 32 := spec_fields.2.1.1
noncomputable def tailE {F E : Type} [Field F] [Field E] (X : Ext F E) (γ : E) (n : Nat) (v : Nat → F) : E :=
  lsum (List.range n) fun k => γ ^ (k + 1) * X.emb (v k)
theorem tailE_congr {F E : Type} [Field F] [Field E] (X : Ext F E) (γ : E) {n : Nat} {v w : Nat → F} (h : ∀ k, k < n → v k = w k) :
    tailE X γ n v = tailE X γ n w := lsum_congr fun k hk => by rw [h k (List.mem_range.1 hk)]

section defs
variable (R : Par) (c0 : List Common)
theorem cmbS_eq (v : Nat → FP) : cmbS R c0 v = eltAt XP v (nS R.task) + tailE XP (R.lay c0).γ (nS R.task) v := rfl
theorem cmbW_eq (v : Nat → FP) : cmbW R c0 v = eltAt XP v (nW R.task) + tailE XP (R.lay c0).γ (nW R.task) v := rfl
theorem cmbQ_eq (v : Nat → Fq) :
    cmbQ R c0 v = eltAt XQ v (2816 * R.task.Kc) + tailE XQ (R.pCoinQ c0) (2816 * R.task.Kc) v := rfl
noncomputable def wt0 : EP := (R.lay c0).Φ.l0 (R.lay c0).γ2
noncomputable def rS (a : Nat → Nat → FP) (g : Nat) : EP × EP :=
  restS (layG R c0) (R.lay c0).Φ (R.lay c0).ς (R.lay c0).γ (R.lay c0).γ1 (R.lay c0).γ2 R.kap a g
noncomputable def rW (b : Nat → FP) : EP × EP := restW (layG R c0) (R.lay c0).Φ (R.lay c0).γ (R.lay c0).γ1 (R.lay c0).γ2 b
noncomputable def hv1 (a : Nat → Nat → FP) (b : Nat → FP) (j : Nat) : EP :=
  (R.lay c0).P.Hv1 (R.lay c0).Φ (thru R a) (upE b) (R.lay c0).ς (R.lay c0).γ ((R.lay c0).Φ.e1 j)
noncomputable def hv2 (a : Nat → Nat → FP) (b : Nat → FP) (j : Nat) : EP :=
  (R.lay c0).P.Hv2 (R.lay c0).Φ (thru R a) (upE b) (R.lay c0).ς (R.lay c0).γ (R.lay c0).γ1 ((R.lay c0).Φ.e2 j)

variable (a : Nat → Nat → FP) (b : Nat → FP) (a0 : Nat → Nat → FP) (b0 : Nat → FP)
noncomputable def midS (n g : Nat) : FP :=
  if LowS R n then a0 n g
  else if n < R.task.n0 - 24 then XP.coord ((wt0 R c0)⁻¹ * ((xyS R c0 a b g).1 - (rS R c0 a0 g).1)) (n - (R.task.n0 - 36))
  else XP.coord ((wt0 R c0)⁻¹ * ((xyS R c0 a b g).2 - (rS R c0 a0 g).2)) (n - (R.task.n0 - 24))
noncomputable def fS (n g : Nat) : FP :=
  if RetS R n then a0 n g else if n < nS R.task + 12 ∧ g < R.kap then
    (if n < nS R.task then midS R c0 a b a0 n g
     else XP.coord (cmbS R c0 (a · g) - tailE XP (R.lay c0).γ (nS R.task) (midS R c0 a b a0 · g)) (n - nS R.task))
  else 0
noncomputable def pairW (e : Nat) : EP :=
  if e = 2 * R.task.M1 + 2 then (wt0 R c0)⁻¹ * ((xyW R c0 a b).1 - (rW R c0 b0).1)
  else (wt0 R c0)⁻¹ * ((xyW R c0 a b).2 - (rW R c0 b0).2)
noncomputable def withEl (el : Nat → EP) (n : Nat) : FP :=
  if LowW R n then b0 n else if n < oE R.task + 48 then b n else XP.coord (el ((n - oE R.task) / 12)) ((n - oE R.task) % 12)
noncomputable def elW (e : Nat) : EP :=
  if e < 2 * R.task.M1 + 2 then sum1 R c0 a b (e - 3) + hv1 R c0 a0 b0 (e - 3)
  else if e < 2 * R.task.M1 + 4 then pairW R c0 a b b0 e
  else
    let j := if e = 2 * R.task.M1 + 4 then 0 else e - (2 * R.task.M1 + 3)
    sum2 R c0 a b j + hv2 R c0 (fS R c0 a b a0) (withEl R b b0 (pairW R c0 a b b0)) j
noncomputable def fW (n : Nat) : FP :=
  if n < nW R.task then withEl R b b0 (elW R c0 a b a0 b0) n
  else if n < nW R.task + 12 then
    XP.coord (cmbW R c0 b - tailE XP (R.lay c0).γ (nW R.task) (withEl R b b0 (elW R c0 a b a0 b0))) (n - nW R.task)
  else 0
noncomputable def fQ (c c1 : Nat → Fq) (n : Nat) : Fq :=
  if n < 2816 * R.task.Kc then c1 n
  else if n < 2816 * R.task.Kc + 32 then
    XQ.coord (cmbQ R c0 c - tailE XQ (R.pCoinQ c0) (2816 * R.task.Kc) c1) (n - 2816 * R.task.Kc)
  else if n < R.task.n2 then c n else 0
end defs

section
variable {R : Par} (h : R.Ok) (k : R.pk) (c0 : List Common)
include h k
theorem kap_eq : R.kap = R.task.κ := (task_eq h k).2.2.1.symm
theorem thru_eq (a : Nat → Nat → FP) : thru R a = th (layG R c0) R.task.κ a := by rw [← kap_eq h k]; rfl
def AS (R : Par) (a a' : Nat → Nat → FP) : Prop := ∀ n g, LowS R n → g < R.kap → a n g = a' n g
theorem AS.ag {a a' : Nat → Nat → FP} (e : AS R a a') : AgS R.task a a' := fun n g hn hg => e n g hn (kap_eq h k ▸ hg)

theorem trueOn_ag {a a' : Nat → Nat → FP} {b b' : Nat → FP} (ha : AS R a a') (hb : AgW R.task b b') (t : TrueOn R c0 a b) :
    TrueOn R c0 a' b' := by
  have o := (layG_ok h k c0).1
  unfold TrueOn at t ⊢
  rw [thru_eq h k c0] at t ⊢
  exact ⟨fun x hx g hg => (err_ag o (ha.ag h k) hb x (kap_eq h k ▸ hg)).symm.trans (t.1 x hx g hg),
    fun x hx => (err'_ag o hb _ _ x).symm.trans (t.2 x hx)⟩
theorem xyS_eq (a : Nat → Nat → FP) (b : Nat → FP) {g : Nat} (hg : g < R.kap) : xyS R c0 a b g =
    (wt0 R c0 * eltAt XP (a · g) (R.task.n0 - 36) + (rS R c0 a g).1, wt0 R c0 * eltAt XP (a · g) (R.task.n0 - 24) + (rS R c0 a g).2) := by
  have := lxy_eq (layG_ok h k c0).1 (R.lay c0).Φ (R.lay c0).ς (R.lay c0).γ (R.lay c0).γ1 (R.lay c0).γ2 a (upE b) (kap_eq h k ▸ hg)
  unfold xyS rS
  rw [thru_eq h k c0, kap_eq h k]
  exact Prod.ext this.1 this.2
theorem xyW_eq (a : Nat → Nat → FP) (b : Nat → FP) : xyW R c0 a b =
    (wt0 R c0 * eltAt XP b (oE R.task + 12 * (2 * R.task.M1 + 2)) + (rW R c0 b).1,
     wt0 R c0 * eltAt XP b (oE R.task + 12 * (2 * R.task.M1 + 3)) + (rW R c0 b).2) :=
  have := lxy'_eq (layG_ok h k c0).1 (R.lay c0).Φ (R.lay c0).γ (R.lay c0).γ1 (R.lay c0).γ2 (thru R a) b
  Prod.ext this.1 this.2
theorem sum1_eq (a : Nat → Nat → FP) (b : Nat → FP) {j : Nat} (h1 : 1 ≤ j) (h2 : j < 2 * R.task.M1 - 1) :
    sum1 R c0 a b j = eltAt XP b (oE R.task + 12 * (3 + j)) - hv1 R c0 a b j :=
  congrArg (· - hv1 R c0 a b j) (h1_fn (layG_ok h k c0).1 b h1 h2)
theorem sum2_eq (a : Nat → Nat → FP) (b : Nat → FP) {j : Nat} (h1 : j ≠ 1) (h2 : j < 2 * R.task.M2 + 1) :
    sum2 R c0 a b j = eltAt XP b (oE R.task + 12 * e2 R.task j) - hv2 R c0 a b j :=
  congrArg (· - hv2 R c0 a b j) (h2_fn (layG_ok h k c0).1 b h1 h2)
theorem rS_ag {a a' : Nat → Nat → FP} (ha : AS R a a') {g : Nat} (hg : g < R.kap) : rS R c0 a g = rS R c0 a' g := by
  unfold rS; rw [kap_eq h k]; exact restS_ag (layG_ok h k c0).1 (ha.ag h k) _ _ _ _ _ (kap_eq h k ▸ hg)
theorem rW_ag {b b' : Nat → FP} (hb : AgW R.task b b') : rW R c0 b = rW R c0 b' := restW_ag (layG_ok h k c0).1 hb _ _ _ _
theorem hv1_ag {a a' : Nat → Nat → FP} {b b' : Nat → FP} (ha : AS R a a') (hb : AgW R.task b b') (j : Nat) :
    hv1 R c0 a b j = hv1 R c0 a' b' j := by
  unfold hv1; rw [thru_eq h k c0, thru_eq h k c0]; exact Hv1_ag (layG_ok h k c0).1 (ha.ag h k) hb _ _ _ _
theorem hv2_ag {a a' : Nat → Nat → FP} {b b' : Nat → FP} (ha : AS R a a') (hb : AgW R.task b b')
    (e1 : ∀ g, g < R.kap → eltAt XP (a · g) (R.task.n0 - 36) = eltAt XP (a' · g) (R.task.n0 - 36) ∧
      eltAt XP (a · g) (R.task.n0 - 24) = eltAt XP (a' · g) (R.task.n0 - 24))
    (e2 : eltAt XP b (oE R.task + 12 * (2 * R.task.M1 + 2)) = eltAt XP b' (oE R.task + 12 * (2 * R.task.M1 + 2)) ∧
      eltAt XP b (oE R.task + 12 * (2 * R.task.M1 + 3)) = eltAt XP b' (oE R.task + 12 * (2 * R.task.M1 + 3))) (j : Nat) :
    hv2 R c0 a b j = hv2 R c0 a' b' j := by
  unfold hv2; rw [thru_eq h k c0, thru_eq h k c0]
  exact Hv2_ag (layG_ok h k c0).1 (ha.ag h k) hb (fun g hg => e1 g (kap_eq h k ▸ hg)) e2 _ _ _ _ _

omit h k in
theorem idxS (T : Task) : Lay.base T + 12 = T.n0 ∧ 36 ≤ T.n0 ∧ Lay.base T ≤ nS T := by
  have := n0_eq T; unfold nS Lay.base; omega
theorem idxW : baseW R.task = oE R.task + 12 * (2 * R.task.M1 + 4 + 2 * R.task.M2) ∧ baseW R.task ≤ nW R.task ∧
    1 ≤ R.task.M1 ∧ 1 ≤ R.task.M2 ∧ R.task.n2 = 2816 * R.task.Kc + 64 :=
  ⟨baseW_eq.1, baseW_eq.2.2, (M_facts h k).2.2.1, (M_facts h k).2.2.2, rfl⟩

theorem withEl_elt (b b0 : Nat → FP) (el : Nat → EP) {e : Nat} (h1 : 4 ≤ e) (h2 : e < 2 * R.task.M1 + 4 + 2 * R.task.M2)
    {v : Nat → FP} (hv : ∀ n, n < nW R.task → v n = withEl R b b0 el n) : eltAt XP v (oE R.task + 12 * e) = el e :=
  eltAt_coord XP fun x hx => by
    have i := idxW h k
    rw [dimP] at hx
    rw [hv (oE R.task + 12 * e + x) (by omega)]
    unfold withEl
    rw [if_neg (by unfold LowW RetW; omega), if_neg (by omega), show oE R.task + 12 * e + x - oE R.task = 12 * e + x by omega,
      divmod_div _ hx, divmod_mod _ hx]

theorem fS_mid (a b a0) (n g : Nat) (h1 : n < nS R.task) (h2 : g < R.kap) : fS R c0 a b a0 n g = midS R c0 a b a0 n g := by
  unfold fS
  by_cases c : RetS R n
  · rw [if_pos c]; unfold midS; rw [if_pos (show LowS R n from Or.inr c)]
  · rw [if_neg c, if_pos (show n < nS R.task + 12 ∧ g < R.kap from ⟨by omega, h2⟩), if_pos h1]
theorem fS_low (a b a0) : AS R (fS R c0 a b a0) a0 := fun n g hn hg => by
  have iS := idxS R.task
  rw [fS_mid h k c0 a b a0 n g (by unfold LowS RetS at hn; omega) hg]; exact if_pos hn
theorem fW_low (a b a0 b0) : AgW R.task (fW R c0 a b a0 b0) b0 := fun n hn => by
  have iW := idxW h k
  unfold fW; rw [if_pos (by unfold LoW at hn; omega)]; exact if_pos hn

variable (hc : CoinsOk R c0)
include hc
theorem wt0_ne : wt0 R c0 ≠ 0 := Fold.l0_ne (P_ok h k c0).fold hc.2

theorem fill_tg (a b c a0 b0 c1) (t0 : TrueOn R c0 a0 b0) (r : SameRet R a a0 b b0) :
    Tg R c0 a b c (fS R c0 a b a0) (fW R c0 a b a0 b0) (fQ R c0 c c1) := by
  have iS := idxS R.task
  have iW := idxW h k
  have w := wt0_ne h k c0 hc
  have mS := fS_mid h k c0 a b a0
  have lS := fS_low h k c0 a b a0
  have mW : ∀ n, n < nW R.task → fW R c0 a b a0 b0 n = withEl R b b0 (elW R c0 a b a0 b0) n := fun n h1 => if_pos h1
  have lE : ∀ el, AgW R.task (withEl R b b0 el) b0 := fun el n hn => if_pos hn
  have lW := fW_low h k c0 a b a0 b0
  have eW := fun e h1 h2 => withEl_elt h k b b0 (elW R c0 a b a0 b0) (e := e) h1 h2 mW
  have eP := fun e h1 h2 => withEl_elt h k b b0 (pairW R c0 a b b0) (e := e) h1 h2 fun _ _ => rfl
  have pw : ∀ e, 2 * R.task.M1 + 2 ≤ e → e < 2 * R.task.M1 + 4 → elW R c0 a b a0 b0 e = pairW R c0 a b b0 e := fun e h1 h2 => by
    unfold elW; rw [if_neg (by omega), if_pos h2]
  refine ⟨trueOn_ag h k c0 (fun n g x y => (lS n g x y).symm) (fun n x => (lW n x).symm) t0, ⟨fun n hn => funext fun g => ?_,
    fun n hn => (lW n (Or.inr hn)).trans (r.2 n hn)⟩, fun n g h1 h2 => (if_neg h1).trans (if_neg h2), fun n hn => ?_, fun n hn => ?_, fun g hg => ?_,
    fun g hg => ?_, ?_, ?_, fun n h1 h2 => ?_, fun j h1 h2 => ?_, fun j h1 h2 => ?_, ?_, fun x hx => ?_⟩
  · exact (if_pos hn).trans (congrFun (r.1 n hn) g)
  · unfold fW; rw [if_neg (by omega), if_neg hn]
  · unfold fQ; rw [if_neg (by omega), if_neg (by omega), if_neg hn]
  · have e1 : eltAt XP (fS R c0 a b a0 · g) (R.task.n0 - 36) = (wt0 R c0)⁻¹ * ((xyS R c0 a b g).1 - (rS R c0 a0 g).1) :=
      eltAt_coord XP fun x hx => by
        rw [dimP] at hx
        refine (mS _ g (by omega) hg).trans ?_
        unfold midS
        rw [if_neg (by unfold LowS RetS; omega), if_pos (by omega), Nat.add_sub_cancel_left]
    have e2 : eltAt XP (fS R c0 a b a0 · g) (R.task.n0 - 24) = (wt0 R c0)⁻¹ * ((xyS R c0 a b g).2 - (rS R c0 a0 g).2) :=
      eltAt_coord XP fun x hx => by
        rw [dimP] at hx
        refine (mS _ g (by omega) hg).trans ?_
        unfold midS
        rw [if_neg (by unfold LowS RetS; omega), if_neg (by omega), Nat.add_sub_cancel_left]
    rw [xyS_eq h k c0 (fS R c0 a b a0) _ hg, rS_ag h k c0 lS hg, e1, e2]
    exact Prod.ext (solve1 w _ _) (solve1 w _ _)
  · have e1 : eltAt XP (fS R c0 a b a0 · g) (nS R.task)
        = cmbS R c0 (a · g) - tailE XP (R.lay c0).γ (nS R.task) (midS R c0 a b a0 · g) := eltAt_coord XP fun x hx => by
      rw [dimP] at hx
      show fS R c0 a b a0 _ g = _
      unfold fS; rw [if_neg (by unfold RetS; omega), if_pos ⟨by omega, hg⟩, if_neg (by omega), Nat.add_sub_cancel_left]
    have e2 : tailE XP (R.lay c0).γ (nS R.task) (fS R c0 a b a0 · g) = tailE XP (R.lay c0).γ (nS R.task) (midS R c0 a b a0 · g) :=
      tailE_congr XP _ fun n hn => mS n g hn hg
    rw [cmbS_eq R c0 (fS R c0 a b a0 · g), e1, e2]
    exact solve2 _ _
  · rw [xyW_eq h k c0 (fS R c0 a b a0), rW_ag h k c0 lW, eW (2 * R.task.M1 + 2) (by omega) (by omega),
      eW (2 * R.task.M1 + 3) (by omega) (by omega), pw (2 * R.task.M1 + 2) (by omega) (by omega),
      pw (2 * R.task.M1 + 3) (by omega) (by omega)]
    unfold pairW
    rw [if_pos rfl, if_neg (by omega)]
    exact Prod.ext (solve1 w _ _) (solve1 w _ _)
  · have e1 : eltAt XP (fW R c0 a b a0 b0) (nW R.task)
        = cmbW R c0 b - tailE XP (R.lay c0).γ (nW R.task) (withEl R b b0 (elW R c0 a b a0 b0)) := eltAt_coord XP fun x hx => by
      rw [dimP] at hx
      unfold fW; rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    rw [cmbW_eq R c0 (fW R c0 a b a0 b0), e1, tailE_congr XP _ mW]
    exact solve2 _ _
  · rw [mW n (by omega)]; unfold withEl; rw [if_neg (by unfold LowW RetW; omega), if_pos h2]
  · rw [sum1_eq h k c0 (fS R c0 a b a0) _ h1 h2, eW (3 + j) (by omega) (by omega), hv1_ag h k c0 lS lW]
    unfold elW; rw [if_pos (by omega), Nat.add_sub_cancel_left]
    exact solve3 _ _
  · have e : 2 * R.task.M1 + 4 ≤ e2 R.task j ∧ e2 R.task j < 2 * R.task.M1 + 4 + 2 * R.task.M2 ∧
        (if e2 R.task j = 2 * R.task.M1 + 4 then 0 else e2 R.task j - (2 * R.task.M1 + 3)) = j := by
      unfold e2
      by_cases c : j = 0
      · rw [if_pos c, if_pos rfl]; omega
      · rw [if_neg c, if_neg (by omega)]; omega
    have u : ∀ e, 2 * R.task.M1 + 2 ≤ e → e < 2 * R.task.M1 + 4 → eltAt XP (fW R c0 a b a0 b0) (oE R.task + 12 * e)
        = eltAt XP (withEl R b b0 (pairW R c0 a b b0)) (oE R.task + 12 * e) := fun e h1 h2 =>
      (eW e (by omega) (by omega)).trans ((pw e h1 h2).trans (eP e (by omega) (by omega)).symm)
    have v : hv2 R c0 (fS R c0 a b a0) (fW R c0 a b a0 b0) j = hv2 R c0 (fS R c0 a b a0) (withEl R b b0 (pairW R c0 a b b0)) j :=
      hv2_ag h k c0 (fun _ _ _ _ => rfl) (fun n hn => (lW n hn).trans (lE _ n hn).symm) (fun _ _ => ⟨rfl, rfl⟩)
        ⟨u _ (by omega) (by omega), u _ (by omega) (by omega)⟩ j
    rw [sum2_eq h k c0 (fS R c0 a b a0) _ h1 h2, eW (e2 R.task j) (by omega) e.2.1, v]
    unfold elW; rw [if_neg (by omega), if_neg (by omega)]; simp only [e.2.2]
    exact solve3 _ _
  · have e1 : eltAt XQ (fQ R c0 c c1) (2816 * R.task.Kc)
        = cmbQ R c0 c - tailE XQ (R.pCoinQ c0) (2816 * R.task.Kc) c1 := eltAt_coord XQ fun x hx => by
      rw [dimQ] at hx
      unfold fQ; rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
    have e2 : tailE XQ (R.pCoinQ c0) (2816 * R.task.Kc) (fQ R c0 c c1) = tailE XQ (R.pCoinQ c0) (2816 * R.task.Kc) c1 :=
      tailE_congr XQ _ fun n hn => if_pos hn
    rw [cmbQ_eq R c0 (fQ R c0 c c1), e1, e2]
    exact solve2 _ _
  · unfold fQ; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem tg_unique {a₁ b₁ c₁ a₂ b₂ c₂ a' b' c'} (t₁ : Tg R c0 a₁ b₁ c₁ a' b' c') (t₂ : Tg R c0 a₂ b₂ c₂ a' b' c')
    (ha : ∀ n, LowS R n → a₁ n = a₂ n) (hb : ∀ n, LowW R n → b₁ n = b₂ n) (hq : ∀ n, LowQ R n → c₁ n = c₂ n) :
    (∀ n g, n < nS R.task + 12 → g < R.kap → a₁ n g = a₂ n g) ∧ (∀ n, n < nW R.task + 12 → b₁ n = b₂ n) ∧
      ∀ n, n < R.task.n2 → c₁ n = c₂ n := by
  have iS := idxS R.task
  have iW := idxW h k
  have w := wt0_ne h k c0 hc
  have lS : AS R a₁ a₂ := fun n g hn _ => congrFun (ha n hn) g
  have lW : AgW R.task b₁ b₂ := hb
  have e1 : ∀ g, g < R.kap → eltAt XP (a₁ · g) (R.task.n0 - 36) = eltAt XP (a₂ · g) (R.task.n0 - 36) ∧
      eltAt XP (a₁ · g) (R.task.n0 - 24) = eltAt XP (a₂ · g) (R.task.n0 - 24) := fun g hg => by
    have := (t₁.xy g hg).symm.trans (t₂.xy g hg)
    rw [xyS_eq h k c0 _ _ hg, xyS_eq h k c0 _ _ hg, rS_ag h k c0 lS hg] at this
    obtain ⟨p1, p2⟩ := Prod.mk.inj this
    exact ⟨canc1 w p1, canc1 w p2⟩
  have e2' : eltAt XP b₁ (oE R.task + 12 * (2 * R.task.M1 + 2)) = eltAt XP b₂ (oE R.task + 12 * (2 * R.task.M1 + 2)) ∧
      eltAt XP b₁ (oE R.task + 12 * (2 * R.task.M1 + 3)) = eltAt XP b₂ (oE R.task + 12 * (2 * R.task.M1 + 3)) := by
    have := t₁.xy'.symm.trans t₂.xy'
    rw [xyW_eq h k c0, xyW_eq h k c0, rW_ag h k c0 lW] at this
    obtain ⟨p1, p2⟩ := Prod.mk.inj this
    exact ⟨canc1 w p1, canc1 w p2⟩
  have mS : ∀ g, g < R.kap → ∀ n, n < nS R.task → a₁ n g = a₂ n g := fun g hg n hn => by
    by_cases c : LowS R n
    · exact lS n g c hg
    · unfold LowS RetS at c
      by_cases d : n < R.task.n0 - 24
      · exact eltAt_inj XP (e1 g hg).1 (by omega) (by rw [dimP]; omega)
      · exact eltAt_inj XP (e1 g hg).2 (by omega) (by rw [dimP]; omega)
  have el : ∀ e, 4 ≤ e → e < 2 * R.task.M1 + 4 + 2 * R.task.M2 →
      eltAt XP b₁ (oE R.task + 12 * e) = eltAt XP b₂ (oE R.task + 12 * e) := fun e h1 h2 => by
    by_cases c : e < 2 * R.task.M1 + 2
    · have := (t₁.f1 (e - 3) (by omega) (by omega)).symm.trans (t₂.f1 (e - 3) (by omega) (by omega))
      rw [sum1_eq h k c0 _ _ (by omega) (by omega), sum1_eq h k c0 _ _ (by omega) (by omega), hv1_ag h k c0 lS lW,
        show 3 + (e - 3) = e by omega] at this
      exact canc2 this
    · by_cases c1 : e = 2 * R.task.M1 + 2
      · rw [c1]; exact e2'.1
      · by_cases c2 : e = 2 * R.task.M1 + 3
        · rw [c2]; exact e2'.2
        · obtain ⟨j, j1, j2, j3⟩ : ∃ j, j ≠ 1 ∧ j < 2 * R.task.M2 + 1 ∧ e2 R.task j = e := by
            by_cases c3 : e = 2 * R.task.M1 + 4
            · exact ⟨0, by omega, by omega, c3.symm⟩
            · exact ⟨e - (2 * R.task.M1 + 3), by omega, by omega, by unfold e2; rw [if_neg (by omega)]; omega⟩
          have := (t₁.f2 j j1 j2).symm.trans (t₂.f2 j j1 j2)
          rw [sum2_eq h k c0 _ _ j1 j2, sum2_eq h k c0 _ _ j1 j2, hv2_ag h k c0 lS lW e1 e2', j3] at this
          exact canc2 this
  have mW : ∀ n, n < nW R.task → b₁ n = b₂ n := fun n hn => by
    by_cases c : LowW R n
    · exact hb n c
    · unfold LowW RetW at c
      by_cases d : n < oE R.task + 48
      · exact (t₁.coin n (by omega) d).symm.trans (t₂.coin n (by omega) d)
      · exact eltAt_inj XP (el ((n - oE R.task) / 12) (by omega) (by omega)) (by omega) (by rw [dimP]; omega)
  refine ⟨fun n g hn hg => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · by_cases c : n < nS R.task
    · exact mS g hg n c
    · have := (t₁.cS g hg).symm.trans (t₂.cS g hg)
      rw [cmbS_eq, cmbS_eq, tailE_congr XP _ (mS g hg)] at this
      exact eltAt_inj XP (v := (a₁ · g)) (w := (a₂ · g)) (o := nS R.task) (canc3 this) (by omega) (by rw [dimP]; omega)
  · by_cases c : n < nW R.task
    · exact mW n c
    · have := t₁.cW.symm.trans t₂.cW
      rw [cmbW_eq, cmbW_eq, tailE_congr XP _ mW] at this
      exact eltAt_inj XP (o := nW R.task) (canc3 this) (by omega) (by rw [dimP]; omega)
  · by_cases c : n < 2816 * R.task.Kc
    · exact hq n c
    · by_cases d : n < 2816 * R.task.Kc + 32
      · have := t₁.cq.symm.trans t₂.cq
        rw [cmbQ_eq, cmbQ_eq, tailE_congr XQ _ hq] at this
        exact eltAt_inj XQ (o := 2816 * R.task.Kc) (canc3 this) (by omega) (by rw [dimQ]; omega)
      · have := (t₁.coinq (n - (2816 * R.task.Kc + 32)) (by omega)).symm.trans (t₂.coinq _ (by omega))
        rwa [show 2816 * R.task.Kc + 32 + (n - (2816 * R.task.Kc + 32)) = n by omega] at this

theorem _root_.E2E.PP.fillSpec : Nonempty (FillSpec R c0) := ⟨{
  fillS := fun a b a0 _ => fS R c0 a b a0
  fillW := fW R c0
  fillQ := fQ R c0
  fillS_low := fun a b a0 _ n g hn hg => fS_low h k c0 a b a0 n g hn hg
  fillW_low := fun a b a0 b0 n hn => fW_low h k c0 a b a0 b0 n hn
  fillQ_low := fun _ _ _ hn => if_pos hn
  fill_target := fun a b c a0 b0 c1 _ t0 r => fill_tg h k c0 hc a b c a0 b0 c1 t0 r
  unique := fun _ _ _ _ _ _ _ _ _ t₁ t₂ => tg_unique h k c0 hc t₁ t₂ }⟩
end

end E2E.PP.Fill
