import Model.AM.PDefs
import Model.AM.View
set_option linter.unusedSectionVars false
namespace E2E.AD.MP
open Lean.Grind MM Fields Classical
open MM.Packed MM.Packed.Lay MM.Index
open Par (upE)
open E2E.PE (Amt Quiet IsDeal tr trF mem_hon)
open E2E.PP
attribute [local irreducible] Par.task Par.lay Task.M1 Task.M2 Task.M Par.opening

variable {R : Par} {i : Id} (x : Ctx R i)
include x
section Mu
variable {p : Nat} [FermatPrime p] (σ : Bool)
theorem mu_poly : IsPoly (R.f + 1) (mu (p := p) R i σ) :=
  ((((ell_isPoly _ _).mono (by have := x.h.S_cor; omega)).sub
    ((ell_isPoly _ _).mono (show (R.addC i).cOld.length + 1 ≤ R.f + 1 from Nat.succ_le_succ x.h'.S_cor))).smul _)
omit x in
theorem mu_cor {j : Id} (hj : j ∈ R.cOld) : mu (p := p) R i σ (placePt j) = 0 := by
  unfold mu; rw [ell_pt _ hj, ell_addC_cor _ hj]; grind
omit x in
theorem mu_zero (hp : 256 < p) : mu (p := p) R i σ 0 = 0 := by
  unfold mu; rw [ell_zero fun c _ => placePt_ne hp c, ell_zero fun c _ => placePt_ne hp c]; grind
omit x in
theorem mu_neg (y : Zp p) : mu R i true y + mu R i false y = 0 := by
  unfold mu; simp only [if_true, Bool.false_eq_true, if_false]; grind
theorem mu_sum (hp : 256 < p) : lsum (R.hon R.D) (fun j => R.wt (placePt : Id → Zp p) j * mu R i σ (placePt j)) = 0 := by
  have e := interp_poly (PE.distinct_sub x.h hp (PE.D_nodup x.h) (PE.D_sub x.h)) (mu_poly (p := p) x σ)
    (by have := PE.D_len x.h; omega) 0
  rw [mu_zero σ hp] at e
  rw [← e]; unfold interp
  rw [lsum_subset (m := R.hon R.D) (PE.D_nodup x.h) ((PE.D_nodup x.h).filter fun i => !R.C i) (fun i hi => (mem_hon.1 hi).1)
    fun j hj hn => by
      have hc : R.C j = true := by
        cases c : R.C j
        · exact absurd (mem_hon.2 ⟨hj, c⟩) hn
        · rfl
      simp only [mu_cor σ (PE.mem_cOld x.h (PE.D_sub x.h hj) hc)]; grind]
  exact lsum_congr fun j hj => by unfold Par.wt; rw [if_pos (mem_hon.1 hj).1]
end Mu

variable {t : RunSt} {c0 : List Common} (b : Nat → FP) (c : Nat → Fq) (σ : Bool) (ω : Om)
theorem adm : AdmP R (fun _ _ => 0) (fun m y => b (ixW R m) * mu R i σ y) fun _ _ => 0 := by
  refine ⟨fun _ => IsPoly.zero _, fun _ => (mu_poly x σ).smul _, fun _ _ _ _ => rfl,
    fun n j hj hc => by rw [mu_cor σ (mem_cOld' x.h x.k (S_sub hj) hc)]; grind, fun d y _ g _ => ?_⟩
  rw [slotSum_eq, lsum_eq_zero fun _ _ => by grind, Op.T_eq]
  split
  · have e := mix_smul 8 ((2 : FP) ^ 8)⁻¹ 0 (fun _ => 0) (R.task.c * g + d.1 % R.task.c)
    have z : (fun _ : Nat => (0 : FP) * 0) = fun _ => 0 := funext fun _ => by grind
    rw [z] at e
    exact (show (0 : FP) = 0 * _ by grind).trans e.symm
  · split
    · show 0 = b _ * mu R i σ (slP 0)
      rw [slP_zero, mu_zero σ (lt_P_q (Nat.le_refl 256)).1]; grind
    · rfl
theorem L_le : 3840 * R.task.Kc ≤ 3840 * 64 := by have := (bounds x.h x.k).2.2.2.2.1; omega
theorem amt_quiet : Quiet R.C (amt R t c0 b c i σ ω).p ∧ Quiet R.C (amt R t c0 b c i σ ω).q := by
  refine ⟨amtP_quiet x.h x.k (adm x b σ) fun y u v n z => ?_, ?_⟩
  · unfold pads; split
    · exact star_hon R _ _ z
    · exact MK.rndP_quiet (L_le x) ω _ u v n (z.elim .inl fun w => .inr (.inl w))
  · exact (amtQ_quiet x.h x.k fun n j hj hc => by rw [mu_cor σ (mem_cOld' x.h x.k (S_sub hj) hc)]; grind).add
      (MK.rndQ_quiet (L_le x) ω)
theorem view_mv (j : Id) :
    PE.Sh (fun _ => True) j (amt R t c0 b c i σ ω).p (R.viewAt ω t j).s.p (R.viewAt (mv R t c0 b c i σ ω) t j).s.p ∧
    PE.Sh (fun _ => True) j (amt R t c0 b c i σ ω).q (R.viewAt ω t j).s.q (R.viewAt (mv R t c0 b c i σ ω) t j).s.q :=
  have v := PE.view_tr (amt_quiet x (t := t) (c0 := c0) b c σ ω).1 (amt_quiet x b c σ ω).2
    (ω.1, ω.2.1, MK.swB (un R c0) i (MK.partner R i) ω.2.2) j
    ((t.join j).getD ⟨fun _ => false, ⟨fun _ _ _ _ => 0, fun _ _ _ _ => 0⟩, .nil⟩)
  ⟨v.1, v.2.1⟩
theorem dealP (j : Id) : PE.Sh IsDeal j (amtP R (fun _ _ => 0) (fun m y => b (ixW R m) * mu R i σ y) (fun _ _ => 0) (pads R t c0 b i σ ω))
    (R.viewAt ω t j).s.p (R.viewAt (mv R t c0 b c i σ ω) t j).s.p := fun l _ => (view_mv x b c σ ω j).1 l trivial
theorem dealQ (j : Id) : PE.Sh IsDeal j (amtQ R fun m y => c m * mu R i σ y)
    (R.viewAt ω t j).s.q (R.viewAt (mv R t c0 b c i σ ω) t j).s.q := fun l hl u v n => by
  obtain ⟨y, rfl⟩ := hl
  rw [(view_mv x b c σ ω j).2 _ trivial]
  simp only [amt, MK.rndQ_off (l := .inl y) ω nofun]
  split <;> grind
theorem onS_mv {j : Id} (hj : j ∈ R.places) (tr : List Reply) {n : Nat} (hn : n < nS R.task + 12) :
    R.onS (R.viewAt (mv R t c0 b c i σ ω) t j) j tr n = R.onS (R.viewAt ω t j) j tr n := by
  rw [onS_sh x.h x.k (adm x b σ) (dealP x b c σ ω j) hj tr hn]
  split <;> grind
theorem onW_mv (hb : ∀ n, RetW R n → b n = 0) {j : Id} (hj : j ∈ R.S) (tr : List Reply) {n : Nat} (hn : n < nW R.task + 12) :
    R.onW (R.viewAt (mv R t c0 b c i σ ω) t j) j tr n = R.onW (R.viewAt ω t j) j tr n + b n * mu R i σ (ptP j) := by
  refine (onW_sh x.h x.k (adm x b σ) (dealP x b c σ ω j) hj tr hn).trans (congrArg (R.onW (R.viewAt ω t j) j tr n + ·) ?_)
  unfold Layout.srcWN
  by_cases c1 : n < baseW R.task
  · simp only [if_pos c1, ixW]
  · by_cases c2 : n < nW R.task
    · simp only [if_neg c1, if_pos c2, hb n ⟨Nat.not_lt.1 c1, c2⟩]; grind
    · simp only [if_neg c1, if_neg c2, ixW, if_neg (Nat.not_lt.2 (Nat.le_add_right _ _)), Nat.add_sub_cancel_left,
        show nW R.task + (n - nW R.task) = n by omega]
theorem onQ_mv {j : Id} (hj : j ∈ R.S) (tr : List Reply) {n : Nat} (hn : n < R.task.n2) :
    R.onQ (R.viewAt (mv R t c0 b c i σ ω) t j) j tr n = R.onQ (R.viewAt ω t j) j tr n + c n * mu R i σ (ptQ j) :=
  onQ_sh x.h x.k (fun _ => (mu_poly x σ).smul _) (dealQ x b c σ ω j) hj tr hn
theorem zAt_mv {j : Id} (hj : j ∈ R.hon R.places) {n : Nat} (hn : n < R.task.wd * nD R.task) :
    R.zAt (R.viewAt (mv R t c0 b c i σ ω) t j) j n = R.zAt (R.viewAt ω t j) j n := by
  rw [zAt_sh x.h x.k (adm x b σ) (dealP x b c σ ω j) hj hn]; grind
theorem pDeal_mv {j : Id} (hj : j ∈ R.places) : R.pDeal (R.viewAt (mv R t c0 b c i σ ω) t j) j = R.pDeal (R.viewAt ω t j) j := by
  have p := pDeal_p x.h x.k (adm x b σ) (dealP x (t := t) (c0 := c0) b c σ ω j) hj
  have q := pDeal_q x.h x.k (fun _ => (mu_poly x σ).smul _) (dealQ x (t := t) (c0 := c0) b c σ ω j)
  generalize R.pDeal (R.viewAt (mv R t c0 b c i σ ω) t j) j = u at p q
  generalize R.pDeal (R.viewAt ω t j) j = v at p q
  cases u; cases v; cases p; cases q; rfl
theorem peek_mv {j : Id} (hj : j ∈ R.places) (J : Join) :
    R.sendP (view R.C (mv R t c0 b c i σ ω) j J) j [] = R.sendP (view R.C ω j J) j [] := by
  have v := PE.view_tr (amt_quiet x (t := t) (c0 := c0) b c σ ω).1 (amt_quiet x b c σ ω).2
    (ω.1, ω.2.1, MK.swB (un R c0) i (MK.partner R i) ω.2.2) j J
  have p := pDeal_p x.h x.k (v := view R.C ω j J) (v' := view R.C (mv R t c0 b c i σ ω) j J) (adm x b σ) (fun l _ => v.1 l trivial) hj
  have q := pDeal_q x.h x.k (i := j) (v := view R.C ω j J) (v' := view R.C (mv R t c0 b c i σ ω) j J)
    (δQ := fun m y => c m * mu R i σ y) (fun _ => (mu_poly x σ).smul _) fun l hl u w n => by
      obtain ⟨y, rfl⟩ := hl
      refine (v.2.1 _ trivial u w n).trans ?_
      simp only [amt, MK.rndQ_off (l := .inl y) ω nofun]
      show (view R.C ω j J).s.q _ u w n + _ = _
      split <;> grind
  simp only [Par.sendP, List.length_nil, if_true]
  generalize R.pDeal (view R.C (mv R t c0 b c i σ ω) j J) j = u at p q
  generalize R.pDeal (view R.C ω j J) j = v at p q
  cases u; cases v; cases p; cases q; rfl
omit x in
theorem late_mv (y : Ix) (hy : y.2.1 = .late) : (mv R t c0 b c i σ ω).1 y = ω.1 y := by
  have e : ¬ ((33 : Fin 34) : Nat) < 32 := by decide
  have z := MK.rndP_off (R := R) (t := t) (L := 3840 * R.task.Kc) (un := un R c0) (i := i) (dP := dX R b i σ) ω
    (l := .inr 33) (by decide) y.2.2.1 y.2.2.2.1 y.2.2.2.2.val
  simp only [mv, tr, trF, amt, amtP, hy, Lab.late, pads, y.2.2.2.2.isLt, if_true, if_neg e, z]; grind
omit x in
theorem amt_show {r n : Nat} (hr : r + 2 < 32) (hn : n < 2 ^ 22) : (fun u v => (amt R t c0 b c i σ ω).p (.show (r + 2)) u v n)
    = star (R.hon (grp R r)) (showU R t c0 b i σ ω r n) := by
  funext u v
  simp only [amt, amtP, Lab.show, pads, hn, Nat.mod_lt _ (show 0 < 32 by omega), if_true, show (r + 2) % 32 - 2 = r by omega]
theorem rnd (hb : ∀ n, RetW R n → b n = 0) :
    MK.Rnd R t (3840 * R.task.Kc) (un R c0) i (dX R b i σ) (dY R c i σ) ω (mv R t c0 b c i σ ω) := by
  refine ⟨fun y hy => ?_, fun y hy => ?_, rfl, fun j hj n hn => ?_, fun n _ => ?_, fun n _ => ?_⟩
  · have e : ¬ ((32 : Fin 34) : Nat) < 32 := by decide
    simp only [mv, tr, trF, amt, amtP, hy, Lab.round, pads, y.2.2.2.2.isLt, if_true, if_neg e]
  · have : ¬ (y.2.2.2.2.val < 2 ^ 22 ∧ Lab.round = Lab.point true) := fun z => nomatch z.2
    simp only [mv, tr, trF, amt, amtQ, hy, if_neg this]; grind
  · simp only [Par.xsh, x.k, if_true, Par.xsP, dX]
    exact onW_mv x b c σ ω hb (D_subS x.k (mem_hon.1 hj).1) _ (B.in_out hn).2.1
  · rw [lsum_congr (g := fun j => b (R.xAt n) * (R.wt ptP j * mu R i σ (ptP j))) fun _ _ => by unfold dX; grind, lsum_mul_left,
      mu_sum x σ (lt_P_q (Nat.le_refl 256)).1]; grind
  · rw [lsum_congr (g := fun j => c n * (R.wt ptQ j * mu R i σ (ptQ j))) fun _ _ => by unfold dY; grind, lsum_mul_left,
      mu_sum x σ (lt_P_q (Nat.le_refl 256)).2]; grind

end E2E.AD.MP
