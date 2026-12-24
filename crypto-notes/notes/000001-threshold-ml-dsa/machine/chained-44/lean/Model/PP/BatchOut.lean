import Model.PP.BatchFree
set_option linter.unusedSectionVars false
namespace E2E.PP.B
open Lean.Grind MM Fields Classical E2E.PE
open MM.Packed.Lay (nS nW baseW isrc iρb oS oU oX oE)
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] Par.task Par.lay

variable {R : Par} (h : R.Ok) (hk : R.pk) {t : RunSt} {c0 : List Common} (G : CoreSpec R t c0) (W : ValSpec R c0)
  {ω : Om} {φ : ΦB R.K R.f}

theorem free_sg {y : Bool × Nat × Nat} (hy : Vs y) : fSg (free R t c0 ω φ) y.1 y.2.1 y.2.2 = sigW R t ω (npl R y).1 (npl R y).2 := by
  obtain ⟨b, j, e⟩ := y
  cases b <;> simp only [Vs, Bool.false_eq_true, if_false, if_true] at hy
  · show tab2 _ j e = _; rw [tab2_lt _ hy.1 hy.2]; rfl
  · show tab2 _ j e = _; rw [tab2_lt _ hy.1 hy.2]; rfl
theorem free_nz (a : Fin 80) (u : Fin 356) : (free R t c0 ω φ).2.1 a u =
    if isM u then φ.2.1 a u else coinOf R (sigW R t ω) (a.val / R.kap) (a.val % R.kap) u.val := by simp only [free]
theorem free_r (a : Fin 80) (s : Fin 2) : (free R t c0 ω φ).2.2.1 a s = if (R.candP c0 a).isSome then
    Fin.ofNat _ (candR R (sigW R t ω) (2 * (a / R.kap) + s) (a % R.kap)) else φ.2.2.1 a s := by simp only [free]
theorem free_ex (n : Fin 262144) : (free R t c0 ω φ).2.2.2.1.2 n =
    if R.inX (xb + n) then Fin.ofNat _ (secW R ω t (oX R.task + R.xNo (xb + n))).val else φ.2.2.2.1.2 n := by simp only [free]
theorem xsh_eq (hk : R.pk) (ω : Om) (j : Id) : R.xsh ω t j = R.xsP (R.viewAt ω t j) j (t.tr j) := if_pos hk
theorem prs_eq (hk : R.pk) (a : Nat) : R.prs c0 a = R.live c0 a := if_pos hk
theorem cand_eq (a : Nat) : R.cand c0 a = R.candP c0 a := rfl

variable (g : Good R ω t c0)
include h hk W g
theorem cand_lt {x s : Nat} (c : (R.candP c0 x).isSome) (hs : s < 2) : candR R (sigW R t ω) (2 * (x / R.kap) + s) (x % R.kap) < 16291530649 := by
  obtain ⟨c1, c3⟩ := cand_spec c
  obtain ⟨_, p2, p3⟩ := att_place h hk c1
  have := W.bits _ _ g.rel (2 * (x / R.kap) + s) (by omega) _ p2
  rw [c3 s hs] at this
  refine Classical.byContradiction fun y => ?_
  unfold sigW at y
  rw [Sig.iv_false y] at this; exact absurd this (by decide +kernel)
theorem free_p (xk : Nat → FP) (yk : Nat → Fq) :
    (newB R.f R.K (fun x => (R.candP c0 x).isSome) R.inX xk yk (drawB R.K R.f (free R t c0 ω φ))).p = (R.outP c0 (secW R ω t) (secQ R ω t)).p := by
  obtain ⟨z1, z2, z3, z4⟩ := part_sizes
  refine funext fun n => (W.outs _ _ _ xk yk _ g.rel (fun n hn => ?_) ?_ (fun x c => ?_) (fun n hn => ?_) n).symm
  · simp only [drawB, ofFin_ltB _ _ hn, free]; exact fp_val _
  · exact Prod.ext (partOf_congr _ fun j e hj he => free_sg (y := (false, j, e)) (show j < 32768 ∧ e < 12 by omega))
      (partOf_congr _ fun j e hj he => free_sg (y := (true, j, e)) (show j < 32768 ∧ e < 14 by omega))
  · have hx := (cand_spec c).1
    simp only [drawB, hx, dif_pos]
    refine kitOf_congr (fun u hu hm => ?_) fun s hs => ?_
    · rw [tab2_lt _ hx hu, free_nz, if_neg hm]; rfl
    · rw [ofFin_ltB _ _ hs, free_r, if_pos c, Fin.val_ofNat]
      exact Nat.mod_eq_of_lt (cand_lt h hk W g c hs)
  · obtain ⟨a, b⟩ := inX_lt hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le a
    rw [Nat.add_sub_cancel_left] at b ⊢
    have e : (drawB R.K R.f (free R t c0 ω φ)).ex m = ((free R t c0 ω φ).2.2.2.1.2 ⟨m, b⟩).val := congrArg Fin.val (ofFin_ltB _ _ b)
    rw [e, free_ex, if_pos hn]; exact fp_val _

theorem free_new : secB R (mvB ω φ G W) t c0 (R.outP c0 (tW ω φ G W) (tQ ω φ G W)) (free R t c0 ω φ)
    = R.outP c0 (secW R ω t) (secQ R ω t) := by
  have Kc := (task_eq h hk).2.2.2
  have ep := free_p h hk W g (φ := φ) (R.xkn (mvB ω φ G W) t c0 (R.outP c0 (tW ω φ G W) (tQ ω φ G W)))
    (R.ykn (mvB ω φ G W) t c0 (R.outP c0 (tW ω φ G W) (tQ ω φ G W)))
  have eta : ∀ a b : Sec, a.p = b.p → a.q = b.q → a = b := fun ⟨_, _⟩ ⟨_, _⟩ x y => by cases x; cases y; rfl
  simp only [secB, cand_eq]
  refine eta _ _ ep (funext fun n => ?_)
  simp only [newB, outP_q]
  split
  · rename_i ha
    have K32 : R.K ≤ 32 := Nat.le_of_eq (K_facts h hk)
    have hp := live_lt h hk W ha
    have hm : n % 2048 < 2048 := Nat.mod_lt _ (by omega)
    generalize hA : n / 2048 = a at *
    generalize hM : n % 2048 = m at *
    have hn : 2048 * R.live c0 a + m < 2048 * R.task.Kc := by omega
    have hH := fun j (hj : j ∈ R.H0) => mvB_X h hk G W g (φ := φ) ((H0_facts h).2.2 hj) hn
    have eX : (((drawB R.K R.f (free R t c0 ω φ)).nonce a m : Int) : FP) -
        R.xkn (mvB ω φ G W) t c0 (R.outP c0 (tW ω φ G W) (tQ ω φ G W)) (2048 * a + m) =
        lsum R.H0 fun j => aX R t ω j (2048 * R.live c0 a + m) := by
      have e1 := congrFun ep (base a + m)
      rw [outP_x _ _ ha K32 hm] at e1
      simp only [newB, base, show (2048 + 2942 * a + m - 2048) / 2942 = a by omega, show (2048 + 2942 * a + m - 2048) % 2942 = m by omega,
        show ¬ 2048 + 2942 * a + m < 2048 by omega, show ¬ xb ≤ 2048 + 2942 * a + m by unfold xb; omega, show m < 2696 by omega, ha, hm, if_true, if_false, not_true_eq_false] at e1
      have e2 := (tX_sum h hk G W g (φ := φ) hn).1
      rw [lsum_sub] at e2
      unfold Par.xkn
      simp only [show (2048 * a + m) / 2048 = a by omega, show (2048 * a + m) % 2048 = m by omega, xsh_eq hk, prs_eq hk]
      have e3 : lsum R.H0 (fun j => R.addShare (R.viewAt (mvB ω φ G W) t j) j (R.xsP (R.viewAt (mvB ω φ G W) t j) j (t.tr j))
          (2048 * R.live c0 a + m)) = _ := lsum_congr fun j hj => (hH j hj).1
      rw [outP_x _ _ ha K32 hm, e1, e3, tW_ret h hk G W g (retAt_ret h hk ha hm)]
      grind
    rw [carry_sum R.f (fun i => aX R t ω (hI R i) (2048 * R.live c0 a + m)) (fun i => aE R t ω (hI R i) (2048 * R.live c0 a + m))]
    · unfold Par.ykn
      simp only [outP_q, hA, hM, ha, if_true, xsh_eq hk, prs_eq hk]
      have e3 : lsum R.H0 (fun j => R.rounded (R.viewAt (mvB ω φ G W) t j) j (R.xsP (R.viewAt (mvB ω φ G W) t j) j (t.tr j))
          (2048 * R.live c0 a + m)) = _ := lsum_congr fun j hj => (hH j hj).2
      rw [e3, tQ_eq h hk G W g hn, lsum_sub, lsum_H0 h fun j => aR R t ω j _]
      simp only [aR_eq, roundQ, show (2048 * R.live c0 a + m) % 2048 = m by omega]
      grind
    · rw [Ring.intCast_sub, cast_val, eX, lsum_H0 h]
    · intro i hi
      simp only [drawB, ha, hm, hi, and_self, dif_pos, free]
      rw [aE_eq, ditherB_eq _ _ (by omega) ⟨m, hm⟩]
    · intro i hi
      simp only [drawB, ha, hm, hi, and_self, dif_pos, free, Fin.val_ofNat]
      exact Nat.mod_eq_of_lt (Zp.val_lt _)
  · rfl

theorem sigW_mvB {n s : Nat} (hn : n < R.task.R) (hs : s < R.kap) : sigW R t (mvB ω φ G W) n s = newSg R t c0 ω φ n s := by
  rw [← (sol_spec h hk W g (φ := φ)).2.2.1 n s hn hs]
  have a : LowS R (isrc R.task n) := .inl (by unfold isrc Index.Task.n0; omega)
  have b : LowS R (iρb R.task n) := .inr ⟨by unfold iρb; omega, by unfold iρb nS; omega⟩
  unfold sigW signOf
  rw [(mvB_good h hk G W g).2.1, tS, G.fillS_low _ _ _ _ _ _ a hs, G.fillS_low _ _ _ _ _ _ b hs]

theorem free_mvB : free R t c0 (mvB ω φ G W) (free R t c0 ω φ) = φ := by
  have Kc := (task_eq h hk).2.2.2
  have co : ∀ a u, a < 80 → u < 356 → coinOf R (sigW R t (mvB ω φ G W)) (a / R.kap) (a % R.kap) u =
      coinOf R (newSg R t c0 ω φ) (a / R.kap) (a % R.kap) u := fun a u ha hu =>
    sigW_mvB h hk G W g (coin_lt (att_place h hk ha).2.2 hu) (att_place h hk ha).2.1
  have cf : ∀ a, a < R.K → (cF (R.live c0 a)).val = R.live c0 a := fun a ha =>
    Nat.mod_eq_of_lt (by have := live_lt h hk W ha; omega)
  have sg : ∀ y, Vs y → fSg (free R t c0 (mvB ω φ G W) (free R t c0 ω φ)) y.1 y.2.1 y.2.2 = fSg φ y.1 y.2.1 y.2.2 := fun y hy => by
    obtain ⟨l1, l2⟩ := npl_lt h hk hy
    rw [free_sg hy, sigW_mvB h hk G W g (by unfold Index.Task.R; omega) l2, newSg_npl hy]
  refine Prod.ext (Prod.ext (funext fun j => funext fun e => ?_) (funext fun j => funext fun e => ?_))
    (Prod.ext (funext fun a => funext fun u => ?_) (Prod.ext (funext fun a => funext fun s => ?_)
    (Prod.ext (Prod.ext (funext fun n => ?_) (funext fun n => ?_)) (Prod.ext (funext fun a => funext fun i => funext fun m => ?_)
      (funext fun a => funext fun i => funext fun m => funext fun k => ?_)))))
  · exact (tab2_lt _ j.isLt e.isLt).symm.trans ((sg (false, j, e) ⟨j.isLt, e.isLt⟩).trans (tab2_lt _ j.isLt e.isLt))
  · exact (tab2_lt _ j.isLt e.isLt).symm.trans ((sg (true, j, e) ⟨j.isLt, e.isLt⟩).trans (tab2_lt _ j.isLt e.isLt))
  · rw [free_nz, free_nz]
    split
    · rfl
    · rename_i c
      rw [co a u a.isLt u.isLt, coin_newSg h hk _ _ u.isLt, newCoin, (att_place h hk a.isLt).1, if_pos ⟨a.isLt, c⟩, tab2_lt _ a.isLt u.isLt]
  · rw [free_r, free_r]
    split
    · rename_i c
      have hs := s.isLt
      have d1 : (2 * (a.val / R.kap) + s.val) / 2 = a.val / R.kap := by omega
      have d2 : (2 * (a.val / R.kap) + s.val) % 2 = s.val := by omega
      have : candR R (sigW R t (mvB ω φ G W)) (2 * (a / R.kap) + s) (a % R.kap) = candR R (newSg R t c0 ω φ) (2 * (a / R.kap) + s) (a % R.kap) := by
        unfold candR; rw [d1, d2]
        exact Sig.Circ.numN_congr fun j hj => co a _ a.isLt (mask_at hs hj).1
      rw [this, candR_newSg h hk, d1, d2, (att_place h hk a.isLt).1, if_pos c, fR, dif_pos a.isLt, ofFin_ltB _ _ hs]
      exact Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))
    · rfl
  · have hn := n.isLt
    have e : secW R (mvB ω φ G W) t (oS R.task + n) = (fSh φ n : FP) := by
      have := oS_le R.task
      rw [(mvB_good h hk G W g).2.2.1, tW, G.fillW_low _ _ _ _ _ (.inl (by omega)), (sol_spec h hk W g).2.2.2.1 n hn]
    simp only [free, e, fSh, ofFin_ltB _ _ hn]
    refine Fin.ext ?_
    rw [Fin.val_ofNat, show ∀ k : Nat, Zp.val (k : FP) = k % 16291530649 from fun k => Sig.ZP.val_natCast k, Nat.mod_mod,
      Nat.mod_eq_of_lt (Fin.isLt _)]
  · simp only [free]
    split
    · rename_i c
      rw [(mvB_good h hk G W g).2.2.1, tW_ex h hk G W g c, show xb + n.val - xb = n.val by omega, fEx, ofFin_ltB _ _ n.isLt]
      refine Fin.ext ?_
      rw [Fin.val_ofNat, show ∀ k : Nat, Zp.val (k : FP) = k % 16291530649 from fun k => Sig.ZP.val_natCast k, Nat.mod_mod,
        Nat.mod_eq_of_lt (Fin.isLt _)]
    · rfl
  · have hm := m.isLt; have hi := i.isLt
    have ha := a.isLt
    have hp := live_lt h hk W ha
    obtain ⟨i1, i2, i3⟩ := hI_facts h (show i.val < R.f + 1 by omega)
    have e1 : (2048 * R.live c0 a + m.val) / 2048 = R.live c0 a := by omega
    have e2 : (2048 * R.live c0 a + m.val) % 2048 = m.val := by omega
    simp only [free]
    rw [(mvB_X h hk G W g ((H0_facts h).2.2 i1) (by omega)).1]
    simp only [tX, tF, e1, e2, aOf_pair h hk W ha, ha, i3 hi, i2, if_true]
    rw [fUs, dif_pos ⟨ha, hi⟩, ofFin_ltB _ _ hm]
    refine Fin.ext ?_
    rw [Fin.val_ofNat, show ∀ k : Nat, Zp.val (k : FP) = k % 16291530649 from fun k => Sig.ZP.val_natCast k, Nat.mod_mod,
      Nat.mod_eq_of_lt (Fin.isLt _)]
  · obtain ⟨i1, i2, _⟩ := hI_facts h i.isLt
    have ha := a.isLt
    simp only [free]
    show newBk R c0 ω φ _ = _
    simp only [newBk, cf a ha, aOf_pair h hk W ha, i1, ha, and_self, if_true, i2, fBk, i.isLt, dif_pos]

end E2E.PP.B
