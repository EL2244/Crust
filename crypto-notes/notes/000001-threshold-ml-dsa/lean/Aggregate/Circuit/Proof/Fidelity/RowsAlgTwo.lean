import Aggregate.Circuit.Proof.Fidelity.RowsAlg
open Aggregate.Iop.Inner

open Finset hiding val toList

namespace Aggregate.Iop.Fidelity.Rows

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Top Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner

variable {K R E : Type} [Field K] [Algebra (ZMod 2) K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  {X : Model K R} (φ : R →ₐ[K] E) {σ : ℕ → K} {M : Rm K} {kw0 kw1 : List (ℕ × ℕ)}

theorem alg_limbClaim (c : Cells R) (pb : List (Lc R)) :
    Spec X σ (limbClaim X.O (shapeOf M kw0 kw1) c pb) fun x => pb.length = 6 → ∀ P : ℕ → E,
      (∀ k < 6, vals φ σ pb k = P k) → let pt := drop 1 (pv φ σ c.lp)
      Shows φ σ M x (M.onC3 (fun x => eqv 3 pt x.2.1 * eqv (M.le - M.hc) (drop (3 + M.hc) pt) x.2.2 *
        eqv 2 (drop (3 + M.le) pt) x.1) (eqv 6 P) (pv φ σ c.lp (M.l3 + 1)) (drop 3 pt)
        (∑ l : Fin 64, eqv 6 P l * vec 64 (pv φ σ (ofList c.d)) l)) := by
  refine (bindM (V.eqWires φ pb) fun wbit => bindM (V.dot φ _ _) fun lv =>
    bindM (spec_scope (alg_atPoint φ _)) fun wcol => pureM _).mono ?_
  rintro _ - ⟨wbit, a1, lv, a2, wcol, a3, rfl⟩ h6 P hP pt
  rw [h6] at a1
  have hb : Lists φ σ wbit 64 (eqv 6 P) := ⟨a1.1, fun i hi => (a1.2 i hi).trans (V.eqv_congr hP i)⟩
  refine shows_onC3 φ a3 hb rfl (fun k _ => by simp [pt, drop, pv, frm, ← add_assoc]) ?_
  rw [a2.2, hb.1, sum_range]
  exact sum_congr rfl fun l _ => congrArg₂ _ (hb.2 l l.2) rfl

omit [Algebra (ZMod 2) K] in
theorem eq_bit (two : (2 : E) = 0) (b : Bool) (x : E) :
    1 + (if b then 1 else 0) + x = if b then x else 1 + x := by
  cases b
  · simp
  · simp only [if_true]; linear_combination two

theorem extend_eq (h1 : σ (stmt 0) = 1) (p px : Pt R) (first : ℕ) {l : ℕ} (hl : l ≤ M.lv1) :
    eqPt (extend X.O (shapeOf M kw0 kw1) p first l).length
      (vals φ σ (extend X.O (shapeOf M kw0 kw1) p first l)) (vals φ σ (toList (M.lv1 + 1) px)) =
    eqPt l (pv φ σ p) (pv φ σ px) * eqv (M.lv1 - l) (drop l (pv φ σ px)) (first >>> l) *
      Inner.eq1 (pv φ σ p l) (pv φ σ px M.lv1) := by
  have e : (shapeOf M kw0 kw1).lv1 = M.lv1 := rfl
  rw [extend, V.length_toList, e, V.eqPt_congr (fun k hk => V.vals_toList φ _ hk)
    fun k hk => V.vals_toList φ px hk, eqPt, prod_range_succ]
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hl
  refine congrArg₂ _ ?_ (by simp [pv, Inner.eq1, Nat.not_lt.2 hl])
  rw [show range M.lv1 = range (l + d) by rw [hd], prod_range_add, show M.lv1 - l = d by omega]
  refine congrArg₂ _ (prod_congr rfl fun k hk => by simp [pv, mem_range.1 hk])
    (prod_congr rfl fun k hk => ?_)
  have hk' := mem_range.1 hk
  have : pv φ σ (fun k => if k < l then p k else if k < M.lv1 then bitsOf X.O first k else p l) (l + k) =
      Iop.bitsOf first (l + k) := by
    rw [← pv_bits φ h1]; simp only [pv]; rw [if_neg (by omega), if_pos (by omega)]
  rw [this, Iop.bitsOf, eq_bit (V.two φ X), Nat.testBit_shiftRight]; rfl

theorem alg_basesStart (a b c d v lam : Lc R) :
    Spec X σ (turns (power X.O lam) (nots X.O [a, b, c, d] ++ [[]]) (v, lam)) fun s =>
      val φ σ s.1 = val φ σ v + val φ σ lam * (val φ σ a + 1) + val φ σ lam ^ 2 * (val φ σ b + 1) +
        val φ σ lam ^ 3 * (val φ σ c + 1) + val φ σ lam ^ 4 * (val φ σ d + 1) := by
  refine (spec_turns _ (Powers φ σ [] (val φ σ) (val φ σ lam) (val φ σ v)) _ (fun done i _ b _ =>
    (alg_power φ [] _ _ lam i done i b).mono fun _ _ h => h rfl) _ [] _ rfl).mono fun s h1 h => ?_
  rw [(h ⟨by simp, by simp⟩).2]
  simp [nots, sum_range_succ, V.val_compl φ h1]; ring

omit [Algebra (ZMod 2) K] in
theorem powers_five {ι : Type} {z a b c d e : ι} {F : ι → E} {lam w : E} {s}
    (h : Powers φ σ z F lam w [a, b, c, d, e] s) : val φ σ s.1 =
      w + lam * F a + lam ^ 2 * F b + lam ^ 3 * F c + lam ^ 4 * F d + lam ^ 5 * F e := by
  rw [h.2]; simp [sum_range_succ]; ring

theorem alg_basesEnd (hM : M.Ok) (x gp gk xp pk : Pt R) (lam claim : Lc R) (px v : Pt R) :
    Spec X σ (basesEnd X.O (shapeOf M kw0 kw1) x gp gk xp pk lam claim px v) fun _ =>
      let A (p : Pt R) (l c₀ : ℕ) : E := eqPt l (pv φ σ p) (pv φ σ px) *
        eqv (M.lv1 - l) (drop l (pv φ σ px)) (c₀ >>> l) * Inner.eq1 (pv φ σ p l) (pv φ σ px M.lv1)
      let lam := val φ σ lam
      (Inner.eq1 (pv φ σ xp M.lc) (pv φ σ px M.lv1) * pv φ σ v 0 + lam * A x M.lr 0 +
        lam ^ 2 * A x M.lr (2 ^ M.lr) + lam ^ 3 * A gp (M.n + 2) M.we + lam ^ 4 * A gk M.n M.wk +
        lam ^ 5 * A pk M.lck M.ck) * pv φ σ v 1 = val φ σ claim := by
  refine (bindM (alg_sameHalf φ _ _ _) fun w => bindM (spec_eachFold _ (Powers φ σ []
    (fun p => eqPt p.length (vals φ σ p) (vals φ σ (toList (M.lv1 + 1) px))) (val φ σ lam) (val φ σ w))
    _ _ fun done i _ b _ => (bindM (V.eqEval φ _ _) fun e => alg_power φ []
      (fun p => eqPt p.length (vals φ σ p) (vals φ σ (toList (M.lv1 + 1) px))) (val φ σ w) lam e done i b).mono ?_)
    fun s => V.assertMul φ _ _ _).mono ?_
  · rintro c - ⟨e, he, h⟩; exact h he.2
  rintro _ h1 ⟨w, a1, s, a2, a3⟩ A lam'
  have l1 := lr_le hM
  have l2 := block_le hM.blocks.1
  have l3 := block_le hM.blocks.2.2.1
  have h := powers_five φ (a2 ⟨by simp, by simp⟩)
  have e1 := extend_eq φ (X := X) (kw0 := kw0) (kw1 := kw1) h1 x px 0 (show M.lr ≤ M.lv1 by omega)
  have e2 := extend_eq φ (X := X) (kw0 := kw0) (kw1 := kw1) h1 x px (2 ^ M.lr) (show M.lr ≤ M.lv1 by omega)
  have e3 := extend_eq φ (X := X) (kw0 := kw0) (kw1 := kw1) h1 gp px M.we (show M.n + 2 ≤ M.lv1 by omega)
  have e4 := extend_eq φ (X := X) (kw0 := kw0) (kw1 := kw1) h1 gk px M.wk (show M.n ≤ M.lv1 by omega)
  have e5 := extend_eq φ (X := X) (kw0 := kw0) (kw1 := kw1) h1 pk px M.ck (show M.lck ≤ M.lv1 by omega)
  have h' : val φ σ s.1 = val φ σ w + lam' * A x M.lr 0 + lam' ^ 2 * A x M.lr (2 ^ M.lr) +
      lam' ^ 3 * A gp (M.n + 2) M.we + lam' ^ 4 * A gk M.n M.wk + lam' ^ 5 * A pk M.lck M.ck := by
    simp only [A, ← e1, ← e2, ← e3, ← e4, ← e5]; exact h
  rw [← a3, h', a1]; rfl

theorem alg_split (pg v : Pt R) (value : Lc R) :
    Spec X σ (splitCheck X.O (shapeOf M kw0 kw1) pg v value) fun _ =>
      pv φ σ v 0 * ∏ j ∈ Ico M.hb M.cut, (1 + pv φ σ pg j) +
        pv φ σ v 1 * (pv φ σ pg M.hb * ∏ j ∈ Ico (M.hb + 1) M.cut, (1 + pv φ σ pg j)) +
        pv φ σ v 2 * ∑ i ∈ Ico 1 9, eqv M.cut (pv φ σ pg) (2 ^ (M.hb + 1) + i - 1) = val φ σ value := by
  refine (bindM (alg_nots φ _ _ _) fun rt => bindM (alg_nots φ _ _ _) fun t => bindM (V.mul φ _ _)
    fun rk => bindM (V.seqTab φ 8 _ _ fun i _ => V.eqAtP φ _ _ _) fun fb => bindM (V.mul φ _ _) fun a =>
    bindM (V.mulAdd φ _ _ _) fun b => bindM (V.mulAdd φ _ _ _) fun s => V.assertEq φ _ _).mono ?_
  rintro _ - ⟨rt, a1, t, a2, rk, a3, fb, a4, a, a5, b, a6, s, a7, a8⟩
  have e : val φ σ (sum X.O fb) = ∑ i ∈ Ico 1 9, eqv M.cut (pv φ σ pg) (2 ^ (M.hb + 1) + i - 1) := by
    rw [V.val_sum, V.sum_vals, a4.1, sum_Ico_eq_sum_range]
    exact sum_congr rfl fun i hi => (a4.2 i (mem_range.1 hi)).trans
      (by rw [add_comm 1 i, ← add_assoc, Nat.add_sub_cancel]; rfl)
  rw [← a8, a7, a6, a5, a3, a2, a1, e]
  simp only [pv, shapeOf, Shape.hb, Rm.hb]; ring

omit [Algebra (ZMod 2) K] in
theorem pv_tab {t : List (Lc R)} {n : ℕ} {f : ℕ → E} (h : TabV φ σ t n f) :
    pv φ σ (ofList t) = fun i => if i < n then f i else 0 := funext (TabV.at h)

theorem region_congr {g : ℕ} {p p' w w' : ℕ → E} (hp : p = p') (hw : ∀ k < 8, w k = w' k) {i : ℕ}
    (hi : i < (shapeOf M [] []).cols.length) :
    M.region g p w ((shapeOf M [] []).cols.getD i 0) = M.region g p' w' ((shapeOf M [] []).cols.getD i 0) := by
  rw [Rm.region, Rm.region, hp, hw _ (mem_cols (getD_cols hi)).2.1]

theorem alg_fixed (o : Tree.BotOut R) (v : Pt R) (mu : Lc R) :
    Spec X σ (fixedClaims X.O (shapeOf M kw0 kw1) o v mu) fun x => ∀ b : Trees.BotOut E,
      Bt φ σ M.lm (M.cut + 4) o b →
      let pg := drop 3 b.word
      let ww := eqv 3 b.word
      let e₁ : ℕ → E := fun k => if k < M.lm then b.row k else if k < M.lr then pg (k - M.lm) else 0
      let e₂ : ℕ → E := fun k => if k < M.lm then b.row k else
        if k < M.lr then Iop.bitsOf (M.mult >>> M.lm) (k - M.lm) else 0
      Shows φ σ M x.1 (M.onC3 (fun x => M.region 0 e₁ ww x + val φ σ mu * M.region 1 e₁ ww x) (eqv 6 b.bit)
        (pg M.cut) e₁ (pv φ σ v 0 + val φ σ mu * pv φ σ v 1)) ∧
      Shows φ σ M x.2 (M.onC3 (M.region 0 e₂ ww) (eqv 6 b.bit) (pg M.cut) e₂ (pv φ σ v 2)) := by
  refine (bindM (V.eqWiresP φ 6 _) fun bitw => bindM (V.eqWiresP φ 3 _) fun ww =>
    bindM (weights_ok φ _ _ _) fun wt => bindM (weights_ok φ _ _ _) fun wk =>
    bindM (weights_ok φ _ _ _) fun wm => bindM (V.seqList φ ([], []) _ _
      (fun x => val φ σ mu * val φ σ x.2 + val φ σ x.1) fun x _ => V.mulAdd φ _ _ _) fun wtk =>
    bindM (V.mulAdd φ _ _ _) fun tkv => pureM _).mono ?_
  rintro _ h1 ⟨bitw, a1, ww, a2, wt, a3, wk, a4, wm, a5, wtk, a6, tkv, a7, rfl⟩ b hb pg ww' e₁ e₂
  obtain ⟨b1, b2, b3, -⟩ := hb
  have hc := hb_cut M
  have hbit : Lists φ σ bitw 64 (eqv 6 b.bit) :=
    ⟨a1.1, fun i hi => (a1.2 i hi).trans (V.eqv_congr (fun k hk => (b3 k hk).symm) i)⟩
  have hww : ∀ k < 8, pv φ σ (ofList ww) k = ww' k := fun k hk =>
    (a2.2 k hk).trans (V.eqv_congr (fun j hj => (b2 j (by omega)).symm) k)
  have p1 : pv φ σ (fun k => if k < M.lm then o.row k else if k < M.lr then
      frm 3 o.word (k - M.lm) else []) = e₁ := by
    funext k; simp only [pv, e₁]; split_ifs with c1 c2
    exacts [(b1 k c1).symm, (b2 _ (by unfold Rm.hb at hc; omega)).symm, V.val_nil φ]
  have p2 : pv φ σ (fun k => if k < M.lm then o.row k else if k < M.lr then
      bitsOf X.O (M.mult >>> M.lm) (k - M.lm) else []) = e₂ := by
    funext k; simp only [pv, e₂]; split_ifs with c1 c2
    exacts [(b1 k c1).symm, congrFun (pv_bits φ h1 _) _, V.val_nil φ]
  have hy : val φ σ (frm 3 o.word M.cut) = pg M.cut := (b2 _ (by omega)).symm
  refine ⟨shows_onC3 φ ⟨by rw [a6.1, List.length_zip, a3.1, a4.1, min_self], fun i hi => ?_⟩ hbit hy
    (fun k _ => congrFun p1 k) (by rw [a7, add_comm]; rfl), shows_onC3 φ ⟨a5.1, fun i hi =>
      (a5.2 i hi).trans (region_congr p2 hww hi)⟩ hbit hy (fun k _ => congrFun p2 k) rfl⟩
  have i1 : i < wt.length := a3.1 ▸ hi
  have i2 : i < wk.length := a4.1 ▸ hi
  refine (a6.2 i (by simp [i1, i2])).trans ?_
  beta_reduce
  rw [← ((a3.2 i hi).trans (region_congr p1 hww hi) :), ← ((a4.2 i hi).trans (region_congr p1 hww hi) :)]
  simp [pv, ofList, List.getD_eq_getElem?_getD, i1, i2, add_comm]

theorem alg_rankClaims (hW : Words X M kw0 kw1) (etap : Lc R) (pt v : Pt R) :
    Spec X σ (rankClaims X.O (shapeOf M kw0 kw1) etap pt v) fun x =>
      let η' := val φ σ etap
      let ww : ℕ → E := fun w => if w < 5 then η' ^ w else 0
      let e₁ : ℕ → E := fun k => if k < M.n then pv φ σ pt k else 0
      let e₂ : ℕ → E := fun k => if k < 2 then 0 else if k < M.n + 2 then pv φ σ pt (k - 2)
        else Iop.bitsOf (M.we >>> (M.n + 2)) (k - (M.n + 2))
      Shows φ σ M x.1 (M.onC3 (M.region 2 e₁ ww) M.k64 (η' ^ 5) e₁ (pv φ σ v 0)) ∧
      Shows φ σ M x.2 (M.onC3 (M.region 0 e₂ ww) M.k64 (η' ^ 5) e₂ (pv φ σ v 1)) := by
  refine (bindM (spec_turns _ (fun done (a : Lc R × List (Lc R)) => val φ σ a.1 = val φ σ etap ^ done.length ∧
      TabV φ σ a.2 done.length fun w => val φ σ etap ^ w) _ (fun done i _ b _ =>
      (bindM (V.mul φ _ _) fun p => pureM _).mono ?_) _ [] _ rfl) fun e =>
    bindM (weights_ok φ _ _ _) fun wc => bindM (weights_ok φ _ _ _) fun wd => pureM _).mono ?_
  · rintro _ - ⟨p, hp, rfl⟩ ⟨h1, h2⟩
    refine ⟨by simp [hp, h1, pow_succ], by simp [h2.1], fun w hw => ?_⟩
    rw [V.vals_append, h2.1]; split_ifs with c
    · exact h2.2 w c
    · obtain rfl : w = done.length := by simp at hw; omega
      simpa using h1
  rintro _ h1 ⟨e, a1, wc, a2, wd, a3, rfl⟩ η' ww e₁ e₂
  obtain ⟨b1, b2⟩ := a1 ⟨by simp [V.val_one φ h1], rfl, fun _ h => absurd h (by simp)⟩
  have hww : ∀ k < 8, pv φ σ (ofList e.2) k = ww k := fun k _ => congrFun (pv_tab φ b2) k
  have p1 : pv φ σ (fun k => if k < M.n then pt k else []) = e₁ := by
    funext k; simp only [pv, e₁]; split_ifs; exacts [rfl, V.val_nil φ]
  have p2 : pv φ σ (fun k => if k < 2 then [] else if k < M.n + 2 then pt (k - 2) else
      bitsOf X.O (M.we >>> (M.n + 2)) (k - (M.n + 2))) = e₂ := by
    funext k; simp only [pv, e₂]; split_ifs; exacts [V.val_nil φ, rfl, congrFun (pv_bits φ h1 _) _]
  exact ⟨shows_onC3 φ ⟨a2.1, fun i hi => (a2.2 i hi).trans (region_congr p1 hww hi)⟩ (lists_k64 φ hW h1) b1
      (fun k _ => congrFun p1 k) rfl,
    shows_onC3 φ ⟨a3.1, fun i hi => (a3.2 i hi).trans (region_congr p2 hww hi)⟩ (lists_k64 φ hW h1) b1
      (fun k _ => congrFun p2 k) rfl⟩

end Aggregate.Iop.Fidelity.Rows
