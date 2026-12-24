import Aggregate.Circuit.Proof.Fidelity.Elems
import Aggregate.Circuit.Proof.Fidelity.RowsParts
open Aggregate.Iop.Inner

open Finset hiding val toList

namespace Aggregate.Iop.Fidelity.Rows

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Top Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Fidelity.Walk Aggregate.Iop.Inner

variable {K R E : Type} [Field K] [Algebra (ZMod 2) K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  {X : Model K R} (φ : R →ₐ[K] E) {σ : ℕ → K} {M : Rm K} {kw0 kw1 : List (ℕ × ℕ)}

theorem hb_cut (M : Rm K) : M.hb + 1 < M.cut :=
  (Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by omega)

theorem block_le {f l : ℕ} (h : M.Block f l) : l ≤ M.lr :=
  (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (le_trans (Nat.le_add_left _ _) h.2)

theorem lr_le (h : M.Ok) : M.lr + 2 ≤ M.lv1 := by
  have := hb_cut M; have := block_le h.blocks.2.2.2.2.1
  unfold Rm.lv1 Rm.hb at *; omega

theorem mem_cols {S : Shape} {x : ℕ × ℕ × ℕ} (h : x ∈ S.cols) :
    x.1 < 4 ∧ x.2.1 < 8 ∧ x.2.2 < 2 ^ (S.le - S.hc) := by
  simp only [Shape.cols, List.mem_flatMap, List.mem_map, List.mem_range] at h
  obtain ⟨g, hg, w, hw, k, hk, rfl⟩ := h
  exact ⟨hg, show w < 8 by split_ifs at hw <;> omega, hk⟩

theorem getD_cols {S : Shape} {i : ℕ} (h : i < S.cols.length) : S.cols.getD i 0 ∈ S.cols := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

omit [Algebra (ZMod 2) K] in
theorem pv_bits (h : σ (stmt 0) = 1) (x : ℕ) : pv φ σ (bitsOf X.O x) = Iop.bitsOf x := by
  funext j; simp only [pv, bitsOf, Iop.bitsOf]; split_ifs <;> simp [V.val_one φ h]

omit [Algebra (ZMod 2) K] in
theorem alg_nots (p : Pt R) (a b : ℕ) : Spec X σ (prod X.O (notsOn X.O p a b)) fun c =>
    val φ σ c = ∏ j ∈ Ico a b, (1 + pv φ σ p j) := by
  have e : notsOn X.O p a b = toList (b - a) fun k => compl X.O (p (a + k)) := by
    simp [notsOn, toList, List.range'_eq_map_range, Function.comp_def]
  rw [e]
  refine (V.prodP φ _ _).mono fun c h1 h => ?_
  rw [h, prod_Ico_eq_prod_range]
  exact prod_congr rfl fun k _ => V.val_compl φ h1 _

omit [Algebra (ZMod 2) K] in
theorem alg_ladder (n : ℕ) (x : Lc R) :
    Spec X σ (ladder X.O n x) fun l => Lists φ σ l (n + 1) fun k => val φ σ x ^ 2 ^ k := by
  induction n generalizing x with
  | zero => exact Spec.pure fun _ => ⟨rfl, fun i hi => by obtain rfl : i = 0 := by omega
                                                          simp [pv, ofList]⟩
  | succ n ih =>
    refine (bindM (V.sq φ x) fun y => bindM (ih y) fun r => pureM _).mono ?_
    rintro _ - ⟨y, hy, r, hr, rfl⟩
    refine ⟨by simp [hr.1], fun i hi => ?_⟩
    cases i with
    | zero => simp [pv, ofList]
    | succ i => exact (hr.2 i (by omega)).trans (by beta_reduce; rw [hy, ← pow_mul, pow_succ'])

omit [Algebra (ZMod 2) K] in
theorem alg_sameHalf (x a b : Lc R) : Spec X σ (sameHalf X.O x a b) fun c =>
    val φ σ c = Inner.eq1 (val φ σ a) (val φ σ b) * val φ σ x :=
  (V.mul φ _ _).mono fun _ h1 h => by rw [h, V.val_eq1 φ h1, mul_comm]; rfl

def Powers (σ : ℕ → K) {ι : Type} (d : ι) (F : ι → E) (lam w : E) (done : List ι) (a : Lc R × Lc R) : Prop :=
  val φ σ a.2 = lam ^ (done.length + 1) ∧
    val φ σ a.1 = w + ∑ i ∈ range done.length, lam ^ (i + 1) * F (done.getD i d)

omit [Algebra (ZMod 2) K] in
theorem alg_power {ι : Type} (d : ι) (F : ι → E) (w : E) (lam e : Lc R) (done : List ι) (i : ι) (a) :
    Spec X σ (power X.O lam a e) fun c => val φ σ e = F i →
      Powers φ σ d F (val φ σ lam) w done a → Powers φ σ d F (val φ σ lam) w (done ++ [i]) c := by
  refine (bindM (V.mulAdd φ _ _ _) fun s => bindM (V.mul φ _ _) fun p => pureM _).mono ?_
  rintro _ - ⟨s, hs, p, hp, rfl⟩ he ⟨h1, h2⟩
  refine ⟨by simp [hp, h1, pow_succ], ?_⟩
  rw [List.length_append, List.length_singleton, sum_range_succ, hs, h1, h2, he,
    List.getD_append_right _ _ _ _ le_rfl]
  have e : ∑ k ∈ range done.length, val φ σ lam ^ (k + 1) * F ((done ++ [i]).getD k d) =
      ∑ k ∈ range done.length, val φ σ lam ^ (k + 1) * F (done.getD k d) :=
    sum_congr rfl fun k hk => by rw [List.getD_append _ _ _ _ (mem_range.1 hk)]
  rw [e]; simp; ring

omit [Algebra (ZMod 2) K] in
theorem alg_high (S : Shape) (p : Pt R) : Spec X σ (high X.O S p) fun t =>
    TabV φ σ t (2 ^ (S.le - S.hc)) (eqv (S.le - S.hc) (drop S.hc (pv φ σ p))) :=
  V.seqTab φ _ _ _ fun i _ => V.eqAtP φ _ _ i

theorem weights_ok : WeightsOk X φ σ M kw0 kw1 := by
  intro g p ww
  refine (bindM (alg_high φ _ p) fun hi => V.seqList φ 0 _ _
    (fun x => if x.1 = g then val φ σ (ww x.2.1) * vals φ σ hi x.2.2 else 0) fun x _ => ?_).mono ?_
  · split_ifs
    exacts [V.mul φ _ _, Spec.pure fun _ => V.val_nil φ]
  rintro w - ⟨hi, h1, h2⟩
  refine ⟨h2.1, fun i h => (h2.2 i h).trans ?_⟩
  have hm := mem_cols (getD_cols (S := shapeOf M kw0 kw1) h)
  beta_reduce; rw [h1.2 _ hm.2.2]; rfl

theorem alg_atPoint (pt : Pt R) : Spec X σ (atPoint X.O (shapeOf M kw0 kw1) pt) fun w =>
    Lists φ σ w (shapeOf M [] []).cols.length fun i => let x := (shapeOf M [] []).cols.getD i 0
      eqv 3 (pv φ σ pt) x.2.1 * eqv (M.le - M.hc) (drop (3 + M.hc) (pv φ σ pt)) x.2.2 *
        eqv 2 (drop (3 + M.le) (pv φ σ pt)) x.1 := by
  refine (bindM (V.eqWiresP φ 3 pt) fun ww => bindM (alg_high φ _ _) fun hi =>
    bindM (V.seqTab φ 4 _ _ fun i _ => V.eqAtP φ _ _ i) fun rg => V.seqList φ 0 _ _
    (fun x => vals φ σ ww x.2.1 * vals φ σ hi x.2.2 * vals φ σ rg x.1) fun x _ =>
      (bindM (V.mul φ _ _) fun a => V.mul φ _ _).mono ?_).mono ?_
  · rintro c - ⟨a, ha, hc⟩; rw [hc, ha]; rfl
  rintro w - ⟨ww, h0, hi, h1, rg, h2, h3⟩
  refine ⟨h3.1, fun i h => (h3.2 i h).trans ?_⟩
  have hm := mem_cols (getD_cols (S := shapeOf M kw0 kw1) h)
  beta_reduce; rw [h0.2 _ hm.2.1, h1.2 _ hm.2.2, h2.2 _ hm.1]
  congr 2
  exact V.eqv_congr (fun k _ => by simp [drop, pv, frm, shapeOf, add_assoc]) _

theorem shows_onC3 {wcol wbit : List (Lc R)} {y v : Lc R} {p : Pt R} {wc wb pr} {y' v' : E}
    (h1 : Lists φ σ wcol (shapeOf M [] []).cols.length fun i => wc ((shapeOf M [] []).cols.getD i 0))
    (h2 : Lists φ σ wbit 64 wb) (h3 : val φ σ y = y') (h4 : ∀ k < M.hc, pv φ σ p k = pr k)
    (h5 : val φ σ v = v') :
    Shows φ σ M (onC3 (shapeOf M kw0 kw1) wcol wbit y p v) (M.onC3 wc wb y' pr v') := by
  refine ⟨⟨wc, rfl, h1⟩, h2, ⟨by simp [onC3, shapeOf], fun i hi => ?_⟩, h5⟩
  cases i with
  | zero => exact h3
  | succ i => exact (V.vals_toList φ p (n := M.hc) (by omega)).trans (h4 i (by omega))

theorem lists_k64 (hW : Words X M kw0 kw1) (h : σ (stmt 0) = 1) : Lists φ σ (k64 X.O) 64 M.k64 := by
  refine ⟨by simp [k64], fun i hi => (V.vals_map_range φ _ 64 i).trans ?_⟩
  rw [if_pos hi, V.val_const φ h, Rm.k64, dif_pos hi, hW.1]

theorem alg_r1End (ch : Chal R) (claim : Lc R) (pt v : Pt R) :
    Spec X σ (r1End X.O (shapeOf M kw0 kw1) ch claim pt v) fun _ => ∀ u : E,
      Lists φ σ ch.xi (M.lr + 1) (fun k => u ^ 2 ^ k) →
      let eL := ∏ i ∈ Ico 11 M.lr, (1 + pv φ σ pt i)
      val φ σ claim = eqPt (M.lr + 1) (fun k => u ^ 2 ^ k) (pv φ σ pt) *
        (pv φ σ v 0 + (eL * pv φ σ v 1 + 1 + eL) + 1 +
          eqv M.lr (pv φ σ pt) M.one * (vals φ σ ch.eta 0 + 1) +
          pv φ σ v 3 * pv φ σ v 4 * (eL * pv φ σ v 2 + 1 + eL)) := by
  refine (bindM (alg_nots φ _ _ _) fun el => bindM (V.mulAdd φ _ _ _) fun ll =>
    bindM (V.mulAdd φ _ _ _) fun nn => bindM (V.eqAtP φ _ _ _) fun e1 => bindM (V.mul φ _ _) fun onef =>
    bindM (V.mul φ _ _) fun rr => bindM (V.mul φ _ _) fun rrn => bindM (V.eqEval φ _ _) fun e =>
    V.assertMul φ _ _ _).mono ?_
  rintro _ h1 ⟨el, a1, ll, a2, nn, a3, e1, a4, onef, a5, rr, a6, rrn, a7, e, a8, a9⟩ u hx eL
  rw [← a9, a8.2, hx.1]
  refine congrArg₂ _ (V.eqPt_congr hx.2 fun k hk => V.vals_toList φ pt hk) ?_
  simp only [V.val_sum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, a7, a6, a5, a4, a3,
    a2, V.val_add, V.val_one φ h1, a1]
  simp only [eL, pv, vals, ofList, shapeOf]; ring

theorem alg_blk (x pc : Pt R) (row l cell : ℕ) :
    Spec X σ (blk X.O (shapeOf M kw0 kw1) x pc row l cell) fun c => val φ σ c =
      eqv (M.lr - l) (drop l (pv φ σ x)) (row >>> l) * eqv (M.lc - l) (drop l (pv φ σ pc)) (cell >>> l) *
        eqPt l (pv φ σ x) (pv φ σ pc) := by
  refine (bindM (V.eqAtP φ _ _ _) fun a => bindM (V.eqAtP φ _ _ _) fun b => bindM (V.eqEvalP φ _ _ _)
    fun c => bindM (V.mul φ _ _) fun ab => V.mul φ _ _).mono ?_
  rintro _ - ⟨a, a1, b, a2, c, a3, ab, a4, a5⟩
  rw [a5, a4, a3, a2, a1]; rfl

open Classical in
theorem alg_closed (x pc : Pt R) : Spec X σ (closedPart X.O (shapeOf M kw0 kw1) x pc) fun c =>
    let blk (f l c₀ : ℕ) : E := eqv (M.lr - l) (drop l (pv φ σ x)) (f >>> l) *
      eqv (M.lc - l) (drop l (pv φ σ pc)) (c₀ >>> l) * eqPt l (pv φ σ x) (pv φ σ pc)
    val φ σ c = blk M.we (M.n + 2) M.wec + if M.WkOut then blk M.wk M.n M.wkc else 0 := by
  have e : (shapeOf M kw0 kw1).wkOut = true ↔ M.WkOut := by
    change (!(decide (M.mc ≤ M.wk) && decide (M.wk < M.mc + 2 ^ M.lmc))) = true ↔
      ¬ (M.mc ≤ M.wk ∧ M.wk < M.mc + 2 ^ M.lmc)
    by_cases a : M.mc ≤ M.wk <;> by_cases b : M.wk < M.mc + 2 ^ M.lmc <;> simp [a, b]
  refine (alg_blk φ x pc _ _ _).bind fun w => ?_
  split_ifs with h h' h'
  · refine (bindM (alg_blk φ x pc _ _ _) fun t => pureM _).mono ?_
    rintro _ - ⟨t, ht, rfl⟩ hw
    rw [V.val_add, hw, ht]; rfl
  · exact absurd (e.1 h) h'
  · exact absurd (e.2 h') h
  · exact Spec.pure fun _ hw => hw.trans (add_zero _).symm

theorem alg_r2Start (x : Pt R) (lt lm leaf lam : Lc R) :
    Spec X σ (r2Start X.O (shapeOf M kw0 kw1) x lt lm leaf lam) fun c => val φ σ c =
      val φ σ lt + 1 + eqv (M.lr - M.lmc) (drop M.lmc (pv φ σ x)) (M.mc >>> M.lmc) * (val φ σ lm + 1) +
        val φ σ lam * (val φ σ leaf + 1) := by
  refine (bindM (V.eqAtP φ _ _ _) fun e => bindM (V.mulAdd φ _ _ _) fun a => V.mulAdd φ _ _ _).mono ?_
  rintro _ h1 ⟨e, a1, a, a2, a3⟩
  simp only [a3, a2, a1, V.val_add, V.val_one φ h1]
  change _ = _ + _ + eqv _ (pv φ σ (frm M.lmc x)) _ * _ + _
  simp only [shapeOf]; ring

open Classical in
theorem alg_r2End (x : Pt R) (half lam claim : Lc R) (pc v : Pt R) :
    Spec X σ (r2End X.O (shapeOf M kw0 kw1) x half lam claim pc v) fun _ =>
      let blk (f l c₀ : ℕ) : E := eqv (M.lr - l) (drop l (pv φ σ x)) (f >>> l) *
        eqv (M.lc - l) (drop l (pv φ σ pc)) (c₀ >>> l) * eqPt l (pv φ σ x) (pv φ σ pc)
      (Inner.eq1 (pv φ σ x M.lr) (pv φ σ pc M.lc) *
          (blk M.we (M.n + 2) M.wec + if M.WkOut then blk M.wk M.n M.wkc else 0) +
        val φ σ lam * Inner.eq1 (val φ σ half) (pv φ σ pc M.lc) * pv φ σ v 0) * pv φ σ v 1 =
        val φ σ claim := by
  refine (bindM (alg_closed φ _ _) fun w => bindM (alg_sameHalf φ _ _ _) fun w1 =>
    bindM (alg_sameHalf φ _ _ _) fun wm => bindM (V.mulAdd φ _ _ _) fun s => V.assertMul φ _ _ _).mono ?_
  rintro _ - ⟨w, a1, w1, a2, wm, a3, s, a4, a5⟩ blk
  rw [← a5, a4, a3, a2, a1]
  simp only [blk, pv, shapeOf]; ring

end Aggregate.Iop.Fidelity.Rows
