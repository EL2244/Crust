import Aggregate.Circuit.Proof.Fidelity.RowsAlgTwo
import Aggregate.Unregistered.Proof.Fidelity.RowsOut
open Aggregate.Iop.Inner

open Finset hiding val toList

namespace Aggregate.Iop.Fidelity.Rows.Any

open Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Tree Aggregate.Iop.Fidelity.Walk
open Aggregate.Iop.Fidelity.Top hiding GClaims LinkOut Parts
open Aggregate.Iop.Inner hiding Rm LinkOut Machine Parts
open Aggregate.Iop.Inner.Any (Rm LinkOut Machine)

variable {K R E : Type} [Field K] [Algebra (ZMod 2) K] [Field R] [Algebra K R] [Field E] [Algebra K E]
  {X : Model K R} (φ : R →ₐ[K] E) {σ : ℕ → K} {M : Any.Rm K} {kw0 kw1 : List (ℕ × ℕ)}

theorem block_le {f l : ℕ} (h : M.Block f l) : l ≤ M.lr :=
  (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (le_trans (Nat.le_add_left _ _) h.2)

theorem hb_cut (M : Any.Rm K) : M.hb + 1 < M.cut := Rows.hb_cut (older M)

theorem lr_le (h : M.Ok) : M.lr + 2 ≤ M.lv1 := by
  have := hb_cut M; have := block_le h.blocks.2.2.2.2.2.1
  unfold Any.Rm.lv1 Any.Rm.hb at *; omega

theorem alg_r1End (ch : Chal R) (claim : Lc R) (pt v : Pt R) :
    Spec X σ (r1End X.O (shapeOf M kw0 kw1) ch claim pt v) fun _ => ∀ u : E,
      Lists φ σ ch.xi (M.lr + 1) (fun k => u ^ 2 ^ k) →
      let eL := ∏ i ∈ Ico 12 M.lr, (1 + pv φ σ pt i)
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

open Classical in
theorem alg_closed (x pc : Pt R) : Spec X σ (closedPart X.O (shapeOf M kw0 kw1) x pc) fun c =>
    let blk (f l c₀ : ℕ) : E := eqv (M.lr - l) (drop l (pv φ σ x)) (f >>> l) *
      eqv (M.lc - l) (drop l (pv φ σ pc)) (c₀ >>> l) * eqPt l (pv φ σ x) (pv φ σ pc)
    val φ σ c = blk M.we (M.n + 2) M.wec + (if M.WkOut then blk M.wk M.n M.wkc else 0) +
      blk M.wa (M.n + 3) M.wac := by
  refine (bindM (Rows.alg_closed φ (M := older M) x pc) fun w =>
    bindM (alg_blk φ (M := older M) x pc _ _ _) fun t => pureM _).mono ?_
  rintro _ - ⟨w, hw, t, ht, rfl⟩ blk
  rw [V.val_add, hw, ht]; rfl

open Classical in
theorem alg_r2End (x : Pt R) (half lam claim : Lc R) (pc v : Pt R) :
    Spec X σ (r2End X.O (shapeOf M kw0 kw1) x half lam claim pc v) fun _ =>
      let blk (f l c₀ : ℕ) : E := eqv (M.lr - l) (drop l (pv φ σ x)) (f >>> l) *
        eqv (M.lc - l) (drop l (pv φ σ pc)) (c₀ >>> l) * eqPt l (pv φ σ x) (pv φ σ pc)
      (Inner.eq1 (pv φ σ x M.lr) (pv φ σ pc M.lc) *
          (blk M.we (M.n + 2) M.wec + (if M.WkOut then blk M.wk M.n M.wkc else 0) + blk M.wa (M.n + 3) M.wac) +
        val φ σ lam * Inner.eq1 (val φ σ half) (pv φ σ pc M.lc) * pv φ σ v 0) * pv φ σ v 1 =
        val φ σ claim := by
  refine (bindM (alg_closed φ _ _) fun w => bindM (alg_sameHalf φ _ _ _) fun w1 =>
    bindM (alg_sameHalf φ _ _ _) fun wm => bindM (V.mulAdd φ _ _ _) fun s => V.assertMul φ _ _ _).mono ?_
  rintro _ - ⟨w, a1, w1, a2, wm, a3, s, a4, a5⟩ blk
  rw [← a5, a4, a3, a2, a1]
  simp only [blk, pv, shapeOf]; ring

omit [Algebra (ZMod 2) K] in
theorem alg_basesStart (a b c d e v lam : Lc R) :
    Spec X σ (turns (power X.O lam) (nots X.O [a, b, c, d] ++ [[], compl X.O e]) (v, lam)) fun s =>
      val φ σ s.1 = val φ σ v + val φ σ lam * (val φ σ a + 1) + val φ σ lam ^ 2 * (val φ σ b + 1) +
        val φ σ lam ^ 3 * (val φ σ c + 1) + val φ σ lam ^ 4 * (val φ σ d + 1) +
        val φ σ lam ^ 6 * (val φ σ e + 1) := by
  refine (spec_turns _ (Powers φ σ [] (val φ σ) (val φ σ lam) (val φ σ v)) _ (fun done i _ b _ =>
    (alg_power φ [] _ _ lam i done i b).mono fun _ _ h => h rfl) _ [] _ rfl).mono fun s h1 h => ?_
  rw [(h ⟨by simp, by simp⟩).2]
  simp [nots, sum_range_succ, V.val_compl φ h1]; ring

omit [Algebra (ZMod 2) K] in
theorem powers_six {ι : Type} {z a b c d e f : ι} {F : ι → E} {lam w : E} {s}
    (h : Powers φ σ z F lam w [a, b, c, d, e, f] s) : val φ σ s.1 =
      w + lam * F a + lam ^ 2 * F b + lam ^ 3 * F c + lam ^ 4 * F d + lam ^ 5 * F e + lam ^ 6 * F f := by
  rw [h.2]; simp [sum_range_succ]; ring

theorem alg_basesEnd (hM : M.Ok) (x gp gk ga xp pk : Pt R) (lam claim : Lc R) (px v : Pt R) :
    Spec X σ (basesEnd X.O (shapeOf M kw0 kw1) x gp gk ga xp pk lam claim px v) fun _ =>
      let A (p : Pt R) (l c₀ : ℕ) : E := eqPt l (pv φ σ p) (pv φ σ px) *
        eqv (M.lv1 - l) (drop l (pv φ σ px)) (c₀ >>> l) * Inner.eq1 (pv φ σ p l) (pv φ σ px M.lv1)
      let lam := val φ σ lam
      (Inner.eq1 (pv φ σ xp M.lc) (pv φ σ px M.lv1) * pv φ σ v 0 + lam * A x M.lr 0 +
        lam ^ 2 * A x M.lr (2 ^ M.lr) + lam ^ 3 * A gp (M.n + 2) M.we + lam ^ 4 * A gk M.n M.wk +
        lam ^ 5 * A pk M.lck M.ck + lam ^ 6 * A ga (M.n + 3) M.wa) * pv φ σ v 1 = val φ σ claim := by
  refine (bindM (alg_sameHalf φ _ _ _) fun w => bindM (spec_eachFold _ (Powers φ σ []
    (fun p => eqPt p.length (vals φ σ p) (vals φ σ (toList (M.lv1 + 1) px))) (val φ σ lam) (val φ σ w))
    _ _ fun done i _ b _ => (bindM (V.eqEval φ _ _) fun e => alg_power φ []
      (fun p => eqPt p.length (vals φ σ p) (vals φ σ (toList (M.lv1 + 1) px))) (val φ σ w) lam e done i b).mono ?_)
    fun s => V.assertMul φ _ _ _).mono ?_
  · rintro c - ⟨e, he, h⟩; exact h he.2
  rintro _ h1 ⟨w, a1, s, a2, a3⟩ A lam'
  have l1 := lr_le hM
  have l2 := block_le hM.blocks.1
  have l3 := block_le hM.blocks.2.2.2.1
  have l4 := block_le hM.blocks.2.2.1
  have h := powers_six φ (a2 ⟨by simp, by simp⟩)
  have e (p : Pt R) (f : ℕ) {l : ℕ} (hl : l ≤ M.lv1) :
      eqPt (extend X.O (shapeOf M kw0 kw1).toShape p f l).length
        (vals φ σ (extend X.O (shapeOf M kw0 kw1).toShape p f l)) (vals φ σ (toList (M.lv1 + 1) px)) = A p l f :=
    extend_eq φ (M := older M) h1 p px f hl
  have h' : val φ σ s.1 = val φ σ w + lam' * A x M.lr 0 + lam' ^ 2 * A x M.lr (2 ^ M.lr) +
      lam' ^ 3 * A gp (M.n + 2) M.we + lam' ^ 4 * A gk M.n M.wk + lam' ^ 5 * A pk M.lck M.ck +
      lam' ^ 6 * A ga (M.n + 3) M.wa := by
    rw [← e x 0 (by omega), ← e x (2 ^ M.lr) (by omega), ← e gp M.we (by omega), ← e gk M.wk (by omega),
      ← e pk M.ck (by omega), ← e ga M.wa (by omega)]
    exact h
  rw [← a3, h', a1]; rfl

end Aggregate.Iop.Fidelity.Rows.Any
