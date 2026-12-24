import MoulinHelped.Adaptive.Proof.LinkLate
/-! # The gap of the tags at the first commit of a key generation -/
open Moulin Moulin.Proof MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Link
open Classical Finset Function Shared.Games Common MoulinHelped.Adaptive.Up MoulinHelped.Adaptive.Fast.First
open Moulin.Engine (nth)
open MoulinHelped.Adaptive.Tags (Elt)
open scoped ENNReal
variable {K : Vals} {tk A B : Elt} {o σ γ : OutputShares}

/-- What the masks of the tags take up. -/
def tagMove (K : Vals) (tk : Elt) : Vals := cat (16, 32) 0 (byCoef (369, 81) fun b => shareBlock K b * tk)
/-- What the second factor of the first product and its mask take up. -/
def testMove (A B : Elt) : Vals := UpTag.spot 1 B + UpTag.spot 2 (A * B)
theorem element_testMove (A B : Elt) (k : ℕ) : element (testMove A B) k = if k = 1 then B else if k = 2 then A * B else 0 := by
  rw [testMove, element_add, UpTag.element_spot, UpTag.element_spot]
  split_ifs with a b
  exacts [by omega, add_zero _, zero_add _, add_zero _]
theorem cut_testMove (A B : Elt) : cut (56, 112) (testMove A B) = testMove A B := by
  funext k
  refine Prod.ext ?_ ?_ <;> simp only [cut] <;> split_ifs with h
  · rfl
  · rw [testMove, Pi.add_apply, Prod.fst_add, UpTag.spot_fst _ _ (by omega), UpTag.spot_fst _ _ (by omega), add_zero]
  · rfl
  · rw [testMove, Pi.add_apply, Prod.snd_add, UpTag.spot_snd _ _ (by omega), UpTag.spot_snd _ _ (by omega), add_zero]
theorem cut_tagMove (K : Vals) (tk : Elt) : cut (2968, 1328) (tagMove K tk) = tagMove K tk :=
  cut_cat_wide (n := (16, 32)) (m := (2952, 1296)) _ (cut_byCoef (369, 81) _)
theorem element_tagMove (K : Vals) (tk : Elt) : element (tagMove K tk) 1 = 0 := by
  rw [← element_cut (n := (16, 32)) (by decide), tagMove, cut_cat, ← cutL_apply, map_zero, element_zero]
theorem held_gap (h : cut (2944, 1280) (fun n => ((σ .key n).1, (σ .tieMask n).2)) = K) (hm : σ .macKeys = tagMove K tk) :
    keyWithMasks σ = tagsOn K tk := by
  rw [keyWithMasks, hm, tagsOn, tagMove, ← Tags.cat_cat_zero (l := (2960, 1312)) (n := (2944, 1280)) (m := (16, 32)) (by decide), ← UpTag.cat_cut, h]
  refine (congrArg₂ _ (add_zero _).symm (zero_add _).symm).trans ((cat_add ..).trans (congrArg (· + _) ?_))
  rw [← h]
  funext k
  refine Prod.ext ?_ ?_ <;> simp only [cat, cut] <;> split_ifs <;> rfl
theorem claims_less (hK : cut (2944, 1280) K = K) (h : keyWithMasks σ = tagsOn K (element (o .macKeys) 1))
    (h0 : ∀ e ∈ [0, 3, 4, 5], element (σ .tagTest) e = 0) (h2 : element (σ .tagTest) 2 = element (o .tagTest) 0 * element (σ .tagTest) 1) :
    tagRelations (o - σ) = tagRelations o := by
  have e (b : ℕ) : tagAt (tagsOn K (element (o .macKeys) 1)) b = coefAt (369, 81) (byCoef (369, 81) fun b => shareBlock K b * element (o .macKeys) 1) b := by
    rw [tagsOn, tagAt_add, UpTag.tagAt_share hK, zero_add, tagAt_eq, skip_cat]
  refine congrArg₂ (cat (2952, 1296)) ?_ ?_
  · simp only [lin_keyHeld.map_sub, h, recordAt_sub, tagKey_sub, tagAt_sub, key_tagsOn hK, block_tagsOn, sub_zero, tagKey_held, e]
    exact byCoef_congr ⟨fun b hb => by simp only [Prod.fst_sub, Prod.fst_mul, (coefAt_byCoef ..).1 hb]; ring,
      fun b hb => by simp only [Prod.snd_sub, Prod.snd_mul, (coefAt_byCoef ..).2 hb]; ring⟩
  · simp only [triples, Pi.sub_apply, element_sub, h0 0 (by simp), h0 3 (by simp), h0 4 (by simp), h0 5 (by simp), h2, sub_zero]
    exact congrArg (cat _ · _) (congrArg narrow (by ring))
theorem held_congr' {o o' : OutputShares} (h1 : o .key = o' .key) (h2 : o .tieMask = o' .tieMask) (h3 : o .macKeys = o' .macKeys) :
    keyWithMasks o = keyWithMasks o' := by unfold keyWithMasks; rw [h1, h2, h3]
theorem raised_key (r : Row) {k : Pair} (h : InRange k) : keyAndGram r k = raised (cut (2944, 0) (keyAndGram r k)) := by
  funext n
  refine Prod.ext ?_ ?_
  · show _ = if n < 2944 then (if n < 2944 then _ else 0) else 0
    split_ifs with c
    exacts [rfl, if_neg c]
  · show _ = if n < 1280 then (((if n < 2944 then (keyAndGram r k n).1 else 0).valMinAbs : ℤ) : Fq) else 0
    by_cases c : n < 1280
    · rw [if_pos c, if_pos (by omega), plain_P _ _ (by omega), Up.Alg.valMinAbs_small (flat_small h n)]
      simp only [keyAndGram, cut, c, show n < 2816 by omega, if_true]; rfl
    · rw [if_neg c]; exact if_neg c
omit [Bad] in
theorem mean_turn {α : Type} [Fintype α] [AddCommGroup α] (δ : α → α) (h : ∀ u, δ (u + δ u) = δ u) (F : α → ℝ≥0∞) :
    avg (unif α) F = avg (unif α) fun u => F (u + δ u) := by
  have inj : Injective fun u => u + δ u := fun u v e => by
    have e : u + δ u = v + δ v := e
    rw [(h u).symm.trans ((congrArg δ e).trans (h v))] at e; exact add_right_cancel e
  exact (Up.mean_unif_equiv (Equiv.ofBijective _ (Finite.injective_iff_bijective.1 inj)) F).symm

abbrev Trio := Fin 3 → Fin 2968 → Twin
/-- The uniform secrets of a key generation. -/
def trio (u : Trio) : Vals × Vals × Vals := (cut (21, 1301) (nth (u 0)), cut (2968, 1328) (nth (u 1)), cut (56, 112) (nth (u 2)))
theorem mean_trio (F : Vals × Vals × Vals → ℝ≥0∞) : avg (unif (Fin 1301 → Twin)) (fun u =>
    avg (unif ((Fin 2968 → Twin) × (Fin 112 → Twin))) fun x => F (cut (21, 1301) (nth u), cut (2968, 1328) (nth x.1), cut (56, 112) (nth x.2))) =
    avg (unif Trio) fun u => F (trio u) := by
  let f (x : (Fin 1301 → Twin) × (Fin 2968 → Twin) × (Fin 112 → Twin)) : Vals × Vals × Vals :=
    (cut (21, 1301) (nth x.1), cut (2968, 1328) (nth x.2.1), cut (56, 112) (nth x.2.2))
  refine (Up.mean_unif_prod fun x => F (f x)).symm.trans (mean_alike (fun x y => ?_) (fun x y => ?_) (fun x => ⟨![upTo 2968 (nth x.1),
    x.2.1, upTo 2968 (nth x.2.2)], ?_⟩) (fun u => ⟨(upTo 1301 (nth (u 0)), u 1, upTo 112 (nth (u 2))), ?_⟩) F)
  · simp only [f, Prod.fst_add, Prod.snd_add, nth_plus, cut_plus, Prod.mk_add_mk]
  · simp only [trio, Pi.add_apply, nth_plus, cut_plus, Prod.mk_add_mk]
  · simp only [f, trio, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [cut_upTo (by decide) (by decide), cut_upTo (by decide) (by decide)]
  · simp only [f, trio]
    rw [cut_upTo (by decide) (by decide), cut_upTo (by decide) (by decide)]
/-- The move of these secrets, where x moves the masks of the tie and K is the key. -/
def trioMove (x K : Vals) (u : Trio) : Trio := ![upTo 2968 x, upTo 2968 (tagMove K (element (trio u).2.1 1)),
  upTo 2968 (testMove (element (trio u).2.2 0) (combineBy (element (trio u).2.2 6) (shareBlock K)))]
theorem trio_add (x K : Vals) (u v : Trio) : trio (u + trioMove x K v) = ((trio u).1 + cut (21, 1301) x, (trio u).2.1 + tagMove K (element (trio v).2.1 1),
    (trio u).2.2 + testMove (element (trio v).2.2 0) (combineBy (element (trio v).2.2 6) (shareBlock K))) := by
  simp only [trio, trioMove, Pi.add_apply, nth_plus, cut_plus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [cut_upTo (by decide) (by decide), cut_upTo (by decide) (by decide), cut_upTo (by decide) (by decide), cut_tagMove, cut_testMove]
theorem trioMove_fix (x K : Vals) (u : Trio) : trioMove x K (u + trioMove x K u) = trioMove x K u := by
  have z (A B : Elt) (k : ℕ) (h : k ≠ 1 ∧ k ≠ 2) : element (testMove A B) k = 0 := by rw [element_testMove, if_neg h.1, if_neg h.2]
  rw [trioMove, trio_add]
  simp only [element_add, element_tagMove, z _ _ 0 (by decide), z _ _ 6 (by decide), add_zero]
  rw [trioMove]
end MoulinHelped.Adaptive.Link
