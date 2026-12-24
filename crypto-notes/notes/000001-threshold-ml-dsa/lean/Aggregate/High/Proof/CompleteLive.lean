import Aggregate.Flat.Proof.Hashed.Live3Open
import Aggregate.High.Proof.OuterList
import Aggregate.Honest.Proof.Prover
import Aggregate.More.Witness
open Aggregate.Iop Aggregate.Iop.Inner.Open Aggregate.Iop.Keccak Aggregate.Registered

/-! # The rounds near category 3, run by run -/

noncomputable section
namespace Aggregate.High
open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.Front Aggregate.Iop.Inner Aggregate.Iop.Inner.Open Aggregate.Iop.Inner.Open.Live
open Aggregate.Hashed Aggregate.Honest Aggregate.More
open Aggregate.Flat3 (SurvQ andThen sq_send sq_after bind_sv δQ δQ_le levelRows levelRows_length row_levelRows row_flat)
open Aggregate.Iop.Fields (K E4 cm)

/-- The grinding values of the Keccak layers, and of all runs up to the rows of the second tree. -/
def keccakGrinds (ly : Layout) : List ℕ :=
  let lower := ((List.range (9 + ly.fv)).map fun k => powG (if k < 9 then 3 else 2)) ++ [powG 5]
  powG (13 + ly.fv) :: (((List.range (9 + ly.fv)).map fun k => powG (Top.deg ly k)) ++ [powG 5]) ++ lower ++ lower ++
    lower ++ lower ++ lower ++ (List.range (6 + ly.lf)).map fun _ => powG 2
@[inherit_doc keccakGrinds]
def grinds (y : More.Pinned) : List ℕ := 0 :: keccakGrinds y.ly ++ List.replicate (y.ly.m + y.plan.k₀ + 3) 0 ++
  y.plan.g₀ :: List.replicate y.plan.k₁ 0 ++ [y.plan.g₁]

theorem keccak_sv {E : Type} [Field E] [Fintype E] [CharP E 2] {ly : Layout} (h : Fits ly) (β) {W : ℕ → K}
    (hW : Item5 β ly W) : SurvBy (fun o => Slices β ly.mu W o.1 o.2) ((keccakGrinds ly).map Iop.pass) (step3 (E := E) ly) := by
  have low := fun i => keeps_lower (E := E) (ly := ly) (wordsIn ly β W) i
  have six := (((((keeps_top (E := E) h (wordsIn ly β W)).bind (low 4)).bind (low 3)).bind (low 2)).bind (low 1)).bind
    (low 0) ((item5_iff h β W).1 hW)
  refine cast (congrArg (SurvBy _ · _) ?_) (sv_bind (fun f hf => keeps_lincheck h β W f hf.1 hf.2)
    (sv_and (always_layers [4, 3, 2, 1, 0] always_top) six))
  simp [keccakGrinds, Function.comp_def]

variable (X : System K E4)
theorem rows_sv (W : ℕ → K) (τ : ℕ → E4) : ∀ (k : ℕ) (st : E4 × (ℕ → E4)), st.1 = X.sys.rowSum W τ 0 k st.2 →
    SurvBy (fun st' => st'.1 = X.sys.rowSum W τ 0 0 st'.2) (List.replicate k δQ) (rows τ k st)
  | 0, st, h => sv_ret h
  | k + 1, st, h => by
    have h2 : (2 : E4) = 0 := CharTwo.two_eq_zero
    have hT := isPoly_rowSum X.sys W τ 0 k st.2
    have hs := rowSum_succ X.sys W τ 0 k st.2
    unfold rows
    split_ifs at hT hs ⊢ with hk
    · obtain ⟨a, ha⟩ := hT.coeffs
      simp only [Finset.sum_range_succ, Finset.sum_range_zero] at ha
      refine sv_send (a 1 + a 2, a 2) (sv_draw (by norm_num) fun r => rows_sv W τ k _ ?_)
      simp only [h, hs, ha]
      linear_combination (τ k * a 0 + τ k * (a 1 + a 2) + r * a 2) * h2
    · obtain ⟨a, ha⟩ := hT.coeffs
      simp only [Finset.sum_range_succ, Finset.sum_range_zero] at ha
      refine sv_send (a 0, a 2, a 3) (sv_draw (by norm_num) fun r => rows_sv W τ k _ ?_)
      simp only [h, hs, ha]
      linear_combination (r * (a 0 + a 2 + a 3)) * h2

theorem rest_sv (hS : Lay X.sys) (h3 : 3 ≤ X.ly.sl) {W : ℕ → K} (hW : X.sys.Items1to4 W) {bits sample : Linear E4}
    (hb : ¬ Off X W bits) (hs : ¬ Off X W sample) (ab : AffOn (Set.Iio X.ly.mu) bits.2)
    (as : AffOn (Set.Iio X.ly.mu) sample.2) (τ : ℕ → E4) : SurvBy (fun c => AffOn (Set.Iio X.ly.mu) c.2 ∧ ¬ Off X W c)
      (List.replicate X.ly.m δQ ++ [δQ]) (rest X bits sample τ) := by
  refine sv_bind (fun st hst => ?_) (rows_sv X W τ _ _
    ((rowSum_top X.sys W τ 0 τ).trans (rowTotal_zero X.sys hW.1 _ _)).symm)
  refine sv_send (X.sys.ext W 0 st.2, X.sys.ext W 1 st.2, X.sys.ext W 2 st.2)
    (sv_check (by rw [hst, rowSum_zero, lam_eq]) (sv_draw (by norm_num) fun d => sv_ret ⟨?_, not_not.2 ?_⟩))
  · exact ((ab.add (((aff_tabLam X.sys hS _ _ _).logical hS.2.2.2.2.2.1).const_mul _)).add
      (((aff_stWeight' X hS h3 _).logical hS.2.2.2.2.2.1).const_mul _)).add (as.const_mul _)
  have e3 : X.sys.ext W 3 st.2 = 0 := sum_eq_zero fun x hx => by rw [hW.2.1 x (mem_range.1 hx), zero_mul]
  have r := row_gap X.sys hS W st.2 (pt0 d.1) 0 (X.sys.ext W 0 st.2, X.sys.ext W 1 st.2, X.sys.ext W 2 st.2)
  rw [sum_eq_zero fun j _ => by
    rw [lam_eq, show X.sys.gaps W st.2 (X.sys.ext W 0 st.2, X.sys.ext W 1 st.2, X.sys.ext W 2 st.2) j = 0 by
      fin_cases j
      exacts [CharTwo.add_self_eq_zero _, CharTwo.add_self_eq_zero _, CharTwo.add_self_eq_zero _,
        by simpa [Sys.gaps] using e3], mul_zero]] at r
  have t := st_gap' X hS h3 W d.2.1
  rw [stPoly, sum_eq_zero fun j hj => by
    rw [sum_eq_zero fun i hi => by
      rw [(stGap_eq_zero X.sys).2 (hW.2.2 _ (lt_block X h3 (mem_range.1 hj) (mem_range.1 hi))), mul_zero], mul_zero]] at t
  have hb' : X.sys.valueOf W bits.2 = bits.1 := not_not.1 hb
  have hs' : X.sys.valueOf W sample.2 = sample.1 := not_not.1 hs
  dsimp only
  rw [CharTwo.add_eq_zero.1 r, CharTwo.add_eq_zero.1 t, ← hb', ← hs']
  simp only [Sys.valueOf, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, show X.sys.ly = X.ly from rfl]

variable {X} {y : More.Pinned}
theorem front_sv (hX : Fit X y.plan y.cols) {W : ℕ → K} (hW : X.sys.Witness W) :
    SurvBy (fun c => AffOn (Set.Iio X.ly.mu) c.2 ∧ ¬ Off X W c)
      (δQ :: ((keccakGrinds X.ly).map Iop.pass ++ δQ :: (List.replicate X.ly.m δQ ++ [δQ]))) (front X) :=
  have : CharP E3 2 := charP_of_injective_algebraMap (algebraMap K E3).injective 2
  sv_draw (by norm_num) fun z => sv_send (X.sys.valueOf W (eqPt X.ly.mu (powers z))) (sv_bind
    (fun _ ho => sv_draw (by norm_num) fun _ => rest_sv X (lay_of_ok hX.ok) hX.three hW.2.1
      (not_not.2 (limbs_true _ limbBasis ho _)) (not_not.2 rfl) (aff_limbs _ limbBasis _ _ _) (AffOn.eqPt_right _ _) _)
    (keccak_sv hX.fits _ hW.2.2))

/-- The last part, for coins that let the first element of a row be solved for. -/
def ending (y : More.Pinned) (a : Last y) : Iop (ℕ → E4) Unit := if eqv y.plan.k₁ a.coins 0 ≠ 0 then finish y a else .done none

theorem opening_sq {κ : ℚ} (hP : y.plan.Ok (2 ^ 256) κ) (q : 0 < y.plan.c₀.queries ∧ 0 < y.plan.c₁.queries)
    {c : Linear E4} (hw : AffOn (Set.Iio (y.plan.c₀.n + y.plan.k₀)) c.2) {T : ℕ → E4} (hT : Sized (y.plan.c₀.n + y.plan.k₀) T)
    (hc : c.1 = Open.val (y.plan.c₀.n + y.plan.k₀) c.2 T) {rw : ℕ → ℕ → List Word}
    (hW : ∀ pt, ∀ x < y.plan.c₀.N, Open.ext y.plan.k₀ (fun j => if j < y.cols then Flat3.whole.row 0 (rw 0 x) j else 0)
      (drop y.plan.c₀.n pt) = enc y.plan.c₀.n (foldAll y.plan.c₀.n y.plan.k₀ pt T) (Open.pts E4 cm x)) :
    SurvQ (trees y) (fun _ => True) (andThen (upTo y c) (ending y)) rw (List.replicate y.plan.k₀ δQ ++ ([δQ] ++
      ([Iop.pass y.plan.g₀] ++ (List.replicate y.plan.k₁ δQ ++ ([Iop.pass y.plan.g₁] ++ List.replicate y.plan.c₁.n δQ))))) := by
  obtain ⟨c0, c1, hn, -, -, b0, b1, -⟩ := hP
  simp only [upTo, andThen_after', andThen]
  rw [hc, ← val_mix hw 0]
  refine sq_after (fun o ho => ?_) (bind_sv δQ_le _ hw _ 0 T hT)
  set T₁ := foldAll y.plan.c₀.n y.plan.k₀ o.2 T
  let nw (x j : ℕ) : E4 := enc y.plan.c₁.n (fun k => T₁ (k + 2 ^ y.plan.c₁.n * j)) (Open.pts E4 cm x)
  refine ⟨levelRows y.plan.k₁ nw, fun x => levelRows_length _ _ _, fun _ => ?_⟩
  refine sq_after (R' := fun _ => True) (fun z _ => ?_) (sv_draw (x := δQ) (by norm_num) fun _ => sv_ret trivial)
  refine sq_send (Open.val y.plan.c₀.n (eqPt y.plan.c₀.n fun b => z ^ 2 ^ (y.plan.c₀.n - 1 - b)) T₁) ?_
  refine sq_after (R' := fun _ => True) (fun d _ => ?_) (sv_ground b0 fun _ => sv_ret trivial)
  refine ⟨q.1, ?_⟩
  have lt : ∀ i, (d.1 i).val < 2 ^ 32 := fun i => (d.1 i).2.trans_le (Nat.pow_le_pow_right (by norm_num) c0.2.2.2.2.2.1)
  have haff := ((aff_mix hw y.plan.c₀.n o.2).add (aff_queried (cm := cm) y.plan.c₀.n _ 1 (fun i => d.1 i) 0 d.2)).add
    ((AffOn.eqPt_right y.plan.c₀.n fun b => z ^ 2 ^ (y.plan.c₀.n - 1 - b)).const_mul d.2)
  have e := queried_true cantor_ok (s := 1) lt d.2 (T := T₁) (y := fun x => Open.ext y.plan.k₀
    (fun j => if j < y.cols then Flat3.whole.row 0 (rw 0 x) j else 0) (drop y.plan.c₀.n o.2)) fun i => hW o.2 _ (d.1 i).2
  dsimp only
  replace e : ∑ i : Fin y.plan.c₀.queries, d.2 ^ (y.plan.c₀.queries + 1 - i) * Open.ext y.plan.k₀ (fun j => if j < y.cols then
      Flat3.whole.row 0 (rw 0 (d.1 i)) j else 0) (drop y.plan.c₀.n o.2) =
    Open.val y.plan.c₀.n (queried cm y.plan.c₀.n _ 1 (fun i => d.1 i) 0 d.2).2 T₁ := e
  rw [Function.update_of_ne (by omega), ho.1, e, add_right_comm, ← val_smul, ← Open.val_add, ← Open.val_add]
  have s1 : Sized (y.plan.c₁.n + y.plan.k₁) T₁ := hn ▸ sized_foldAll _ _ _ _
  have key := bind_sv δQ_le y.plan.c₁.n haff y.plan.k₁ 0 T₁ s1
  rw [hn, val_mix haff 0] at key
  refine sq_after (fun o' ho' => ?_) key
  set T₂ := foldAll y.plan.c₁.n y.plan.k₁ o'.2 T₁
  have eT : pt0 (fun j : Fin (2 ^ y.plan.c₁.n) => T₂ j) = T₂ := funext fun u => by
    unfold pt0; split
    · rfl
    · exact (sized_foldAll _ _ _ _ u (by omega)).symm
  have haff' := aff_mix haff y.plan.c₁.n o'.2
  refine sq_send (fun j => T₂ j) (sq_after (R' := fun _ => True) (fun xs _ => ?_) (sv_ground b1 fun _ => sv_ret trivial))
  rw [ending, if_pos (show eqv y.plan.k₁ (drop y.plan.c₁.n o'.2) 0 ≠ 0 from prod_ne_zero_iff.2 fun b hb => by
    rw [if_neg (by simp)]
    exact fun e => (ho'.2.2.1 (y.plan.c₁.n + b) (by omega) (by have := mem_range.1 hb; omega)).2
      (CharTwo.add_eq_zero.1 e).symm)]
  refine ⟨q.2, ?_⟩
  have last := bind_sv δQ_le 0 haff' y.plan.c₁.n 0 T₂ (by rw [zero_add]; exact sized_foldAll _ _ _ _)
  rw [zero_add, val_mix haff' 0] at last
  rw [← List.append_nil (List.replicate _ _), ← List.append_nil (List.replicate _ _)]
  refine sq_after (R' := fun _ => True) (fun u _ => ?_) (sv_check (fun i => ?_) (sv_bind (fun p hp => ?_) (ho'.1 ▸ last)))
  · exact ⟨rfl, u, rfl, trivial⟩
  · simp only [Last.code, eT, Function.update_self]
    exact (sum_congr rfl fun j hj => by rw [row_levelRows _ _ _ (mem_range.1 hj)]).trans (enc_foldAll _ _ _ _ _).symm
  · refine sv_send (0 : E4) (sv_check ?_ (sv_ret trivial))
    simp only [eT]
    refine Eq.trans ?_ hp.1.symm
    exact (congrArg _ (ext_foldAll _ _ _).symm).trans (val_zero (fun r => c.2 (Open.mix _ (Open.mix _ r o'.2) o.2) +
      (queried cm y.plan.c₀.n _ 1 (fun i => d.1 i) 0 d.2).2 (Open.mix _ r o'.2) + d.2 * eqPt _ _ (Open.mix _ r o'.2)) _ _).symm

theorem shift {α : Type} (a : α) (m k : ℕ) (L : List α) : a :: (List.replicate m a ++ a :: (List.replicate k a ++ a :: L)) =
    List.replicate m a ++ (List.replicate k a ++ (List.replicate 3 a ++ L)) := by
  have h : ∀ n (L : List α), a :: (List.replicate n a ++ L) = List.replicate n a ++ a :: L := fun n L => by
    rw [← List.cons_append, ← List.replicate_succ, List.replicate_succ', List.append_assoc, List.singleton_append]
  rw [h, h k, h k]
  rfl

/-- **A witness passes run by run,** on the rows of its codeword. -/
theorem runs (hy : y ∈ highs) {Ms stmt} (hs : stmt.length ≤ 2 ^ y.ly.sl) {W : ℕ → K}
    (hW : (y.system 0 Ms stmt).sys.Witness W) : ∃ rw : ℕ → ℕ → List Word, (∀ x, (rw 0 x).length = y.cols) ∧
      SurvQ (trees y) (fun _ => True) (andThen (.after (front (y.system 0 Ms stmt)) (upTo y)) (ending y)) rw
        ((grinds y ++ List.replicate y.plan.c₁.n 0).map oddsQ) := by
  obtain ⟨l, b, -⟩ := highs_ok y hy
  have hX := fit l (ty := 0) (Ms := Ms) (Nat.two_pow_pos _) hs
  have z : ∀ u, y.ly.top ≤ u → W u = 0 := fun u => zero_above (ly := y.ly) (Nat.dvd_sub (by
    rw [show 64 * 2 ^ y.ly.lu = 2 ^ (y.ly.lu + 6) by ring]; exact pow_dvd_pow 2 l.1.2.2.2.2.1) hX.top.2.1) hW.1
  let a := columns y.plan.c₀.n W
  have ha : On y.plan.group (range y.cols) a := columns_on _ fun u hu => z u (by rwa [← l.2.2.2.1])
  have e : y.plan.words a = W := words_columns y.plan fun u hu => z u ((Nat.sub_le _ _).trans (by rwa [← l.2.2.1]))
  let f : Tab K := fun x c => enc y.plan.group.logMsg (a c) (cm x)
  choose wd hwd using Reader.exists_word
  refine ⟨fun _ x => (List.range y.cols).map fun c => wd (f x c), fun x => by simp, ?_⟩
  have g : (∀ g ∈ keccakGrinds y.ly, g ≠ 0) ∧ y.plan.g₀ ≠ 0 ∧ y.plan.g₁ ≠ 0 ∧ 0 < y.plan.c₀.queries ∧
    0 < y.plan.c₁.queries := (by decide +kernel : ∀ y ∈ highs, (∀ g ∈ keccakGrinds y.ly, g ≠ 0) ∧ y.plan.g₀ ≠ 0 ∧
      y.plan.g₁ ≠ 0 ∧ 0 < y.plan.c₀.queries ∧ 0 < y.plan.c₁.queries) y hy
  rw [andThen_after']
  refine cast (congrArg _ ?_) (sq_after (fun c hc => opening_sq b g.2.2.2 (hX.size ▸ hc.1)
    (T := Open.flat E4 y.plan.c₀.n y.plan.k₀ a) (fun u hu => by simp [Open.flat, not_lt.2 hu])
    ((not_not.1 hc.2).symm.trans (e ▸ value_words hX a _)) fun pt x hx => ?_) (front_sv hX hW))
  · have : (keccakGrinds y.ly).map oddsQ = (keccakGrinds y.ly).map Iop.pass :=
      List.map_congr_left fun x hx => if_neg (g.1 x hx)
    simp only [grinds, List.map_append, List.map_cons, List.map_replicate, List.map_nil, this, oddsQ, if_true, g.2.1,
      g.2.2.1, if_false, List.replicate_add, List.append_assoc, List.cons_append, List.nil_append, More.Pinned.system]
    exact congrArg (fun l => _ :: (_ ++ l)) (shift _ _ _ _)
  · refine Eq.trans ?_ ((ext_wordE (range_subset_range.2 hX.top.2.2) f x _).trans
      (row_flat (g := y.plan.group) (range_subset_range.2 hX.top.2.2) ha (fun _ _ _ _ => rfl) pt hx))
    refine congrArg (Open.ext _ · _) (funext fun j => ?_)
    simp only [wordE, mem_range]
    split_ifs with h
    · show algebraMap K E4 (Fields.word _) = _
      rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range, hwd]
    · rfl

end Aggregate.High
