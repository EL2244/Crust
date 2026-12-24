import Aggregate.Outer.Proof.Fold.Few
import Aggregate.Outer.Proof.Fold.Fold
import Aggregate.Outer.Proof.Fold.Near
import Aggregate.Outer.Proof.Opening.Frame
import Aggregate.Outer.Proof.Opening.Weights
import Aggregate.Outer.Proof.Opening.Word
open Compressed

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop

variable {E : Type} [Field E] [Fintype E] [CharP E 2] {nz n : ℕ} {κ : ℚ} {l : Lv} {cm : ℕ → E}
  {om0 : (ℕ → E) → E} {f : ℕ → ℕ → E}

namespace OpFold

theorem lines_le {q : ℕ} (hok : l.Ok q nz n κ) : ∀ x ∈ l.lines q nz n, x ≤ κ :=
  hok.2.2.2.2.2.2.2.2.2

theorem fold_line_le {q : ℕ} (hok : l.Ok q nz n κ) {c : ℕ} (hc : c < l.k) :
    ((((2 * q + 3 * q / 2 + l.L : ℕ) : ℚ) / (q : ℚ) ^ 2 +
      if c = 0 then 0 else pointsLine q (l.rows n) (l.deg n) l.L nz (c - 1)) * pass (powG 4)) ≤ κ :=
  lines_le hok _ (List.mem_append_right _ (List.mem_map_of_mem (List.mem_range.2 hc)))

theorem merge_line_le {q : ℕ} (hok : l.Ok q nz n κ) : 1 / (q : ℚ) * pass (powG 1) ≤ κ := by
  have h := lines_le hok (pass (powG 1) / q) (by simp [Lv.lines])
  rw [one_div_mul_eq_div]
  exact h

theorem bigK_lt {q : ℕ} (hok : l.Ok q nz n κ) : bigK q (l.rows n) < 3 * q / 2 :=
  hok.2.2.2.2.2.2.2.2.1

theorem thr_ge (c : ℕ) : l.A - 1 ≤ l.thr c := by unfold Lv.thr; omega

theorem thr_succ {c : ℕ} (hc : c + 1 ≤ l.k) : l.thr c = l.thr (c + 1) + 1 := by
  unfold Lv.thr; omega

theorem pointsLine_nonneg {q N D L nz c : ℕ} (hK : bigK q N < 3 * q / 2) :
    0 ≤ pointsLine q N D L nz c := by
  unfold pointsLine eD eN
  have h1 : (1 : ℚ) ≤ ((3 * q / 2 : ℕ) : ℚ) := by exact_mod_cast (show 1 ≤ 3 * q / 2 by omega)
  have h2 : ((bigK q N : ℕ) : ℚ) < ((3 * q / 2 : ℕ) : ℚ) := by exact_mod_cast hK
  have hr : 0 ≤ rho q D (2 ^ c) := by unfold rho; positivity
  apply add_nonneg
  · apply div_nonneg (by positivity)
    exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  · positivity

omit [CharP E 2] in
theorem chance_pairs_of_subset {U V : Set (E × E)} (h : U ⊆ V) {a : ℕ} (hV : V.ncard ≤ a) :
    chance U ≤ (a : ℚ) / (Fintype.card E : ℚ) ^ 2 := by
  unfold chance
  rw [Fintype.card_prod]
  push_cast
  rw [← sq]
  have hq : (0 : ℚ) ≤ (Fintype.card E : ℚ) ^ 2 := by positivity
  apply div_le_div_of_nonneg_right _ hq
  exact_mod_cast (Set.ncard_le_ncard h (Set.toFinite V)).trans hV

end OpFold

open Aggregate.Iop.OpFold

theorem round_points (hnz : 2 ≤ nz) (hok : l.Ok (Fintype.card E) nz n κ)
    (hcm : Set.InjOn cm (Set.Iio (2 ^ 27))) (c : ℕ) (cf : List (E × E)) :
    chance {pt : Fin nz → E × E | ¬ GoodAt cm n l f c cf pt} ≤
      pointsLine (Fintype.card E) (l.rows n) (l.deg n) l.L nz c := by
  have hinj := pts_injective (cm := cm) hok hcm
  have hfew := fold_few E (l.rows n) (cols c) (l.deg n) (l.thr (c + 1)) nz l.L
    (3 * Fintype.card E / 2) (pts cm (l.rows n)) (word cm f (l.rows n) l.k (c + 1) cf) hinj
    (fun α => list_le hok hcm (le_trans (thr_ge (c + 1)) (Nat.le_succ _)) _) (bigK_lt hok)
  have hnear := fold_near E (l.rows n) (cols c) (l.deg n) (l.thr (c + 1)) nz l.L
    (pts cm (l.rows n)) (word cm f (l.rows n) l.k (c + 1) cf) (list_le hok hcm (thr_ge _) _) hnz
  have e1 : eD (Fintype.card E) (l.rows n) (l.deg n) (cols c) l.L nz (3 * Fintype.card E / 2) =
      eD (Fintype.card E) (l.rows n) (l.deg n) (2 ^ c) l.L nz (3 * Fintype.card E / 2) := by
    rw [cols_eq]
  have e2 : eN (Fintype.card E) (l.deg n) (cols c) l.L nz =
      eN (Fintype.card E) (l.deg n) (2 ^ c) l.L nz := by
    rw [cols_eq]
  rw [e1] at hfew
  rw [e2] at hnear
  calc chance {pt : Fin nz → E × E | ¬ GoodAt cm n l f c cf pt}
      ≤ chance ({pt : Fin nz → E × E | FewEvent (pts cm (l.rows n)) (l.deg n) (l.thr (c + 1))
          (word cm f (l.rows n) l.k (c + 1) cf) (3 * Fintype.card E / 2) pt} ∪
        {pt | NearEvent (pts cm (l.rows n)) (l.deg n) (l.thr (c + 1))
          (word cm f (l.rows n) l.k (c + 1) cf) pt}) := by
        apply chance_mono
        intro pt hpt
        simp only [Set.mem_setOf_eq, GoodAt, Good, not_and_or, not_not] at hpt
        exact hpt
    _ ≤ _ := (chance_union_le _ _).trans (add_le_add hfew hnear)

theorem round_fold (hA : Affine om0) (hok : l.Ok (Fintype.card E) nz n κ)
    (hcm : Set.InjOn cm (Set.Iio (2 ^ 27))) {c : ℕ} (hc : c + 1 ≤ l.k) {st : St E nz}
    (hF : InvF cm om0 n l f c st) (m : E × E × E × E) :
    chance {d : E × E | d.1 ≠ 1 ∧ ∃ next, ¬ InvM cm om0 n l f c (st.fold c m d.1 d.2 next)} ≤
      ((2 * Fintype.card E + 3 * Fintype.card E / 2 + l.L : ℕ) : ℚ) / (Fintype.card E : ℚ) ^ 2 := by
  obtain ⟨hcf, hgood, hdist, hnear⟩ := hF
  have hfold := fold_fold E (l.rows n) (cols c) (l.deg n) (l.thr (c + 1)) nz l.L
    (3 * Fintype.card E / 2) (pts cm (l.rows n)) (word cm f (l.rows n) l.k (c + 1) st.cf) st.pt
    (fun s => (st.hv s).1) (fun s => (st.hv s).2) (runW om0 n (c + 1) st) st.claim m.1 m.2.1
    m.2.2.1 m.2.2.2 (list_le hok hcm (thr_ge _) _) hgood hdist hnear
  apply chance_pairs_of_subset _ hfold
  rintro ⟨r, β⟩ ⟨hr, next, hnot⟩
  refine ⟨hr, ?_⟩
  simp only [InvM, not_and_or, not_forall, not_or, not_not, exists_prop] at hnot
  rcases hnot with hbad | ⟨P, hP, hval, hV⟩
  · exact absurd (fun d hd => by
      rcases List.mem_cons.1 hd with rfl | hd
      · exact hr
      · exact hcf d hd) hbad
  refine ⟨P, ?_, ?_, ?_⟩
  · have hw := word_fold (cm := cm) (f := f) (N := l.rows n) hc st.cf r β
    simp only [listAt, St.fold] at hP
    rw [hw, thr_succ hc] at hP
    exact hP
  · have hw := runW_fold hA n c st m r β next
    rw [hw] at hval
    simpa [St.fold] using hval
  · intro s
    by_contra hs
    exact hV ⟨s, hs⟩

theorem round_merge {c : ℕ} {st : St E nz} (hM : InvM cm om0 n l f (c + 1) st)
    (hg : GoodAt cm n l f c st.cf st.pt) (hd : Distinct st.pt) (hv : Fin nz → E × E) :
    chance {η : Fin nz → E | ¬ InvF cm om0 n l f c (St.merge { st with hv := hv } η)} ≤
      1 / (Fintype.card E : ℚ) := by
  have hcf := hM.1
  by_cases hex : ∃ W ∈ listAt cm n l f (c + 1) st.cf,
      Near (T := cols c) st.pt (fun s => (hv s).1) (fun s => (hv s).2) W
  · obtain ⟨W, hW, hWn⟩ := hex
    have huniq : ∀ W' ∈ listAt cm n l f (c + 1) st.cf,
        Near (T := cols c) st.pt (fun s => (hv s).1) (fun s => (hv s).2) W' → W' = W := by
      intro W' hW' hW'n
      by_contra hne
      exact hg.2 ⟨fun s => (hv s).1, fun s => (hv s).2, W', hW', W, hW, hne, hW'n, hWn⟩
    have hgap := chance_affine (m := nz) (value (runW om0 n (c + 1) st) W - st.claim)
      (fun s => sumAt (st.old s) W - st.V s) (by
        rcases hM.2 W hW with h | ⟨s, hs⟩
        · exact Or.inl (sub_ne_zero.2 h)
        · exact Or.inr ⟨s, sub_ne_zero.2 hs⟩)
    refine le_trans (chance_mono ?_) hgap
    intro η hη
    simp only [Set.mem_setOf_eq] at hη ⊢
    simp only [InvF, not_and_or, not_forall, not_not, exists_prop] at hη
    rcases hη with h | h | h | ⟨W', hW', hW'n, hval⟩
    · exact absurd hcf h
    · exact absurd hg h
    · exact absurd hd h
    · have hWW := huniq W' hW' hW'n
      subst hWW
      rw [value_merge] at hval
      simp only [St.merge] at hval
      have : value (runW om0 n (c + 1) st) W' - st.claim +
          ∑ s, η s * (sumAt (st.old s) W' - st.V s) =
          (value (runW om0 n (c + 1) st) W' + ∑ s, η s * sumAt (st.old s) W') -
            (st.claim + ∑ s, η s * st.V s) := by
        simp only [mul_sub, Finset.sum_sub_distrib]; ring
      rw [this]
      exact sub_eq_zero.2 hval
  · push_neg at hex
    refine le_trans (chance_mono (B := ∅) ?_) (by rw [chance_empty]; positivity)
    intro η hη
    simp only [Set.mem_setOf_eq, InvF, not_and_or, not_forall, not_not, exists_prop] at hη
    rcases hη with h | h | h | ⟨W', hW', hW'n, -⟩
    · exact absurd hcf h
    · exact absurd hg h
    · exact absurd hd h
    · exact hex W' hW' hW'n

theorem folds_doomed (hnz : 2 ≤ nz) (hA : Affine om0) (hok : l.Ok (Fintype.card E) nz n κ)
    (hcm : Set.InjOn cm (Set.Iio (2 ^ 27))) :
    ∀ (c : ℕ) (st : St E nz), c + 1 ≤ l.k → InvF cm om0 n l f c st →
      Doomed (ENNReal.ofReal κ) (fun s => ¬ InvM cm om0 n l f 0 s) (folds c st) := by
  intro c
  induction c with
  | zero =>
    intro st hc hF
    simp only [folds]
    intro m
    refine doomed_ground_of powG_small.2.2
      {d : E × E | d.1 ≠ 1 ∧ ∃ next, ¬ InvM cm om0 n l f 0 (st.fold 0 m d.1 d.2 next)}
      (round_fold hA hok hcm hc hF m) ?_ ?_
    · have := fold_line_le (q := Fintype.card E) hok (c := 0) (by omega)
      simpa using this
    · intro d hd
      rw [doomed_check]
      intro hr
      simp only [doomed_ret, not_not]
      by_contra hnot
      exact hd ⟨hr, st.pt, hnot⟩
  | succ c ih =>
    intro st hc hF
    simp only [folds]
    intro m
    let U : Set (E × E) :=
      {d | d.1 ≠ 1 ∧ ∃ next, ¬ InvM cm om0 n l f (c + 1) (st.fold (c + 1) m d.1 d.2 next)}
    let V : E × E → Set (Fin nz → E × E) := fun d => {pt | ¬ GoodAt cm n l f c (d :: st.cf) pt}
    have hU : chance U ≤ _ := round_fold hA hok hcm hc hF m
    have hB := chance_fst_or_snd_le U V hU
      (pointsLine_nonneg (bigK_lt hok))
      (fun d _ => round_points (f := f) hnz hok hcm c (d :: st.cf))
    refine doomed_ground_of powG_small.2.2 {d | d.1 ∈ U ∨ d.2 ∈ V d.1} hB ?_ ?_
    · have := fold_line_le (q := Fintype.card E) hok (c := c + 1) (by omega)
      simpa using this
    · rintro ⟨⟨r, β⟩, next⟩ hd
      simp only [Set.mem_setOf_eq, not_or, U, V, not_and, not_exists, not_not] at hd
      obtain ⟨hdU, hdV⟩ := hd
      rw [doomed_check]
      rintro ⟨hr, hnext⟩
      intro hv
      refine doomed_ground_of powG_small.1 _ (round_merge (hdU hr next) hdV hnext hv)
        (merge_line_le hok) ?_
      intro η hη
      simp only [Set.mem_setOf_eq, not_not] at hη
      exact ih _ (by omega) hη

end Aggregate.Iop
