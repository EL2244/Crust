import Gyre.Async.Proof.Model.WholeK

set_option linter.unusedSectionVars false

namespace Gyre.Async.Whole

open Gyre.Async.Hiding Gyre.Async.Opening

variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]

def ncols (f L : ℕ) : ℕ := (L + f) / (f + 1)

def entry (f j : ℕ) (xs : List A) (z : ℕ → ℕ → ℕ → A) (q g : ℕ) : A :=
  xs.getD (q * (f + 1) + g) 0 + if g = 0 then 0 else ((List.range' 1 f).map fun i => (j : A) ^ i * z q g i).sum

variable (c : Ctx K A P) (s : Sid P A) (ys : List Shape) (st : Step) {C : List ℕ} {L : ℕ} {V V' : ℕ → List A}

theorem mulCols_entry (j : ℕ) (xs : List A) (x : Wire → A) :
    c.mulCols s ys st j xs x = (List.range (ncols s.f xs.length)).map fun q => (List.range (s.f + 1)).map fun g =>
      entry s.f j xs (fun q g i => x (c.circ.zero s ys st q g i)) q g := mulCols_eq c s ys st j xs x

theorem mulCols_length (j : ℕ) (xs : List A) (x : Wire → A) :
    ∀ col ∈ c.mulCols s ys st j xs x, col.length = s.f + 1 := fun col h => by
  rw [mulCols_entry] at h
  obtain ⟨q, -, rfl⟩ := List.mem_map.1 h
  simp

def ZerosMoved (C : List ℕ) (L j : ℕ) (δ : ℕ → ℕ → ℕ → A) (x x' : Wire → A) : Prop :=
  ∀ q g i, q < ncols s.f L → 1 ≤ g → g ≤ s.f → 1 ≤ i → i ≤ s.f →
    x' (c.circ.zero s ys st q g i) = x (c.circ.zero s ys st q g i) + lag c.I C j • δ q g i

variable {c s ys st} in
theorem ZerosMoved.entry_eq {j : ℕ} {δ : ℕ → ℕ → ℕ → A} {x x' : Wire → A} (h : ZerosMoved c s ys st C L j δ x x')
    (xs xs' : List A) {q g : ℕ} (hq : q < ncols s.f L) (hg : g ≤ s.f) :
    entry s.f j xs' (fun q g i => x' (c.circ.zero s ys st q g i)) q g =
      entry s.f j xs (fun q g i => x (c.circ.zero s ys st q g i)) q g +
        (entry s.f j xs' (fun q g i => lag c.I C j • δ q g i) q g - xs.getD (q * (s.f + 1) + g) 0) := by
  unfold entry
  split_ifs with h0
  · ring
  · rw [List.map_congr_left (g := fun i => (j : A) ^ i * x (c.circ.zero s ys st q g i) +
      (j : A) ^ i * (lag c.I C j • δ q g i)) fun i hi => by
        have := List.mem_range'_1.1 hi
        simp only [h q g i hq (by omega) hg (by omega) (by omega), mul_add], List.sum_map_add]
    ring

theorem zeros_move (hC : Positions c.I.N C) (hf : C.length = s.f) (hN : 2 * s.f ≤ c.I.N) (hV : Lists K s.f C L V V')
    (M : Submodule K A) (hM : ∀ j m, (V j).getD m 0 ∈ M ∧ (V' j).getD m 0 ∈ M) :
    ∃ δ : ℕ → ℕ → ℕ → A, (∀ q g i, δ q g i ∈ M) ∧ ∀ (j : ℕ) (x x' : Wire → A), ZerosMoved c s ys st C L j δ x x' → ∀ k ∈ C,
      (c.mulCols s ys st j (V' j) x').map (fun col => evalCol col k) =
        (c.mulCols s ys st j (V j) x).map fun col => evalCol col k := by
  choose Z hZM hZp hZC hZ using fun q => zeros_shift_in c.I hC hf hN M
    (fun g j => (V' j).getD (q * (s.f + 1) + g) 0 - (V j).getD (q * (s.f + 1) + g) 0)
    (fun g j => sub_mem (hM j _).2 (hM j _).1)
    (fun g => (hV.poly' _).sub (hV.poly _)) (fun g => by simp only [hV.zero, sub_self])
    (fun g c' hc' => by simp only [hV.atC c' hc', sub_self])
  refine ⟨fun q g i => Z q g i 0, fun q g i => hZM q g i 0, fun j x x' hx k hk => ?_⟩
  simp only [mulCols_entry, hV.len, hV.len', List.map_map, Function.comp_def, evalCol_range]
  refine List.map_congr_left fun q hq => ?_
  have hq := List.mem_range.1 hq
  rw [Finset.sum_congr rfl fun g hg => by
    rw [hx.entry_eq (V j) (V' j) hq (by have := Finset.mem_range.1 hg; omega), mul_add], Finset.sum_add_distrib,
    add_eq_left]
  have e := colSum (K := K) s.f k j (fun g => (V' j).getD (q * (s.f + 1) + g) 0 - (V j).getD (q * (s.f + 1) + g) 0)
    fun g i => Z q g i j
  rw [hZ q k hk j] at e
  refine Eq.trans (Finset.sum_congr rfl fun g _ => ?_) e
  simp only [entry, ← eq_lag c.I hC hf (hZp q g _) (hZC q g _) j]
  ring

theorem tsOf_entry (w : ℕ → A) (j : ℕ) (xs : List A) (x : Wire → A) :
    tsOf s.f w (c.mulCols s ys st j xs x) (c.mulMasks s ys st j x) = (List.range (s.f + 1)).map fun g =>
      x (c.circ.mu s ys st j g) + ∑ q ∈ Finset.range (ncols s.f xs.length),
        w q * entry s.f j xs (fun q g i => x (c.circ.zero s ys st q g i)) q g := by
  refine List.map_congr_left fun g hg => ?_
  have hg := List.mem_range.1 hg
  rw [weighted_eq, mulCols_entry]
  congr 1
  · simp [Ctx.mulMasks, List.getD_eq_getElem?_getD, hg]
  · simp only [List.length_map, List.length_range]
    refine Finset.sum_congr rfl fun q hq => ?_
    simp [List.getD_eq_getElem?_getD, hg, Finset.mem_range.1 hq]

theorem masks_move (hC : Positions c.I.N C) (hV : Lists K s.f C L V V') (δ : ℕ → ℕ → ℕ → A) (w : ℕ → A) {j : ℕ}
    (hj : j ∉ C) (hjN : j ≤ c.I.N) (M M' : Submodule K A) (hM : ∀ m, (V j).getD m 0 ∈ M ∧ (V' j).getD m 0 ∈ M)
    (hδ : ∀ q g i, δ q g i ∈ M) (hw : ∀ q, ∀ v ∈ M, w q * v ∈ M') :
    ∃ μ : ℕ → A, (∀ g, μ g ∈ M') ∧ ∀ x x' : Wire → A, ZerosMoved c s ys st C L j δ x x' →
      (∀ g ≤ s.f, x' (c.circ.mu s ys st j g) = x (c.circ.mu s ys st j g) + lag c.I C j • μ g) →
      tsOf s.f w (c.mulCols s ys st j (V' j) x') (c.mulMasks s ys st j x') =
        tsOf s.f w (c.mulCols s ys st j (V j) x) (c.mulMasks s ys st j x) := by
  have he : ∀ q g, entry s.f j (V' j) (fun q g i => lag c.I C j • δ q g i) q g ∈ M := fun q g => by
    refine add_mem (hM _).2 ?_
    split_ifs
    · exact zero_mem _
    · refine list_sum_mem fun a ha => ?_
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 ha
      rw [natPow_mul (K := K)]
      exact M.smul_mem _ (M.smul_mem _ (hδ ..))
  choose μ' hμ' using fun g => lag_onto (V := M') c.I hC hj hjN ⟨-∑ q ∈ Finset.range (ncols s.f L),
    w q * (entry s.f j (V' j) (fun q g i => lag c.I C j • δ q g i) q g - (V j).getD (q * (s.f + 1) + g) 0),
      neg_mem (sum_mem fun q _ => hw q _ (sub_mem (he q g) (hM _).1))⟩
  have hμ := fun g => congrArg Subtype.val (hμ' g)
  simp only [SetLike.val_smul] at hμ
  refine ⟨fun g => μ' g, fun g => (μ' g).2, fun x x' hz hm => ?_⟩
  rw [tsOf_entry, tsOf_entry, hV.len, hV.len']
  refine List.map_congr_left fun g hg => ?_
  have hg : g ≤ s.f := by have := List.mem_range.1 hg; omega
  rw [Finset.sum_congr rfl fun q hq => by
    rw [hz.entry_eq (V j) (V' j) (Finset.mem_range.1 hq) hg, mul_add], Finset.sum_add_distrib, hm g hg, hμ g]
  ring

theorem vec_eq (w : ℕ → A) {j k : ℕ} {xs xs' : List A} {x x' : Wire → A}
    (hk : (c.mulCols s ys st j xs' x').map (fun col => evalCol col k) =
      (c.mulCols s ys st j xs x).map fun col => evalCol col k)
    (ht : tsOf s.f w (c.mulCols s ys st j xs' x') (c.mulMasks s ys st j x') =
      tsOf s.f w (c.mulCols s ys st j xs x) (c.mulMasks s ys st j x)) :
    Ctx.vecFor (c.mulCols s ys st j xs' x') (c.mulMasks s ys st j x') k =
      Ctx.vecFor (c.mulCols s ys st j xs x) (c.mulMasks s ys st j x) k := by
  unfold Ctx.vecFor
  rw [lastEntry_eq k w _ (mulCols_length c s ys st j xs' x') (c.mulMasks s ys st j x') (by simp [Ctx.mulMasks]),
    lastEntry_eq k w _ (mulCols_length c s ys st j xs x) (c.mulMasks s ys st j x) (by simp [Ctx.mulMasks]), hk, ht]

theorem vec_getD (j k : ℕ) (xs ms : List A) (x : Wire → A) {q : ℕ} (hq : q < ncols s.f xs.length) :
    (Ctx.vecFor (c.mulCols s ys st j xs x) ms k).getD q 0 = ∑ g ∈ Finset.range (s.f + 1),
      (k : A) ^ g * entry s.f j xs (fun q g i => x (c.circ.zero s ys st q g i)) q g := by
  rw [← evalCol_range, Ctx.vecFor, mulCols_entry, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simpa using hq)]
  simp [hq]

theorem vec_isPoly {X : ℕ → Wire → A} (hX : IsPoly K s.f X) (hl : ∀ j, (V j).length = L)
    (hp : ∀ m, IsPoly K (2 * s.f) fun j => (V j).getD m 0) (ms : ℕ → List A) (k : ℕ) {q : ℕ} (hq : q < ncols s.f L) :
    IsPoly K (2 * s.f) fun j => (Ctx.vecFor (c.mulCols s ys st j (V j) (X j)) (ms j) k).getD q 0 := by
  simp only [fun j => vec_getD c s ys st j k (V j) (ms j) (X j) (q := q) (by rw [hl]; exact hq)]
  refine isPoly_finset_sum _ (fun g j => (k : A) ^ g * entry s.f j (V j)
    (fun q g i => X j (c.circ.zero s ys st q g i)) q g) fun g _ => isPoly_mulLeft _ ((hp _).add ?_)
  refine isPoly_ite _ (isPoly_zero _) (isPoly_list_sum _ (fun i j => (j : A) ^ i * X j (c.circ.zero s ys st q g i))
    fun i hi => ?_)
  have := List.mem_range'_1.1 hi
  exact (isPoly_positionPow_mul (isPoly_apply hX _) i).mono (by omega)

theorem king_eq {X X' : ℕ → Wire → A} (hX : IsPoly K s.f X) (hX' : IsPoly K s.f X') (hXC : ∀ c' ∈ C, X' c' = X c')
    (hV : Lists K s.f C L V V') {js : List ℕ} (hjs : Positions c.I.N js) (hlen : js.length = 2 * s.f + 1)
    (ms ms' : ℕ → List A) (m : ℕ → A) (k : ℕ) {q : ℕ} (hq : q < ncols s.f L) :
    c.I.interp js (fun h => if h ∈ C then m h else
        (Ctx.vecFor (c.mulCols s ys st h (V' h) (X' h)) (ms' h) k).getD q 0) 0 =
      c.I.interp js (fun h => if h ∈ C then m h else
        (Ctx.vecFor (c.mulCols s ys st h (V h) (X h)) (ms h) k).getD q 0) 0 := by
  refine interp_outside c.I hjs.nodup hjs.le hlen (vec_isPoly c s ys st hX hV.len hV.poly ms k hq)
    (vec_isPoly c s ys st hX' hV.len' hV.poly' ms' k hq) ?_ (fun c' hc' => ?_) m
  · rw [vec_getD _ _ _ _ _ _ _ _ _ (by rw [hV.len']; exact hq), vec_getD _ _ _ _ _ _ _ _ _ (by rw [hV.len]; exact hq),
      hV.zero]
    refine Finset.sum_congr rfl fun g _ => ?_
    have e : ∀ z : ℕ → A, ((List.range' 1 s.f).map fun i => ((0 : ℕ) : A) ^ i * z i).sum = 0 := fun z =>
      List.sum_eq_zero fun a ha => by
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
        have := List.mem_range'_1.1 hi
        rw [Nat.cast_zero, zero_pow (by omega), zero_mul]
    simp only [entry, e]
  · rw [vec_getD _ _ _ _ _ _ _ _ _ (by rw [hV.len']; exact hq), vec_getD _ _ _ _ _ _ _ _ _ (by rw [hV.len]; exact hq),
      hV.atC c' hc', hXC c' hc']

end Gyre.Async.Whole
