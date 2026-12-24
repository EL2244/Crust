import Refine.GlazeJoined.Proof.Commit.Matrix
/-! # The stacked matrix -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Glaze.Argument (push_loop getD_map_range map_range_getD)
open ControlFlow
open Glaze.Argument (Reads many sample part Sized sample_fp_runs sample_fps_runs Rows.push reads_map)
attribute [local irreducible] Glaze.Runs
attribute [local simp] zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut
open glaze_proof.pcs

theorem each_skip {α : Type} (p : Reads (List α)) (q : ℕ → Reads (List α)) (a n i : ℕ) (h1 : ∀ j < a, q j = fun i => some ([], i)) (h2 : ∀ j, a ≤ j → q j = p) :
    each q (a + n) i = (many n p i).map fun x => (.replicate a [] ++ x.1, x.2) := by
  induction n with
  | zero =>
    show each q a i = some (.replicate a [] ++ [], i)
    clear h2
    induction a with
    | zero => rfl
    | succ a ih => rw [each]; beta_reduce; rw [ih fun j hj => h1 j (by omega), h1 a (by omega)]; simp [List.replicate_succ']
  | succ n ih =>
    rw [← add_assoc, each, ← each_const, each, each_const]
    beta_reduce
    rw [ih, h2 _ (by omega)]
    cases many n p i with
    | none => rfl
    | some x => cases h : p x.2 <;> simp [h]
/-- The columns, the lowering and the first column of polynomial j. -/
def widthOf (S : Sizes) (j : ℕ) : ℕ := if j ≤ S.rows then 1 else 4
def lowOf (S : Sizes) (j : ℕ) : ℕ := if j ≤ S.rows then 0 else S.down
def firstOf (S : Sizes) (j : ℕ) : ℕ := if j ≤ S.rows then j else 1 + S.rows + 4 * (j - (S.rows + 1))
theorem cols_old {S : Sizes} (P) (xs : List (List (List F))) (y g r) (h : g < firstOf S xs.length) :
    colOf S P ((xs ++ [y]).drop (S.rows + 1)) g r = colOf S P (xs.drop (S.rows + 1)) g r := by
  unfold firstOf at h
  split at h
  · rw [List.drop_of_length_le (by simp; omega), List.drop_of_length_le (by omega)]
  · rw [List.drop_append_of_le_length (by omega), colOf_push _ _ _ _ _ _ (by simpa using h)]
theorem cols_new {S : Sizes} (fs : S.Facts) (P) (xs : List (List (List F))) (y c r) (h : xs.length < S.rows + 1 + S.mixes) (hc : c < widthOf S xs.length)
    (hy : y.length = widthOf S xs.length - 1) : colOf S P ((xs ++ [y]).drop (S.rows + 1)) (firstOf S xs.length + c) r =
      cell (widthOf S xs.length) (lowOf S xs.length) (P.getD xs.length []) y c r := by
  unfold firstOf widthOf lowOf at *
  split
  · rename_i q
    rw [if_pos q] at hc hy
    obtain rfl : c = 0 := by omega
    rw [List.length_eq_zero_iff.1 hy, cell_one, colOf, add_zero, if_pos q]
  · rename_i q
    rw [if_neg q] at hc
    have := colOf_new S P fs (xs.drop (S.rows + 1)) y c r hc (by simp; omega)
    rw [List.length_drop, show S.rows + 1 + (xs.length - (S.rows + 1)) = xs.length by omega] at this
    rw [List.drop_append_of_le_length (by omega), this]

variable {su S pairs} (h : SetupIs su S pairs)
include h
theorem shape_get {j : ℕ} (hj : j < S.rows + 1 + S.mixes) : (∃ hl : j < su.shape.cols.val.length, su.shape.cols.val[j].val = widthOf S j) ∧
    ∃ hl : j < su.shape.degs.val.length, su.shape.degs.val[j].val = if j ≤ S.rows then S.layer - 1 else S.degree := by
  have l1 : su.shape.cols.val.length = S.rows + 1 + S.mixes := by simpa using congrArg List.length h.shape.cols
  have l2 : su.shape.degs.val.length = S.rows + 1 + S.mixes := by simpa using congrArg List.length h.shape.degs
  have rep (n x i : ℕ) (hi : i < n) : (List.replicate n x).getD i 0 = x := by rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp
  refine ⟨⟨by omega, ?_⟩, by omega, ?_⟩
  · rw [nats_get h.shape.cols, getD_halves, List.length_replicate, widthOf, h.fine.facts.wide]
    split
    · rw [if_pos (by omega), rep _ _ _ ‹_›]
    · rw [if_neg (by omega), rep _ _ _ (by omega)]
  · rw [nats_get h.shape.degs, getD_halves, List.length_replicate]
    split
    · rw [if_pos (by omega), rep _ _ _ ‹_›]
    · rw [if_neg (by omega), rep _ _ _ (by omega)]
theorem two_kinds (j : ℕ) : widthOf S j = 1 ∧ lowOf S j = 0 ∧ (if j ≤ S.rows then S.layer - 1 else S.degree) = S.layer - 1 ∨
    widthOf S j = 4 ∧ lowOf S j = S.down ∧ (if j ≤ S.rows then S.layer - 1 else S.degree) = S.degree := by
  rw [widthOf, lowOf]; split <;> simp
theorem lowering_spec (j : Usize) (hj : j.val < S.rows + 1 + S.mixes) : su.shape.shift j ⦃ d => d.val = lowOf S j.val ⦄ := by
  unfold Shape.shift
  have fs := h.fine.facts
  have := usize_big
  have := fs.points; have := fs.layer; have := fs.degree; have := fs.down
  have vm := h.shape.mu; have vp := h.shape.lp
  obtain ⟨⟨l1, c1⟩, l2, c2⟩ := shape_get h hj
  have two := two_kinds h j.val
  rw [← c2] at two
  step as ⟨i0, e0⟩
  rw [← e0] at c1
  have : su.shape.mu.val * i0.val = 17 * widthOf S j.val := by rw [vm, c1]
  step as ⟨i1, e1⟩
  · omega
  step as ⟨i2, e2⟩
  · omega
  step as ⟨i3, e3⟩
  rw [← e3] at two
  have : i3.val ≤ 60 := by omega
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  all_goals omega
theorem poly_matrix_runs (j : Usize) (hj : j.val < S.rows + 1 + S.mixes) (a : Slice Fp) (A : List F) (ha : Holds a.val A) {f i} (s : Coins) (hs : Gives s f i) :
    Runs (poly_matrix su.shape j a s) (many (widthOf S j.val - 1) (many S.points (sample f)) i) fun r y =>
      Gives r.2 f y.2 ∧ Grid r.1.val S.layer (widthOf S j.val) fun r k => cell (widthOf S j.val) (lowOf S j.val) A y.1 k r := by
  unfold poly_matrix
  have fs := h.fine.facts
  have := usize_big
  have := fs.points; have := fs.down
  have vm := h.shape.mu; have vp := h.shape.lp
  obtain ⟨⟨l1, c1⟩, -⟩ := shape_get h hj
  have two := two_kinds h j.val
  refine Glaze.Runs.step ?_
  step as ⟨nuj, en⟩
  rw [← en] at c1
  refine Glaze.Runs.step (spec_mono (lowering_spec h j hj) fun delta ed => ?_)
  refine Glaze.Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ nuj (fp_clone _)) fun v ⟨ev, _⟩ => Glaze.Runs.step ?_)
  step as ⟨n, en'⟩
  refine Glaze.Runs.step (spec_mono (zero_grid n nuj v ev) fun m hm => ?_)
  rw [fs.layer]
  exact fill_runs su.shape S.points _ _ nuj delta a A ⟨vm, vp, by omega, c1, by omega, ed, by omega, by omega⟩ ha s hs m (by rwa [en', vm, vp, c1] at hm)
theorem copy_spec (C : ℕ → ℕ → F) (j n layer : Usize) (vl : layer.val = S.layer) (hj : j.val < S.rows + 1 + S.mixes) (hn : n.val = widthOf S j.val)
    (m : Z Mat) (hm : Grid m.val.val S.layer n.val fun r k => C (firstOf S j.val + k) r) (x : Mat)
    (hx : Grid x.val S.lines S.across fun i k => if i / S.layer * S.across + k < firstOf S j.val then C (i / S.layer * S.across + k) (i % S.layer) else 0) :
    stacked_loop0_loop0 su.shape ⟨0#usize, n⟩ su.shape.first layer x j m ⦃ r => Grid r.val S.lines S.across fun i k =>
      if i / S.layer * S.across + k < firstOf S j.val + n.val then C (i / S.layer * S.across + k) (i % S.layer) else 0 ⦄ := by
  unfold stacked_loop0_loop0
  have fs := h.fine.facts
  have := usize_big
  have := fs.points; have := fs.layer; have := fs.fit; have := fs.across; have := fs.lines; have := fs.columns; have := fs.layers
  have vc := h.shape.nc
  obtain ⟨l, fj⟩ := first_get h hj
  have top : firstOf S j.val + n.val ≤ S.columns := by rw [hn, firstOf, widthOf]; split <;> omega
  let G (g r : ℕ) (i k : ℕ) := if i / S.layer * S.across + k < g ∨ i / S.layer * S.across + k = g ∧ i % S.layer < r then
    C (i / S.layer * S.across + k) (i % S.layer) else 0
  refine index_loop _ (fun c (x : Mat) => Grid x.val S.lines S.across (G (firstOf S j.val + c) 0)) _ _ _ _ (by simp)
    (hx.congr fun _ _ _ _ => by simp [G]) ?_ ?_
  · intro c it it' x hc e hx
    simp only [stacked_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    have vi : i.val = firstOf S j.val := by rw [ei, fj, firstOf]
    step as ⟨g, eg⟩
    step as ⟨k, ek⟩
    step as ⟨col, ec⟩
    rw [vc] at ek ec
    have hk : k.val < S.layers := by rw [ek, Nat.div_lt_iff_lt_mul (by omega)]; omega
    have hcol : col.val < S.across := ec ▸ Nat.mod_lt _ (by omega)
    rw [← vi, ← eg] at hx
    refine spec_bind (Pₘ := fun t : Mat => Grid t.val S.lines S.across (G (g.val + 1) 0)) ?_ fun t ht => (spec_ok _).2 ⟨t, rfl,
      by rwa [← add_assoc, ← vi, ← eg]⟩
    unfold stacked_loop0_loop0_loop0
    refine index_loop _ (fun r (x : Mat) => Grid x.val S.lines S.across (G g.val r)) _ _ _ _ (by simp) hx ?_ ?_
    · intro r it it' x hr e hx
      have := hm.1
      have := hx.1
      have up := below (n := S.layers) hk (show r.val < S.layer by omega)
      simp only [stacked_loop0_loop0_loop0.body, e, bind_tc_ok]
      step as ⟨v, ev⟩
      subst ev
      step as ⟨v1, e1⟩
      have f1 := hm.2 r.val (by omega)
      rw [← e1] at f1
      have := f1.length
      step as ⟨y, ey⟩
      obtain ⟨cy, dy⟩ := f1.get (i := c.val) (by omega)
      rw [← ey] at cy dy
      step as ⟨a, ea⟩
      rw [vl] at ea
      step as ⟨b, eb⟩
      step as ⟨v2, back, e2, ebk⟩
      have := (hx.2 b.val (by omega)).length
      subst e2
      step as ⟨_, back1, _, eb1⟩
      refine ⟨_, rfl, ?_⟩
      simp only [ebk, eb1, alloc.vec.Vec.set_val_eq]
      refine (hx.put (by omega) col cy).congr fun i' _ k' hk' => ?_
      have e1 := at_iff i' k.val r.val (show r.val < S.layer by omega)
      have e2 := at_iff g.val (i' / S.layer) k' hk'
      rw [← ek, ← ec] at e2
      simp only [G]
      split
      · rename_i q
        have a1 := e1.1 (by omega)
        have a2 := e2.2 ⟨a1.1.symm, q.1.symm⟩
        rw [if_pos (by omega), dy, ← a2, a1.2, eg, vi]
      · rename_i q
        refine if_congr ⟨by omega, fun z => ?_⟩ rfl rfl
        by_contra w
        have a2 := e2.1 (by omega)
        exact q ⟨a2.2.symm, by have := e1.2 ⟨a2.1.symm, by omega⟩; omega⟩
    · intro it it' x e hx
      simp only [stacked_loop0_loop0_loop0.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, hx.congr fun i' _ k' _ => if_congr ?_ rfl rfl⟩
      have := Nat.mod_lt i' (show 0 < S.layer by omega)
      omega
  · intro it it' x e hx
    simp only [stacked_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hx.congr fun _ _ _ _ => by simp [G]⟩
theorem stacked_runs (polys : Slice Fps) {P} (hp : Polys S polys.val P) {f j} (s : Coins) (hs : Gives s f j) :
    Runs (stacked su.shape polys s) (cutDraw S f j) fun r y =>
      (Grid r.1.val S.lines S.across fun i k => colOf S P y.1 (i / S.layer * S.across + k) (i % S.layer)) ∧ Gives r.2 f y.2 := by
  unfold stacked cutDraw
  have fs := h.fine.facts
  have := usize_big
  have := fs.points; have := fs.layer; have := fs.degree; have := fs.rows; have := fs.mixes; have := h.shape.mu; have := h.shape.lp
  have lp := List.Forall₂.length_eq hp.rows
  have := hp.count
  refine Glaze.Runs.step ?_
  step as ⟨layer, vl⟩
  have vl : layer.val = S.layer := by omega
  refine Glaze.Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ su.shape.nc (fp_clone _)) fun v ⟨ev, _⟩ =>
    Glaze.Runs.step (spec_mono (zero_grid su.shape.nr _ v ev) fun m hm => ?_))
  rw [h.shape.nr, h.shape.nc] at hm
  have back : many S.mixes (many (S.wide - 1) (many S.points (sample f))) j = each (fun k => many (widthOf S k - 1) (many S.points (sample f)))
      (S.rows + 1 + S.mixes) j >>= fun x => some (x.1.drop (S.rows + 1), x.2) := by
    rw [each_skip (many (S.wide - 1) (many S.points (sample f))) _ _ _ _ (fun k hk => by rw [widthOf, if_pos (by omega)]; rfl)
      fun k hk => by rw [widthOf, if_neg (by omega), fs.wide]]
    cases many S.mixes (many (S.wide - 1) (many S.points (sample f))) j <;> simp
  rw [back]
  unfold stacked_loop0
  refine (counts_range 0#usize polys.len (n := S.rows + 1 + S.mixes) (by simp; omega)).draws _ _ _
    (fun xs j (x : Coins × Mat) => Gives x.1 f j ∧ Grid x.2.val S.lines S.across fun i k =>
      upTo S P (xs.drop (S.rows + 1)) (firstOf S xs.length) (i / S.layer * S.across + k) (i % S.layer)) _ _ _
    ⟨hs, hm.congr fun _ _ _ _ => by simp [upTo, firstOf]⟩ ?_ ?_
  · rintro k it it' ⟨s, x⟩ xs j hk hx e ⟨h1, h2⟩
    have hk : k.val = xs.length := by simpa using hk
    obtain ⟨⟨l1, c1⟩, l2, c2⟩ := shape_get h (j := k.val) (by omega)
    have ha := Rows.at hp.rows (i := k.val) (by omega)
    have la : (P.getD k.val []).length = su.shape.degs.val[k.val].val + 1 := by
      rw [c2]
      split
      · rw [hp.row _ ‹_›]; omega
      · have := hp.mask (k.val - (S.rows + 1)) (by omega)
        rwa [show S.rows + 1 + (k.val - (S.rows + 1)) = k.val by omega] at this
    have := ha.length
    have : su.shape.degs.val[k.val].val ≤ 60 := by rw [c2]; split <;> omega
    simp only [stacked_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.new]
    refine Glaze.Runs.step ?_
    step as ⟨a, ea⟩
    refine Glaze.Runs.step ?_
    step as ⟨d, ed⟩
    refine Glaze.Runs.step ?_
    step as ⟨d1, e1⟩
    rw [massert, if_pos (by rw [UScalar.le_equiv, e1, ed, vec_len_val, ea]; omega), bind_tc_ok]
    refine Glaze.Runs.step ?_
    step as ⟨b, eb⟩
    rw [← hk]
    refine Runs.last (poly_matrix_runs h k (by omega) b.deref _ (by rw [deref_val, eb]; exact ha) s h1) ?_
    rintro ⟨m, s'⟩ y hy ⟨g, hm⟩
    step as ⟨n, en⟩
    rw [← en] at c1
    step with copy_spec h (colOf S P ((xs ++ [y.1]).drop (S.rows + 1))) k n layer vl (by omega) c1 ⟨m⟩
      (c1 ▸ hm.congr fun r _ c hc => by rw [hk] at hc hy ⊢; exact (cols_new fs P xs y.1 c r hx hc (many_length hy)).symm) x
      (h2.congr fun i _ c _ => by rw [upTo, hk]; exact ite_congr rfl (fun q => (cols_old P xs _ _ _ q).symm) fun _ => rfl) as ⟨x', hx'⟩
    refine ⟨(s', x'), rfl, g, hx'.congr fun i _ c _ => ?_⟩
    rw [upTo, show firstOf S (xs ++ [y.1]).length = firstOf S k.val + n.val by
      rw [c1, List.length_append, List.length_singleton, ← hk, firstOf, firstOf, widthOf]; split_ifs <;> omega]
  · rintro it it' ⟨s, x⟩ xs j e hx ⟨h1, h2⟩
    simp only [stacked_loop0.body, e, bind_tc_ok]
    refine Glaze.Runs.ok ⟨_, rfl, h2.congr fun i _ c _ => ?_, h1⟩
    rw [show firstOf S xs.length = S.columns by rw [hx, firstOf, if_neg (by omega), fs.columns]; omega, upTo_all]

end Refine.GlazeJoined
