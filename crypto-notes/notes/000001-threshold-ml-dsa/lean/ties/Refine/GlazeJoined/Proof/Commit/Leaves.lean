import Refine.GlazeJoined.Proof.Commit.Columns
/-! # The polynomials of the leaves -/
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

/-- Line i of the columns G, with the further values e. -/
def lineOf (S : Sizes) (G : ℕ → ℕ → F) (e : List F) (i : ℕ) : List F := coeffs S.span <| through S.span <|
  (List.range S.across).map (fun c => G (i / S.layer * S.across + c) (i % S.layer)) ++ e
def linesOf (S : Sizes) (G : ℕ → ℕ → F) (xs : List (List F)) : List (List F) := (List.range xs.length).map fun i => lineOf S G (xs.getD i []) i
theorem linesOf_push (S G xs e) : linesOf S G (xs ++ [e]) = linesOf S G xs ++ [lineOf S G e xs.length] := by
  simp only [linesOf, List.length_append, List.length_singleton, List.range_succ, List.map_append, List.map_singleton, getD_last, if_true]
  congr 1
  exact List.map_congr_left fun i hi => by rw [if_neg (List.mem_range.1 hi).ne]
theorem polys_eq {S : Sizes} (fs : S.Facts) (x : Sealed) (h : x.Sized S) : x.polys S = linesOf S (colOf S (x.rows ++ x.masks) x.cuts) x.more ++ x.hide := by
  rw [Sealed.polys, linesOf, h.more.1, ← column_eq S fs x h.rows.1]; rfl
theorem place_lt {S : Sizes} (fs : S.Facts) {i c : ℕ} (hi : i < S.lines) (hc : c < S.across) :
    i / S.layer * S.across + c < S.layers * S.across ∧ i % S.layer < S.layer := by
  have p : 0 < S.layer := by have := fs.layer; omega
  exact ⟨below ((Nat.div_lt_iff_lt_mul p).2 (fs.lines.1 ▸ hi)) hc, Nat.mod_lt _ p⟩
theorem nats_get {v : List Usize} {x : List ℕ} (h : nats v = x) {i : ℕ} (hi : i < v.length) : v[i].val = x.getD i 0 := by
  subst h; rw [List.getD_eq_getElem _ _ (by simpa using hi)]; simp [nats]
theorem getD_halves {α : Type} (a b : List α) (d : α) (i : ℕ) : (a ++ b).getD i d = if i < a.length then a.getD i d else b.getD (i - a.length) d := by
  split
  · exact List.getD_append _ _ _ _ ‹_›
  · exact List.getD_append_right _ _ _ _ (by omega)

variable {su S pairs} (h : SetupIs su S pairs)
include h
theorem first_get {j : ℕ} (hj : j < S.rows + 1 + S.mixes) : ∃ hl : j < su.shape.first.val.length,
    su.shape.first.val[j].val = if j ≤ S.rows then j else 1 + S.rows + 4 * (j - (S.rows + 1)) := by
  have l : su.shape.first.val.length = S.rows + 1 + S.mixes := by simpa using congrArg List.length h.shape.first
  refine ⟨by omega, ?_⟩
  rw [nats_get h.shape.first, getD_halves, List.length_range]
  split
  · rw [if_pos (by omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_range]
  · rw [if_neg (by omega), List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range, first_eq h.fine.facts]
theorem lower_spec : argument.Setup.down su ⦃ d => d.val = S.down ⦄ := by
  unfold argument.Setup.down
  have fs := h.fine.facts
  have := usize_big
  have := fs.wide; have := fs.points; have := fs.degree; have := fs.down; have := h.p.width; have := h.p.points
  step with mask_columns_spec h.fine h.p as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  have : i1.val = 68 := by rw [e1, ei, fs.wide, h.p.width]
  step as ⟨i2, e2⟩
  step with degree_spec h.fine h.p as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  omega
theorem columns_runs (polys : Slice Fps) {P} (hp : Polys S polys.val P) {f j} (s : Coins) (hs : Gives s f j) :
    Runs (argument.columns su polys s) (cutDraw S f j) fun r y => Flat r.1.val.val (S.layers * S.across) S.layer (colOf S P y.1) ∧ Gives r.2 f y.2 := by
  unfold argument.columns cutDraw
  have fs := h.fine.facts
  have := usize_big
  have := fs.wide; have := fs.points; have := fs.layer; have := fs.fit; have := fs.rows; have := fs.columns; have := fs.mixes
  have lp := List.Forall₂.length_eq hp.rows
  have := hp.count
  have vr := h.p.rows
  refine Glaze.Runs.step (spec_mono (layer_spec h.fine h.p) fun layer vl => Glaze.Runs.step (spec_mono (mask_columns_spec h.fine h.p) fun i ei => ?_))
  refine Glaze.Runs.step ?_
  step as ⟨last, vt⟩
  refine Glaze.Runs.step (spec_mono (lower_spec h) fun down vd => Glaze.Runs.step ?_)
  have := h.shape.beta; have := h.shape.nc
  step as ⟨i1, e1⟩
  rw [h.shape.beta, h.shape.nc] at e1
  have : i1.val * layer.val ≤ 128 * 23 := Nat.mul_le_mul (by omega) (by omega)
  refine Glaze.Runs.step ?_
  step as ⟨i2, e2⟩
  refine Glaze.Runs.step (spec_mono (alloc.vec.from_elem_spec _ _ i2 (fp_clone _)) fun v ⟨ev, _⟩ => ?_)
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine Glaze.Runs.step (spec_mono (new_to 0#usize su.p.rows (by simp)) fun it hc => Glaze.Runs.step ?_)
  refine spec_mono (P₀ := fun m : Z Fps => Flat m.val.val (S.layers * S.across) S.layer (upTo S P [] (S.rows + 1))) ?_ fun m hm => ?_
  · unfold argument.columns_loop0
    refine hc.spec _ (fun k (m : Z Fps) => Flat m.val.val (S.layers * S.across) S.layer (upTo S P [] k)) _ _ ?_ ?_ ?_
    · dsimp only; rw [ev, e2, e1, vl]; exact (Fn.zero _).congr fun _ _ => by simp [upTo]
    · rintro k it it' ⟨m⟩ - hk e hm
      have hk : k.val ≤ S.rows := by simp at hk; omega
      have lm := hm.length
      have : (k.val + 1) * S.layer ≤ S.layers * S.across * S.layer := Nat.mul_le_mul_right _ (by omega)
      have : S.layers * S.across * S.layer ≤ 128 * 23 := Nat.mul_le_mul (by omega) (by omega)
      rw [add_one_mul] at *
      dsimp only at hm lm
      simp only [argument.columns_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
      step as ⟨a, ea⟩
      step as ⟨b, eb⟩
      step as ⟨c, ec⟩
      · rw [eb, vl, add_one_mul]; omega
      rw [eb, vl, add_one_mul] at ec
      rw [vl] at ea
      step as ⟨t, back, _, lt, eb⟩
      step as ⟨y, ey⟩
      have hy : Fn y.val S.layer ((P.getD k.val []).getD · 0) := ey ▸ Fn.holds' (Rows.at hp.rows (by omega)) (hp.row _ hk)
      have := hy.length
      step as ⟨u, eu⟩
      · simp at lt ⊢; omega
      refine ⟨_, rfl, ?_⟩
      dsimp only
      rw [eb, eu, show (m.setSlice! a.val y.deref.val).val = m.val.setSlice! (k.val * S.layer) y.val by rw [ea, deref_val]; simp [alloc.vec.Vec.setSlice!, alloc.vec.Vec.val]]
      refine (hm.column (by omega) hy).congr fun g _ r _ => ?_
      simp only [upTo]
      split
      · rename_i q; rw [q, if_pos (by omega), colOf, if_pos hk]
      · exact if_congr (by omega) rfl rfl
    · intro it it' m e hm
      simp only [argument.columns_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [vr] using hm⟩
  refine Glaze.Runs.step ?_
  step as ⟨i3, e3⟩
  unfold argument.columns_loop1
  refine (counts_range i3 polys.len (n := S.mixes) (by simp; omega)).many _ _
    (fun xs j (x : Coins × Z Fps) => Gives x.1 f j ∧ Flat x.2.val.val (S.layers * S.across) S.layer (upTo S P xs (1 + S.rows + 4 * xs.length))) _ _ _
    ⟨hs, by simpa [add_comm] using hm⟩ ?_ ?_
  · rintro k it it' ⟨s, m⟩ xs j hk hx e ⟨h1, hm⟩
    obtain ⟨l, fk⟩ := first_get h (j := k.val) (by omega)
    rw [if_neg (by omega), show k.val - (S.rows + 1) = xs.length by omega] at fk
    have : (1 + S.rows + 4 * xs.length) * S.layer ≤ 128 * 23 := Nat.mul_le_mul (by omega) (by omega)
    simp only [argument.columns_loop1.body, e, bind_tc_ok]
    refine Glaze.Runs.step ?_
    step as ⟨a, ea⟩
    rw [← ea] at fk
    refine Glaze.Runs.step ?_
    step as ⟨first, ef⟩
    have hn := And.intro h.p.width <| And.intro h.p.points <| And.intro vl <| And.intro (show last.val = 3 by omega) <| And.intro vd
      (show first.val = (1 + S.rows + 4 * xs.length) * S.layer by rw [ef, fk, vl])
    refine Glaze.Runs.step (spec_mono (degree_spec h.fine h.p) fun d ed => Glaze.Runs.step (spec_mono (new_to 0#usize d (by simp)) fun it2 c2 => ?_))
    refine Glaze.Runs.step (spec_mono (lay_spec fs hx _ _ _ _ _ _ hn polys hp k (by omega) (by simpa [ed] using c2) m
      (hm.congr fun g _ r _ => mid_start ..)) fun m1 h2 => Glaze.Runs.step (spec_mono (new_to 1#usize last (by simp; omega)) fun it3 c3 => ?_))
    rw [fs.wide]
    refine Runs.last (cuts_runs fs hx _ _ _ _ _ _ hn _ (by simpa [hn.2.2.2.1] using c3) s h1 m1 h2) ?_
    rintro ⟨s', m'⟩ y - ⟨g, h3⟩
    refine (spec_ok _).2 ⟨(s', m'), rfl, g, h3.congr fun g _ r _ => ?_⟩
    rw [← mid_end S P fs xs y.1 g r hx, show k.val = S.rows + 1 + xs.length by omega]
  · rintro it it' ⟨s, m⟩ xs j e hx ⟨h1, hm⟩
    simp only [argument.columns_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hm.congr fun g _ r _ => by rw [hx, ← fs.columns, upTo_all], h1⟩
theorem leaf_polys_runs (polys : Slice Fps) {a b} (hp : Polys S polys.val (a ++ b)) {f j} (s : Coins) (hs : Gives s f j) :
    Runs (argument.leaf_polys su polys s) (restDraw S f (a, b) j) fun r y =>
      Rows r.1.val.val (linesOf S (colOf S (a ++ b) y.1.cuts) y.1.more ++ y.1.hide) := by
  unfold argument.leaf_polys restDraw
  have fs := h.fine.facts
  have := usize_big
  have := fs.points; have := fs.layer; have := fs.fit; have := fs.across; have := fs.lines; have := fs.tests; have := fs.span; have := fs.positions
  have vc := h.shape.nc; have vq := h.shape.queries; have := h.shape.nr; have := h.shape.eta
  refine Glaze.Runs.bind (columns_runs h polys hp s hs) ?_
  rintro ⟨m, s1⟩ ⟨cuts, j1⟩ - ⟨hm, g1⟩
  dsimp only at hm g1 ⊢
  generalize hG : colOf S (a ++ b) cuts = G at hm
  have lm := hm.length
  have : S.layers * S.across * S.layer ≤ 128 * 23 := Nat.mul_le_mul (by omega) (by omega)
  refine Glaze.Runs.step (spec_mono (layer_spec h.fine h.p) fun layer vl => Glaze.Runs.step ?_)
  step as ⟨i, _⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine Glaze.Runs.bind (Q := fun (r : Coins × Z (alloc.vec.Vec Fps)) (y : List (List F) × ℕ) =>
    Gives r.1 f y.2 ∧ Rows r.2.val.val (linesOf S G y.1) ∧ y.1.length = S.lines) ?_ ?_
  · unfold argument.leaf_polys_loop0
    refine (counts_range 0#usize su.shape.nr (n := S.lines) (by simpa using h.shape.nr.symm)).many _ _
      (fun xs j (x : Coins × Z (alloc.vec.Vec Fps)) => Gives x.1 f j ∧ Rows x.2.val.val (linesOf S G xs)) _ _ _ ⟨g1, .nil⟩ ?_ ?_
    · rintro k it it' ⟨s, v⟩ xs j hk hx e ⟨h1, h2⟩
      have hk : k.val = xs.length := by simpa using hk
      have lv : v.val.val.length = xs.length := by simpa [linesOf] using List.Forall₂.length_eq h2
      simp only [argument.leaf_polys_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
      refine Glaze.Runs.step ?_
      step as ⟨i4, _⟩
      refine Glaze.Runs.step (spec_mono (P₀ := fun u : Z Fps => Fn u.val.val S.across fun c => G (xs.length / S.layer * S.across + c) (xs.length % S.layer))
        ?_ fun u hu => ?_)
      · unfold argument.leaf_polys_loop0_loop0
        refine index_loop _ (fun c (u : Z Fps) => Fn u.val.val c fun c => G (xs.length / S.layer * S.across + c) (xs.length % S.layer))
          _ _ _ _ (by simp) Fn.nil ?_ ?_
        · rintro c it it' ⟨u⟩ hc e hu
          have := hu.length
          obtain ⟨p1, p2⟩ := place_lt fs hx (c := c.val) (by omega)
          have := below (n := S.layers * S.across) p1 p2
          dsimp only at *
          simp only [argument.leaf_polys_loop0_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
          step as ⟨m', em⟩
          step as ⟨i2, e2⟩
          rw [hk, vl] at e2
          step as ⟨i3, e3⟩
          rw [e2, vc] at e3
          step as ⟨i4, e4⟩
          rw [e3] at e4
          step as ⟨i5, e5⟩
          rw [e4, vl] at e5
          step as ⟨i6, e6⟩
          rw [hk, vl] at e6
          step as ⟨i7, e7⟩
          subst em
          step as ⟨x, ex⟩
          step as ⟨u', eu⟩
          obtain ⟨c1, d1⟩ := hm.get p2 (p := i7.val) (e7.trans (by rw [e5, e6])) (by omega)
          exact ⟨⟨u'⟩, rfl, eu ▸ hu.push (ex ▸ c1) (ex ▸ d1)⟩
        · rintro it it' u e hu
          simp only [argument.leaf_polys_loop0_loop0.body, e, bind_tc_ok]
          exact (spec_ok _).2 ⟨_, rfl, vc ▸ hu⟩
      rw [← vq]
      refine Runs.last (push_draws _ _ su.shape.queries s h1 u _ hu (by simp; omega) fun _ _ _ => rfl) ?_
      rintro ⟨s', x⟩ y hy ⟨g, hx'⟩
      have := many_length hy
      step as ⟨x1, ex⟩
      step with coeffs_spec su.shape.lvcs S.span (by omega) h.shape.lvcs h.bases.2.2 x1.deref _ (by simpa [ex] using hx') (by simp; omega) as ⟨c, hc⟩
      step as ⟨v', ev⟩
      exact ⟨(s', ⟨v'⟩), rfl, g, by dsimp only; rw [ev, linesOf_push]; exact Rows.push h2 hc⟩
    · rintro it it' ⟨s, v⟩ xs j e hx ⟨h1, h2⟩
      simp only [argument.leaf_polys_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h1, h2, hx⟩
  · rintro ⟨s2, v⟩ ⟨more, j2⟩ - ⟨g2, hr, lr⟩
    unfold argument.leaf_polys_loop1
    rw [← each_const]
    refine (counts_range 0#usize su.shape.eta (n := S.tests) (by simpa using h.shape.eta.symm)).draws _ _ _
      (fun xs j (x : Coins × Z (alloc.vec.Vec Fps)) => Gives x.1 f j ∧ Rows x.2.val.val (linesOf S G more ++ xs)) _ _ _
      ⟨g2, by simpa using hr⟩ ?_ ?_
    · rintro k it it' ⟨s, v⟩ xs j - hx e ⟨h1, h2⟩
      have lv : v.val.val.length = more.length + xs.length := by simpa [linesOf] using List.Forall₂.length_eq h2
      dsimp only at lr
      simp only [argument.leaf_polys_loop1.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
      refine Glaze.Runs.step ?_
      step as ⟨n, en⟩
      rw [show S.span = n.val by omega]
      refine Runs.last (sample_fps_runs s h1 n) ?_
      rintro ⟨m, s'⟩ y - ⟨hm, g⟩
      step as ⟨v', ev⟩
      exact ⟨(s', ⟨v'⟩), rfl, g, by dsimp only; rw [ev, ← List.append_assoc]; exact Rows.push h2 hm⟩
    · rintro it it' ⟨s, v⟩ xs j e hx ⟨h1, h2⟩
      simp only [argument.leaf_polys_loop1.body, e, bind_tc_ok]
      refine Glaze.Runs.ok ⟨_, rfl, ?_⟩
      dsimp only
      rwa [hG]

end Refine.GlazeJoined
