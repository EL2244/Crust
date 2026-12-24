import Refine.GlazeJoined.Proof.Commit.Stacked
import Refine.GlazeJoined.Proof.Commit.Test
/-! # The commitment, new and from its cap -/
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

theorem shl_one (k : U32) (n : ℕ) (hk : k.val = n) (hn : n ≤ 14) : 1#usize <<< k ⦃ (x : Usize) => x.val = 2 ^ n ⦄ := by
  step as ⟨x, ex⟩
  · cases System.Platform.numBits_eq <;> simp [*] <;> omega
  have : 2 ^ n ≤ 2 ^ 15 := Nat.pow_le_pow_right two_pos (by omega)
  rw [ex, hk, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt (this.trans_lt size_big)]
theorem some_step {α : Type} (x : α) : core.option.Option.Insts.CoreOpsTry_traitTry.branch (some x) ⦃ r => r = .Continue x ⦄ := by simp
theorem digests_clone (v : alloc.vec.Vec Digest) : alloc.vec.CloneVec.clone (core.clone.CloneArray 64#usize core.clone.CloneU8) v = ok v := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := (core.clone.CloneArray 64#usize core.clone.CloneU8).clone) (s := v.slice)
    fun x _ => array_clone x)
  simp only [alloc.vec.CloneVec.clone, e, ← h, bind_tc_ok]

variable {su S pairs} (h : SetupIs su S pairs)
include h
theorem drawn_runs (polys : Slice Fps) {a b} (hp : Polys S polys.val (a ++ b)) {f j} (s : Coins) (hs : Gives s f j) {hs' ctx} (hh : HashersIs hs' S ctx) :
    Runs (drawn su.shape polys s hs') (restDraw S f (a, b) j) fun r y =>
      (Grid r.1.matrix.val S.lines S.across fun i k => colOf S (a ++ b) y.1.cuts (i / S.layer * S.across + k) (i % S.layer)) ∧
      Rows r.1.extra.val y.1.more ∧ Rows r.1.polys.val (linesOf S (colOf S (a ++ b) y.1.cuts) y.1.more ++ y.1.hide) ∧
      r.1.table.val = [] ∧ r.1.salts.val = [] := by
  unfold drawn restDraw
  have fs := h.fine.facts
  have := usize_big
  have := fs.across; have := fs.lines; have := fs.tests; have := fs.span; have := fs.positions
  have vc := h.shape.nc; have vq := h.shape.queries; have := h.shape.nr; have := h.shape.eta
  have l2 : su.shape.degs.val.length = S.rows + 1 + S.mixes := by simpa using congrArg List.length h.shape.degs
  have lp := List.Forall₂.length_eq hp.rows
  dsimp only
  rw [massert, if_pos (UScalar.eq_of_val_eq (by simp [l2, lp, hp.count])), bind_tc_ok]
  refine Glaze.Runs.bind (stacked_runs h polys hp s hs) ?_
  rintro ⟨m, s1⟩ ⟨cuts, j1⟩ - ⟨hm, g1⟩
  dsimp only at hm g1 ⊢
  generalize hG : colOf S (a ++ b) cuts = G at hm
  have lm := hm.1
  refine Glaze.Runs.step ?_
  step as ⟨i, _⟩
  refine Runs.last (Q := fun (r : Mat × Mat × alloc.vec.Vec U8 × Digest × Coins) (y : Sealed × ℕ) => y.1.cuts = cuts ∧
    Rows r.1.val y.1.more ∧ Rows r.2.1.val (linesOf S G y.1.more ++ y.1.hide) ∧ r.2.2.1.val = []) ?_ ?_
  swap
  · rintro ⟨v, v1, v2, d, s2⟩ y - ⟨e, h1, h2, h3⟩
    refine (spec_ok _).2 ?_
    dsimp only
    rw [e, hG]
    exact ⟨hm, h1, h2, rfl, h3⟩
  unfold drawn_loop0
  rw [← each_const _ S.lines]
  refine (counts_range 0#usize su.shape.nr (n := S.lines) (by simpa using h.shape.nr.symm)).draws _ _ _
    (fun xs j (x : Coins × Mat × Mat) => Gives x.1 f j ∧ Rows x.2.1.val xs ∧ Rows x.2.2.val (linesOf S G xs)) _ _ _ ⟨g1, .nil, .nil⟩ ?_ ?_
  · rintro k it it' ⟨s, e1, v⟩ xs j hk hx e ⟨h1, h2, h3⟩
    have hk : k.val = xs.length := by simpa using hk
    have lv : v.val.length = xs.length := by simpa [linesOf] using List.Forall₂.length_eq h3
    have le : e1.val.length = xs.length := List.Forall₂.length_eq h2
    simp only [drawn_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    rw [← vq]
    refine Runs.last (sample_fps_runs s h1 su.shape.queries) ?_
    rintro ⟨x, s'⟩ y hy ⟨hx', g⟩
    have := many_length hy
    have := hx'.length
    dsimp only at *
    step as ⟨i4, _⟩
    step as ⟨row, er⟩
    have fr := hm.2 k.val (by omega)
    rw [← er, hk] at fr
    have := fr.length
    step with extend_fps (alloc.vec.Vec.with_capacity Fp i4) row.deref (by simp <;> omega) as ⟨u, eu⟩
    step with extend_fps u x.deref (by simp [eu]; omega) as ⟨u1, eu1⟩
    step as ⟨x1, ex⟩
    step with coeffs_spec su.shape.lvcs S.span (by omega) h.shape.lvcs h.bases.2.2 x1.deref _
      (by simpa [ex, eu1, eu] using Holds.append fr hx') (by simp; omega) as ⟨c, hc⟩
    step as ⟨v', ev⟩
    step as ⟨e', ee⟩
    exact ⟨(s', e', v'), rfl, g, ee ▸ Rows.push h2 hx', by dsimp only; rw [ev, linesOf_push]; exact Rows.push h3 hc⟩
  · rintro it it' ⟨s, e1, v⟩ more j e hx ⟨h1, h2, h3⟩
    simp only [drawn_loop0.body, e, bind_tc_ok]
    refine Glaze.Runs.bind (Q := fun (r : Coins × Mat) (y : List (List F) × ℕ) => Gives r.1 f y.2 ∧ Rows r.2.val (linesOf S G more ++ y.1)) ?_ ?_
    · unfold drawn_loop0_loop0
      refine (counts_range 0#usize su.shape.eta (n := S.tests) (by simpa using h.shape.eta.symm)).many _ _
        (fun xs j (x : Coins × Mat) => Gives x.1 f j ∧ Rows x.2.val (linesOf S G more ++ xs)) _ _ _ ⟨h1, by simpa using h3⟩ ?_ ?_
      · rintro k it it' ⟨s, v⟩ xs j - hx' e ⟨h1, h2⟩
        have lv : v.val.length = more.length + xs.length := by simpa [linesOf] using List.Forall₂.length_eq h2
        simp only [drawn_loop0_loop0.body, e, bind_tc_ok]
        refine Glaze.Runs.step ?_
        step as ⟨n, en⟩
        rw [show S.span = n.val by omega]
        refine Runs.last (sample_fps_runs s h1 n) ?_
        rintro ⟨m, s'⟩ y - ⟨hm, g⟩
        step as ⟨v', ev⟩
        exact ⟨(s', v'), rfl, g, by dsimp only; rw [ev, ← List.append_assoc]; exact Rows.push h2 hm⟩
      · rintro it it' ⟨s, v⟩ xs j e hx h
        simp only [drawn_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, h⟩
    · rintro ⟨s2, v2⟩ ⟨hide, j2⟩ - ⟨g2, h4⟩
      refine Glaze.Runs.some ?_
      step with shl_one su.shape.log_n 14 h.shape.log_n le_rfl as ⟨i3, e3⟩
      have := hh.salt
      step as ⟨i4, e4⟩
      rw [hh.salt, mul_zero] at e4
      step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 i4 rfl as ⟨z, ez, _⟩
      simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
      step with Mldsa.squeeze_spec s2 z.slice g2 as ⟨s3, y, ly, _, _⟩
      refine ⟨_, rfl, h2, h4, List.length_eq_zero_iff.1 (ly.trans ?_)⟩
      show z.val.length = 0
      rw [ez, e4]; rfl
/-- A batch on the cap v, with no test yet. -/
structure Capped (S : Sizes) (b : Batch) (x : Sealed) (v : alloc.vec.Vec Digest) (root : Bytes) : Prop where
  (matrix : Grid b.matrix.val S.lines S.across fun i k => x.column S (i / S.layer * S.across + k) (i % S.layer))
  (more : Rows b.extra.val x.more) (lines : Rows b.polys.val (x.polys S)) (table : b.table.val = [] ∧ b.salts.val = [])
  (tree : b.tree = .Cap v) (root : Padded b.root root ∧ root.length = S.hash)
theorem from_cap_runs (polys : Slice Fps) {a b} (hp : Polys S polys.val (a ++ b)) (sz : Sized a (S.rows + 1) S.layer ∧ Sized b S.mixes (S.degree + 1))
    {f j} (s : Coins) (hs : Gives s f j) {hs' ctx} (hh : HashersIs hs' S ctx) (v : alloc.vec.Vec Digest) {g} (hv : Nodes S v.val 512 g) :
    Runs (commit_from_cap su.shape polys s hs' v) (restDraw S f (a, b) j) fun r y => ∃ x ∈ r.1, Capped S x y.1 v (grown cshake S g 9 0) := by
  unfold commit_from_cap
  have fs := h.fine.facts
  have cap5 : CAP.val = 5 := by simp [CAP]
  simp only [lift, bind_tc_ok]
  refine Glaze.Runs.step (spec_mono (shl_one _ 9 (by
    rw [core.num.U32.saturating_sub, UScalar.saturating_sub, h.shape.log_n, cap5]; rfl) (by omega)) fun i2 e2 => ?_)
  rw [if_neg (by simp [UScalar.eq_equiv, e2, hv.1]), if_neg (by simp [h.shape.log_n, cap5])]
  refine Runs.last (drawn_runs h polys hp s hs hh) ?_
  rintro ⟨bt, s2⟩ ⟨x, j2⟩ e3 ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨sx, r1, r2⟩ := restDraw_sized S e3 sz
  dsimp only at h1 h2 h3 h4 h5 sx r1 r2 ⊢
  rw [← r1, ← r2] at h1 h3
  rw [← polys_eq fs x sx] at h3
  rw [← column_eq S fs x sx.rows.1] at h1
  simp only [digests_clone, bind_tc_ok]
  step with build_spec h.fine hh v 9 (by omega) _ hv as ⟨t, ht⟩
  step with root_spec' ht as ⟨d, hd, hl⟩
  exact ⟨_, rfl, h1, h2, h3, ⟨h4, h5⟩, rfl, hd, hl⟩
variable (w64 : Words64) (c : Slice U8) (hc : c.length ≤ 130) (values : Slice Fp) (w : List F) (hw : Holds values.val w ∧ w.length = 17 * S.rows)
  {f i} (s : mldsa.keccak.Stream) (hs : Gives s f i)
include hc hw hs
theorem untested_runs (cap : Slice U8) (hl : cap.length = 512 * S.hash) :
    Runs (argument.untested su c values s cap) (sealing S w f i) fun r y => ∃ x ∈ r.1, y.1.Sized S ∧ Rows x.polys.val.val (y.1.rows ++ y.1.masks) ∧
      ∃ v, Nodes S v.val 512 ((cut S.hash 512 (bytes cap.val))[·]!) ∧ Capped S x.batch y.1 v (grown cshake S ((cut S.hash 512 (bytes cap.val))[·]!) 9 0) := by
  unfold argument.untested
  rw [sealing_eq]
  refine Glaze.Runs.bind (polynomials_runs h values w hw s hs) ?_
  rintro ⟨z, s1⟩ ⟨⟨a, b⟩, j1⟩ e1 ⟨hz, g1⟩
  have sz := polyDraw_sized S e1
  have hp := Polys.of hz sz
  dsimp only at hz g1 sz hp ⊢
  refine Glaze.Runs.step (spec_mono (hashers_spec h.fine h.p c (by omega)) fun hs' hh =>
    Glaze.Runs.step (spec_mono (read_cap_spec h.fine h.p cap hl) ?_))
  rintro _ ⟨v, rfl, hv⟩
  simp only [branch_some, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  refine Runs.last (from_cap_runs h z.val.deref (by simpa using hp) sz s1 g1 hh v hv) ?_
  rintro ⟨_, s2⟩ y e3 ⟨x, rfl, hx⟩
  obtain ⟨sx, r1, r2⟩ := restDraw_sized S e3 sz
  refine spec_bind (some_step x) ?_
  rintro _ rfl
  exact (spec_ok _).2 ⟨_, rfl, sx, by rw [r1, r2]; exact hz, v, hv, hx⟩
theorem reopens (cap : Slice U8) (hl : cap.length = 512 * S.hash) :
    Runs (argument.reopen su c values s cap) (reopen cshake S (bytes c.val) w f i (bytes cap.val)) fun r y => ∃ x ∈ r.1, HeldIs x S y := by
  unfold argument.reopen reopen
  refine Glaze.Runs.bind (untested_runs h c hc values w hw s hs cap hl) ?_
  rintro ⟨_, s1⟩ ⟨x, j⟩ - ⟨u, rfl, sx, hz, v, hv, hx⟩
  refine Glaze.Runs.step (spec_mono (some_step u) ?_)
  rintro _ rfl
  simp only [onCap]
  refine Glaze.Runs.map (test_challenge_runs h c (by omega) _ _ hx.root) fun g γ eγ hg => ?_
  refine spec_bind (set_test_spec h _ g.deref ⟨hx.lines, polys_sized sx⟩ ⟨by simpa using hg, Glaze.Argument.matrix_sized eγ⟩) ?_
  rintro _ ⟨t, rfl, ht⟩
  exact (spec_ok _).2 ⟨_, rfl, sx, hz, hx.matrix.rows, hx.more, hx.lines, hx.table, ⟨by simpa using hl, v, hx.tree, cut_range .. ▸ hv.all⟩, hx.root,
    test_eq S x γ ▸ ht.holds, test_size x γ⟩
include w64
theorem commits' : Runs (argument.commit su c values s) (commit cshake S (bytes c.val) w f i) fun r y =>
    Padded r.1.1 (y.digest cshake S (bytes c.val)) ∧ text r.1.2 = y.cap ∧ y.cap.length = 512 * S.hash := by
  unfold argument.commit commit
  have fs := h.fine.facts
  simp only [sealing_eq, bind_assoc]
  refine Glaze.Runs.bind (polynomials_runs h values w hw s hs) ?_
  rintro ⟨z, s1⟩ ⟨⟨a, b⟩, j1⟩ e1 ⟨hz, g1⟩
  have sz := polyDraw_sized S e1
  have hp := Polys.of hz sz
  dsimp only at hz g1 sz hp ⊢
  simp only [bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  refine Glaze.Runs.bind (leaf_polys_runs h z.val.deref (by simpa using hp) s1 g1) ?_
  rintro ⟨rows, s2⟩ ⟨x, j2⟩ e3 h3
  obtain ⟨sx, r1, r2⟩ := restDraw_sized S e3 sz
  dsimp only at h3 sx r1 r2 ⊢
  rw [← r1, ← r2, ← polys_eq fs x sx] at h3
  have hq : Rows rows.val.deref.val (x.polys S) ∧ _ := ⟨by simpa using h3, polys_sized sx⟩
  refine Glaze.Runs.step (spec_mono (planted_spec h w64 c hc _ hq) ?_)
  rintro ⟨d, cap⟩ ⟨hd, e, l⟩
  rw [show (fun i => treeLeaf cshake S (bytes c.val) i ((x.polys S).map (eval · (point i)))) = x.leaf cshake S (bytes c.val) from rfl] at hd e l
  generalize (List.range 512).flatMap (grown cshake S (x.leaf cshake S (bytes c.val)) 5) = C at *
  simp only [onCap]
  refine Glaze.Runs.map (test_challenge_runs h c (by omega) d _ hd) fun g γ eγ hg => ?_
  refine spec_bind (tested_spec h _ g.deref hq ⟨by simpa using hg, Glaze.Argument.matrix_sized eγ⟩) fun t ht => ?_
  refine spec_bind (block_digest_spec h.fine h.p c (by omega) d _ hd t.val.deref (x.test S γ) (by rw [deref_val, test_eq]; exact ht.holds)) fun r hr => ?_
  exact (spec_ok _).2 ⟨hr, e, l⟩

end Refine.GlazeJoined
