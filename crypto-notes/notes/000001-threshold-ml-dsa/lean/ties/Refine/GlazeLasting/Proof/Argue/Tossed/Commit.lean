import Refine.GlazeLasting.Proof.Argue.Tossed.Commit.Finish
import Rust.GlazeLastingRelation.Funs
/-! # The three calls of a block whose coefficients come from a toss -/
noncomputable section
namespace Refine.GlazeLasting.Argue.Tossed
open GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval Sized)
open glaze_proof.field (Fp)
attribute [local irreducible] Glaze.Runs

variable (w64 : Words64) {su S pairs} (h : SetupIs su S pairs) (c : Slice U8) (hc : c.length ≤ 130) (values : Slice Fp) (w : List F)
  (hw : Holds values.val w ∧ w.length = 26 * S.rows) {f i} (s : mldsa.keccak.Stream) (hs : Gives s f i)
include h hw hs
/-- The polynomials of the leaves, and then a step k that ends. -/
theorem sealed_runs {γ : Type} (k : zeroize.Zeroizing (alloc.vec.Vec Fps) × mldsa.keccak.Stream → Result γ) (R : γ → Sealed × ℕ → Prop) (i1)
    (hk : ∀ r, ∀ y : Sealed × ℕ, y.1.Sized S → Rows r.1.val.val (y.1.polys S) → k r ⦃ z => R z y ⦄) :
    Runs (do
      let (z, coins1) ← argument.polynomials su values s
      let v ← zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref i1 z
      let r ← argument.leaf_polys su v.deref coins1
      k r) (sealing S w f i) R := by
  have fs := h.fine.facts
  rw [sealing_eq]
  refine Glaze.Runs.bind (polynomials_runs h values w hw s hs) ?_
  rintro ⟨z, s1⟩ ⟨⟨a, b⟩, j1⟩ e1 ⟨hz, g1⟩
  have sz := polyDraw_sized S e1
  have hp := Polys.of hz sz
  dsimp only at hz g1 sz hp ⊢
  simp only [bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  refine Runs.last (leaf_polys_runs h z.val.deref (by simpa using hp) s1 g1) ?_
  rintro r y e3 h3
  obtain ⟨sx, r1, r2⟩ := restDraw_sized S e3 sz
  dsimp only at r1 r2
  rw [← r1, ← r2, ← polys_eq fs y.1 sx] at h3
  exact hk r y sx h3
include hc
theorem digest_under_runs (root : Digest) (x : Bytes) (hr : Padded root x ∧ x.length = S.hash) (gamma : Slice Fps) (γ : List (List F))
    (hg : Rows gamma.val γ ∧ Sized γ S.tests S.lines) :
    Runs (glaze_lasting.glaze_joined.argument.digest_under su c values s root gamma) (sealing S w f i) fun r y =>
      Padded r.1 (blockDigest cshake S (bytes c.val) x (y.1.test S γ)) := by
  unfold glaze_lasting.glaze_joined.argument.digest_under
  refine sealed_runs h values w hw s hs _ _ _ ?_
  rintro ⟨rows, s2⟩ y sx h3
  simp only [bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  have hq : Rows rows.val.deref.val (y.1.polys S) ∧ _ := ⟨by simpa using h3, polys_sized sx⟩
  refine spec_bind (tested_spec h _ gamma hq hg) fun t ht => ?_
  refine spec_bind (block_digest_spec h.fine h.p c (by omega) root _ hr t.val.deref (y.1.test S γ) (by rw [deref_val, test_eq]; exact ht.holds)) fun r hr => ?_
  exact (spec_ok _).2 hr
theorem reopen_under_runs (cap : Slice U8) (hl : cap.length = 256 * S.hash) (gamma : Slice Fps) (γ : List (List F))
    (hg : Rows gamma.val γ ∧ Sized γ S.tests S.lines) :
    Runs (glaze_lasting.glaze_joined.argument.reopen_under su c values s cap gamma) (sealing S w f i) fun r y =>
      ∃ x ∈ r.1, HeldIs x S (under cshake S y.1 (bytes cap.val) γ) := by
  unfold glaze_lasting.glaze_joined.argument.reopen_under
  refine Runs.last (untested_runs h c hc values w hw s hs cap hl) ?_
  rintro ⟨_, s1⟩ ⟨x, j⟩ - ⟨u, rfl, sx, hz, v, hv, hx⟩
  refine spec_bind (some_step u) ?_
  rintro _ rfl
  refine spec_bind (set_test_spec h _ gamma ⟨hx.lines, polys_sized sx⟩ hg) ?_
  rintro _ ⟨t, rfl, ht⟩
  exact (spec_ok _).2 ⟨_, rfl, sx, hz, hx.matrix.rows, hx.more, hx.lines, hx.table, ⟨by simpa [under] using hl, v, hx.tree, cut_range .. ▸ hv.all⟩, hx.root,
    show Holds _ (x.test S γ) from test_eq S x γ ▸ ht.holds, test_size x γ⟩
include w64
theorem root_runs : Runs (glaze_lasting.glaze_joined.argument.root su c values s) (sealing S w f i) fun r y =>
    let cap := capOf cshake S (bytes c.val) y.1
    (Padded r.1.1 (rootOf cshake S cap) ∧ (rootOf cshake S cap).length = S.hash) ∧ text r.1.2 = cap ∧ cap.length = 256 * S.hash := by
  unfold glaze_lasting.glaze_joined.argument.root
  refine sealed_runs h values w hw s hs _ _ _ ?_
  rintro ⟨rows, s2⟩ y sx h3
  simp only [bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  have hq : Rows rows.val.deref.val (y.1.polys S) ∧ _ := ⟨by simpa using h3, polys_sized sx⟩
  refine spec_bind (planted_spec h w64 c hc _ hq) ?_
  rintro ⟨d, cap⟩ hd
  exact (spec_ok _).2 hd

end Refine.GlazeLasting.Argue.Tossed
