import Refine.Ogive.Proof.Nonce.Draw
/-! # Nonces -/
noncomputable section
namespace Refine.Ogive
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar ogive Finset ControlFlow
open Common hiding fixed
open Fips204 (part)
set_option linter.unusedSectionVars false
open Rime.Tie (coef vz pair Sized vec_index)
open Refine.Mldsa (Gives read)
open AllLive.Tie (word)
open Fx
variable [X : ogive.Ext] {φ : Fns}

/-- The sampler of a row: a shape on cells, and planes with a grid otherwise. -/
def IsSampler (s : nonce.Sampler) (ρ : Row) : Prop :=
  match s with
  | .Cells shape => ρ.L = 0 ∧ Gauss.IsShape shape (32 * ρ.V, 1) (ρ.V, 1) 5 6
  | .Points planes grid => ρ.L ≠ 0 ∧ Gauss.IsPlanes planes (32 * ρ.V, 1) 5 ∧ IsGrid grid ρ
theorem sampler_spec {x : params.Row} {ρ : Row} (h : IsRow x ρ) : nonce.Sampler.new x ⦃ (IsSampler · ρ) ⦄ := by
  have eV := h.fields.2.2.2.2.1
  have eL := h.fields.2.2.2.2.2.2.1
  have hV := h.tame.V
  obtain ⟨w1, w2, -⟩ := nonce_widths ρ h.1
  unfold nonce.Sampler.new
  split
  · next c =>
    step as ⟨i, ei⟩
    replace ei : i.val = 32 * ρ.V := by rw [ei, eV]
    refine spec_bind (Gauss.new_spec (i, 1#u64) (x.v, 1#u64) _ _ (by rw [consts.1, consts.2.1, ei, eV]; exact w1)) fun s hs => ?_
    rw [consts.1, consts.2.1] at hs
    dsimp only at hs
    rw [ei, eV] at hs
    exact (spec_ok _).2 ⟨by rw [← eL, c]; rfl, hs⟩
  · next c =>
    have hL : ρ.L ≠ 0 := fun e => c (UScalar.eq_of_val_eq (eL.trans e))
    step as ⟨i, ei⟩
    replace ei : i.val = 32 * ρ.V := by rw [ei, eV]
    refine spec_bind (Gauss.planes_new_spec (i, 1#u64) _ (by rw [consts.2.1, ei]; exact w2)) fun s hs => ?_
    rw [consts.2.1] at hs
    dsimp only at hs
    rw [ei] at hs
    exact spec_bind (grid_new_spec h hL) fun g hg => (spec_ok _).2 ⟨hL, hs, hg⟩
theorem sampler_returns {x : params.Row} {ρ : Row} (h : IsRow x ρ) : ∃ s, nonce.Sampler.new x = ok s :=
  (spec_imp_exists (sampler_spec h)).imp fun _ e => e.1
theorem on_cells_spec (hX : Computes φ) {x : group.Group} {A : Mat} (ha : IsMat x.a A) {ρ : Row} (hL : ρ.L = 0) {s : gauss.Shape}
    (hs : Gauss.IsShape s (32 * ρ.V, 1) (ρ.V, 1) 5 6) {l : link.Link} {G : Link} (hl : IsLink l G) (toss : Array U8 64#usize) (j : U16) :
    nonce.on_cells x s l toss j ⦃ r => Option.Rel (IsNonce ρ) r (onCells φ ρ A G (bytes toss.val) j.val) ⦄ := by
  unfold nonce.on_cells
  refine spec_bind (Gauss.blocks_spec hs) fun n hn => spec_bind (rows_spec _ (fun _ => rfl) _ _) fun v lv => ?_
  replace lv : v.val.length = 320 := lv.trans hn
  rw [wiped_new, bind_tc_ok]
  simp only [lift, bind_tc_ok]
  refine spec_bind (stream_lit hX hl "nonce") fun f h => spec_bind (part_spec hX h _) fun f h => spec_bind (word_spec hX h _) fun f h =>
    spec_bind (open_spec hX h) fun st hst => ?_
  rw [to_slice_val] at hst
  change Gives st (G.flow φ "nonce" [bytes toss.val, le 2 j.val]) 0 at hst
  unfold onCells
  generalize G.flow φ "nonce" [bytes toss.val, le 2 j.val] = S at hst ⊢
  refine spec_bind (Pₘ := fun o : alloc.vec.Vec (Array U8 136#usize) => o.val.length = 320 ∧
    ∀ m < 320, bytes (o.val[m]!).val = read S (136 * m) 136) ?_ fun o ⟨lo, ho⟩ => ?_
  · unfold nonce.on_cells_loop
    refine index_loop _ (fun k (z : alloc.vec.Vec (Array U8 136#usize) × mldsa.keccak.Stream) => z.1.val.length = 320 ∧
      Gives z.2 S (136 * k) ∧ ∀ m < k, bytes (z.1.val[m]!).val = read S (136 * m) 136) _ _ _ _ (by simp) ⟨lv, hst, by simp⟩ ?_ ?_
    · rintro m it it' ⟨o, t⟩ hm e ⟨a1, a2, a3⟩
      have hm : m.val < 320 := by simpa [lv] using hm
      dsimp only at a1 a2 a3
      simp only [nonce.on_cells_loop.body, e, bind_tc_ok]
      refine spec_bind (vec_write o m (by omega)) ?_
      rintro ⟨a, bk⟩ ⟨-, hb⟩
      simp only [Std.uncurry_apply_pair, lift, bind_tc_ok, Array.to_slice_mut]
      refine spec_bind (Mldsa.squeeze_spec t _ a2) ?_
      rintro ⟨t', z⟩ ⟨b1, b2, b3⟩
      have la : a.to_slice.val.length = 136 := by simp
      rw [la] at b1 b2 b3
      refine (spec_ok _).2 ⟨_, rfl, by simp [hb, a1], b3, fun k hk => ?_⟩
      dsimp only
      rw [hb, list_set _ _ _ _ (by omega)]
      split_ifs with c
      · rw [Array.from_slice_val _ _ b1, b2, c]
      · exact a3 k (by omega)
    · rintro it it' ⟨o, t⟩ e ⟨a1, -, a3⟩
      simp only [nonce.on_cells_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, a1, by simpa [lv] using a3⟩
  refine spec_bind vector_zero_spec fun z hz => spec_bind (parts_spec z) ?_
  rintro ⟨⟨s1, s2⟩, back⟩ ⟨p1, p2, p3⟩
  dsimp only at p1 p2 p3
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Gauss.sample_spec hs _ _ _ (by rw [deref_val]; exact lo) (p1 ▸ hz.1.1) (p2 ▸ hz.1.2)) ?_
  rintro ⟨good, o1, o2⟩ hd
  have ag := Gauss.agrees _ _ _ _ _ _ hd
  have es : Gauss.strings o.val = fun m => fix 136 (read S (136 * m.val) 136) := funext fun m => by rw [← ho m.val m.isLt]; rfl
  rw [deref_val, es] at ag
  dsimp only at hd ag
  simp only [Std.uncurry_apply_pair, ct.open, bind_tc_ok, ag]
  cases good
  · exact (spec_ok _).2 .none
  · obtain ⟨g1, g2⟩ := p3 o1 o2
    have hy : IsVec (2 ^ 21) (back (o1, o2)) (Gauss.flat 5 o1.val, Gauss.flat 6 o2.val) := by
      refine isVec_of ⟨by rw [g1]; exact hd.lengths.1, by rw [g2]; exact hd.lengths.2⟩ (by rw [pair, g1, g2]; rfl) (fun p => ?_) fun p => ?_
      · have := p.isLt
        exact (hd.one_le.2 _ (by omega) _ (by omega)).trans (by exact_mod_cast hd.one_le.1.le)
      · have := p.isLt
        exact (hd.two_le.2 _ (by omega) _ (by omega)).trans (by exact_mod_cast hd.two_le.1.le)
    simp only [if_true]
    refine spec_bind (image_spec ha (by decide) hy) fun w ⟨w1, w2, w3⟩ => (spec_ok _).2 (.some ⟨hy, w1, fun p hp => ?_, fun p _ => ?_⟩)
    · exact (entry_fqs w2 hp).symm.trans (congrArg (entry · p) w3)
    · rw [if_pos hL]; exact entry_lt _ p
theorem draw_spec (hX : Computes φ) {x : group.Group} {g : Group} (hg : IsGroup x g) {l : link.Link} {G : Link} (hl : IsLink l G)
    (toss : Array U8 64#usize) (j : U16) : nonce.draw x l toss j ⦃ r =>
      Option.Rel (IsNonce g.τ.row) r (nonce φ g.τ.row g.A G (bytes toss.val) j.val) ⦄ := by
  have hs := sampler_spec hg.terms.row
  rw [hg.tables.1, spec_ok] at hs
  obtain ⟨B, -, hB⟩ := hg.matrix.2
  unfold nonce.draw Ogive.nonce
  rcases e : x.sampler with s | ⟨s, y⟩ <;> rw [e] at hs
  · rw [if_pos hs.1]; exact on_cells_spec hX ⟨B, hB⟩ hs.1 hs.2 hl toss j
  · rw [if_neg hs.1]
    refine spec_bind (on_grid_spec' hX ⟨B, hB⟩ hg.terms.row.1 hs.1 hs.2.1 hs.2.2 hl toss j) ?_
    rintro ⟨o, _⟩ h
    exact (spec_ok _).2 h
end Refine.Ogive
