import Refine.Glaze.Proof.Draw
import Refine.Glaze.Proof.Pack
import Refine.Glaze.Proof.Start.Base
/-! # The attempts of Commit -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
open Start
namespace Start
theorem cellsOf_length (l : List (Std.Array U16 256#usize)) : (cellsOf l).length = l.length * 256 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have : (cellsOf (a :: l)) = nats a.val ++ cellsOf l := rfl
    rw [this, List.length_append, ih]; simp; omega

theorem draw_attempt_runs [Ext] {g K O ρ} (S : Premises g K O ρ) (hF : (keyOf K).Fits O (setting g)) (P : Pool) (toss) (x)
    (gk : Usize) (hx : P.fixed[gk.val]! = fixedOf x) (hρ : ρ.fixed (fixedOf x)) {d f i} (hd : Gives d f i) :
    Runs (session.draw_attempt g K toss x gk d) (P.attempt O (keyOf K) (bytes toss.val) f gk.val i) fun r y =>
      (latentOf r.1.latent, nonceOf r.1.nonce) = y.1 ∧ Gives r.2 f y.2 ∧ r.1.nonce.cells.length = (setting g).k ∧
        ∀ v ∈ cellsOf r.1.nonce.cells.val, v < 2 ^ (setting g).bits := by
  unfold session.draw_attempt Pool.attempt
  refine Runs.step (spec_mono (toss_of_spec S.words toss K.id gk) ?_)
  rintro sh ⟨e1, l1, l2⟩
  simp only [lift, bind_tc_ok]
  have := S.computes.expand toss.to_slice K.id gk (by simp)
  rw [to_slice_val] at this
  refine Runs.bind this ?_
  rintro rot _ hr rfl
  have hrot := S.shaped.expand _ _ _ _ hr
  have := S.computes.latent d f i x sh rot hd hρ hrot l1 l2
  rw [e1, ← hx, ← S.computes.H] at this
  refine Runs.bind this ?_
  rintro ⟨lat, d1⟩ ⟨y, j⟩ hy ⟨rfl, hd1⟩
  have hl := S.shaped.latent _ _ _ _ _ (hx ▸ hρ) hrot _ hy
  have hg : lat.g.val.length = 257 := by simpa [latentOf] using (S.shaped.radius _ hl).1
  have hN : ring.N.val = 256 := by simp [ring.N]
  simp only [uncurry_apply_pair]
  refine Runs.step ?_
  step as ⟨g0, eg⟩
  have := S.computes.nonce hF d1 f j (latentOf lat) g0 hd1 hl (by simp [eg, latentOf, ints, hN, List.slice, List.map_take])
  refine Runs.bind this ?_
  rintro ⟨n, d2⟩ ⟨z, m⟩ hz ⟨rfl, hd2⟩
  obtain ⟨-, -, h3, h4⟩ := S.shaped.nonce _ _ _ hl _ hz
  refine Runs.ok ⟨rfl, hd2, ?_, h4⟩
  simp only [nonceOf, cellsOf_length, Setting.cells] at h3
  simp only [alloc.vec.Vec.length]
  omega

/-- The padded cells of attempt k. -/
def padded (O : Outside) (Γ : Setting) (κ : Key) (id : Bytes) (b : ℕ) (seed : Bytes) (drawn : List (Latent × Nonce)) (k : ℕ) : Bytes :=
  pack Γ.bits (List.zipWith (fun c r => (c + r) % 2 ^ Γ.bits) drawn[k]!.2.cells (cellPad O.H id κ.id b seed k Γ.cells Γ.bits))

theorem commit_loop_runs [Ext] {g K O ρ} (S : Premises g K O ρ) {p} (h : Held g K O ρ p) (toss id) (b : Usize)
    (hb : b.val < p.blocks.val) (hl : Live (setting g) ρ (poolOf p) b.val) {d f} (hd : Gives d f 32) (pad) (out : Vec U8)
    (ho : out.length = 64) (drawn : Vec session.Drawn) (hdr : drawn.val = []) (k : Usize) (hk : k.val = (setting g).k) :
    Runs (session.Pool.commit_loop K ⟨0#usize, g.per_block⟩ p.fixed toss g.row.format g.row.t g.row.n g.row.signers
        g.row.widths g.row.dev1 g.row.dev2 g.row.b g.row.level g.row.chain g.row.cell_bits g.row.per_block g.row.number g.row.dev0 g.row.bar g.derived
        g.public g.steering g.samplers g.proof g.per_block g.centre g.«name» K.id K.share K.scale K.tested K.pairs K.set K.group K.list id b d pad out drawn k)
      ((List.range (setting g).perBlock).foldlM (fun (x : List (Latent × Nonce) × ℕ) k =>
        ((poolOf p).attempt O (keyOf K) (bytes toss.val) f (b.val * (setting g).perBlock + k) x.2).map
          fun y => (x.1 ++ [y.1], y.2)) ([], 32))
      fun r y => drawnOf r.2.val = y.1 ∧ text r.1 = text out ++ (List.range (setting g).perBlock).flatMap
        (padded O (setting g) (keyOf K) (bytes id.val) b.val (bytes pad.val.val) y.1) := by
  have hw := S.words
  have hmax := hw.max
  have G := h.good
  have hpb : g.per_block.val ≤ 2 ^ 10 := S.group.perBlock
  have hbl : p.blocks.val < 2 ^ 16 := G.blocks.2.1
  have hfx : p.fixed.val.length = p.blocks.val * g.per_block.val := by
    have := G.attempts.2.1; rw [G.attempts.1] at this; simpa [poolOf, setting] using this
  have hbits : 1 ≤ g.row.cell_bits.val ∧ g.row.cell_bits.val ≤ 15 := S.group.bits
  have hk8 : k.val ≤ 8 := by have := setting_kl g; omega
  unfold session.Pool.commit_loop
  rw [List.range_eq_range']
  refine Runs.index_loop _ _ (fun n s t => t.1.length = n ∧ Gives s.1 f t.2 ∧ drawnOf s.2.2.val = t.1 ∧ s.2.1.length ≤ 64 + n * 4096 ∧
    text s.2.1 = text out ++ (List.range' 0 n).flatMap
      (padded O (setting g) (keyOf K) (bytes id.val) b.val (bytes pad.val.val) t.1)) _ 0#usize g.per_block _ ([], 32) (by simp)
    ⟨rfl, hd, by simp [hdr, drawnOf], by simp [ho], by simp⟩ ?_ ?_
  · rintro i it it' ⟨d1, o1, dr⟩ ⟨xs, j⟩ - hi e ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5 ⊢
    simp only [session.Pool.commit_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    have hlt : b.val * g.per_block.val + i.val < p.blocks.val * g.per_block.val := by nlinarith
    have : p.blocks.val * g.per_block.val ≤ 2 ^ 16 * 2 ^ 10 := Nat.mul_le_mul hbl.le hpb
    refine Runs.step ?_
    step as ⟨i1, e1⟩
    refine Runs.step ?_
    step as ⟨gk, e2⟩
    refine Runs.step ?_
    step as ⟨x, ex⟩
    have egk : b.val * (setting g).perBlock + i.val = gk.val := by rw [e2, e1]; rfl
    have hx : (poolOf p).fixed[gk.val]! = fixedOf x := by
      rw [ex]; simp [poolOf, show gk.val < p.fixed.val.length by omega]
    rw [egk]
    refine Runs.map (draw_attempt_runs S G.fits (poolOf p) toss x gk hx (by rw [← hx, ← egk]; exact hl _ hi) h2) ?_
    rintro ⟨one, d2⟩ ⟨y, m⟩ - ⟨rfl, hd2, hc, hv⟩
    dsimp only at hd2 hc hv
    simp only [uncurry_apply_pair]
    step as ⟨a2, ea⟩
    step as ⟨pd, ep⟩
    have hpl : pd.val.length = k.val * 256 := by simpa [cellPad] using congrArg List.length ep
    step with put_cells_spec hw o1 one.nonce.cells.deref pd.deref k g.row.cell_bits hbits.1 hbits.2 hk8 (by simpa [hk] using hc)
      (by simpa using hpl) (by rw [deref_val]; exact hv) (by
        rw [deref_val, ep]; intro v hv; simp only [cellPad, List.mem_map] at hv
        obtain ⟨_, -, rfl⟩ := hv; exact Nat.mod_lt _ (by positivity)) (by omega) as ⟨o2, eo⟩
    step with clear_u16 pd
    have hdl : dr.val.length = i.val := by rw [← h1, ← h3]; simp [drawnOf]
    step as ⟨dr2, ed⟩
    refine ⟨_, rfl, by simp [h1], hd2, by simp [ed, drawnOf, ← h3], ?_, ?_⟩
    · have := congrArg List.length eo
      simp only [text, List.length_append, bytes_length, pack_length, List.length_zipWith, deref_val, nats_length, hpl] at this
      have hm : min (cellsOf one.nonce.cells.val).length (k.val * 256) * g.row.cell_bits.val ≤ 2048 * 15 :=
        Nat.mul_le_mul (by omega) hbits.2
      simp only [alloc.vec.Vec.length] at h4 ⊢
      omega
    · rw [eo, h5, List.range'_concat, List.flatMap_append, List.append_assoc]
      congr 2
      · refine List.flatMap_congr fun a ha => ?_
        have : a < xs.length := by simp at ha; omega
        simp [padded, List.getElem?_append_left this]
      · subst ea
        simp [padded, ← h1, ep, S.computes.H, nonceOf, setting, Setting.cells, keyOf, hk]
  · rintro it it' ⟨d1, o1, dr⟩ ⟨xs, j⟩ e ⟨h1, h2, h3, h4, h5⟩
    simp only [session.Pool.commit_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h3, h5⟩
end Start

end Refine.Glaze
