import Refine.GlazeJoined.Proof.Relation.Total
import Refine.GlazeJoined.Proof.Relation.Transcript
import Refine.GlazeJoined.Proof.Setup
/-! # One combination of all laws of a block -/
noncomputable section
namespace Refine.GlazeJoined.Rel
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open ControlFlow Glaze.Argument
attribute [local irreducible] Glaze.Runs

theorem from_at {n f} (v : Slice Fp) (h : Has v.val n f) (k : Usize) (hk : k.val ≤ n) :
    core.slice.index.SliceIndexRangeFromUsizeSlice.index ⟨k⟩ v ⦃ r => Has r.val (n - k.val) fun i => f (k.val + i) ⦄ := by
  have := h.length
  step as ⟨r, hr⟩
  rw [hr]; simpa using h.drop k.val
theorem four_at (a : Fours) (h : Words a.val) (j : Usize) (hj : j.val < 4) : Array.index_usize a j ⦃ x => Canon x ∧ fp x = fourOf a ⟨j.val, hj⟩ ⦄ := by
  step as ⟨x, hx⟩
  have : j.val < a.val.length := by simpa using hj
  exact ⟨hx ▸ h _ (List.getElem_mem _), by simp [hx, fourOf, Glaze.four, List.getElem?_eq_getElem this]⟩
theorem row_at {U : Upsilon} (hU : RowWords U) (j : Usize) (hj : j.val < 4) :
    Array.index_usize U j ⦃ a => Has a.val (128#usize).val (((rowsOf U)[j.val]!).getD · 0) ⦄ := by
  step as ⟨a, ha⟩
  have := row_holds hU (j := j.val) (by simpa using hj)
  rw [ha]; exact Has.of_holds' this (by rw [← this.length]; simp)
theorem square_spec {l L} (h : LayoutIs l L) (p : Usize) (hp : L.bits ≤ p.val) : relation.square l p ⦃ r => r.val = p.val - (L.bits / 17 - 32) * 17 ⦄ := by
  unfold relation.square
  have w := h.block.width; have b := (spots h.known).bits
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, pm, -⟩ := places_val
  step with bits_at_spec' h as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  rw [w] at h1 h3
  have : i3.val + 1 ≤ i1.val ∧ i1.val ≤ 40 := by omega
  step as ⟨i4, h4⟩
  step as ⟨k, hk⟩
  rw [if_neg (by scalar_tac)]
  have : k.val * l.block.width.val ≤ 100 := by rw [w]; omega
  step as ⟨i5, h5⟩
  rw [w] at h5
  have : i5.val ≤ p.val := by omega
  step as ⟨r, hr⟩
  omega

variable {L : Layout} {s : relation.Statement} (hs : InputOk s L) (g : Slice Fp) {γ : ℕ → F} (hg : Has g.val (364 + L.rows) γ)
include hs hg
theorem links_loop (out : argument.Sum) {G : Law} (ho : Holding L out G) : let x := input s
    relation.sum_loop0 ⟨0#usize, 4#usize⟩ s g out ⦃ s' o => s' = s ∧ Holding L o (G +
      (∑ j : Fin 4, γ (356 + j) • (entry (529 + j) + ∑ p ∈ range 4, x.lambda[p]! j • entry (264 + p) - const (x.link j)) +
        ∑ j : Fin 4, γ (360 + j) • (entry (128 + j) + ∑ i ∈ range 128, (x.upsilon[j.val]!).getD i 0 • entry i - const (x.tie j)))) ⦄ := by
  intro x
  unfold relation.sum_loop0
  obtain ⟨-, w2, w3, w4⟩ := words_of hs
  obtain ⟨pk, pn, -, -, -, -, pe, -, -, -, -, -, pm, -⟩ := places_val
  obtain ⟨-, -, k3, k4, -⟩ := constants
  let d (j : ℕ) : Law := γ (356 + j) • (entry (529 + j) + ∑ p ∈ range 4, x.lambda[p]! (Fin.ofNat 4 j) • entry (264 + p) - const (x.link (Fin.ofNat 4 j))) +
    γ (360 + j) • (entry (128 + j) + ∑ i ∈ range 128, (x.upsilon[j]!).getD i 0 • entry i - const (x.tie (Fin.ofNat 4 j)))
  refine spec_mono (law_loop (Holding L) (fun o => (s, o)) _ G d _ out ho ?_ ?_) ?_
  · intro j it it' w g' hj e q
    have hj : j.val < 4 := hj
    have fj : Fin.ofNat 4 j.val = ⟨j.val, hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
    simp only [relation.sum_loop0.body, e, bind_tc_ok, k3, k4, relation.sum_loop0_loop0, relation.sum_loop0_loop1]
    step as ⟨i1, h1⟩
    step with slice_get g i1 hg (by omega) as ⟨lk, cl, vl⟩
    step as ⟨i3, h3⟩
    step with slice_get g i3 hg (by omega) as ⟨ti, ct, vt⟩
    rw [h1] at vl; rw [h3] at vt
    step as ⟨i4, h4⟩
    step with vec_at w.lin i4 q.lin (by omega) as ⟨f, back, o⟩
    have := o.canon
    step as ⟨f1, c1, v1⟩
    have q := q.on_lin (p := 529 + j.val) ((show i4.val = 529 + j.val by omega) ▸ o.bump f1 _ c1 v1)
    step as ⟨i5, h5⟩
    step with vec_at _ i5 q.lin (by omega) as ⟨f2, back1, o1⟩
    have := o1.canon
    step as ⟨f3, c3, v3⟩
    have q := q.on_lin (p := 128 + j.val) ((show i5.val = 128 + j.val by omega) ▸ o1.bump f3 _ c3 v3)
    step with four_at s.link w4 j hj as ⟨f4, c4, v4⟩
    step as ⟨f5, c5, v5⟩
    step with four_at s.tie w3 j hj as ⟨f6, c6, v6⟩
    step as ⟨f7, c7, v7⟩
    step as ⟨f8, c8, v8⟩
    step with Glaze.add_assign_spec w.target f8 q.canon c8 as ⟨f9, c9, v9⟩
    have q := q.on_target c9 v9
    refine spec_bind (bump_loop (fun v : Fps => v.val) _ _ _ (fun p => fp lk * x.lambda[p]! ⟨j.val, hj⟩) (264 + ·) 4#usize _ q.lin ?_ ?_) fun v2 h2 => ?_
    · intro p it it' w g hp e hw
      have hp : p.val < 4 := hp
      simp only [relation.sum_loop0_loop0.body, e, bind_tc_ok]
      step as ⟨i, hi⟩
      step with vec_at w i hw (by omega) as ⟨f, back, o⟩
      have := o.canon
      step as ⟨a1, ha⟩
      step with four_at a1 (fun y m => w2 y (List.mem_flatMap.2 ⟨_, ha ▸ List.getElem_mem _, m⟩)) j hj as ⟨u, cu, vu⟩
      step as ⟨u2, c2, v2⟩
      step as ⟨u3, c3, v3⟩
      have : x.lambda[p.val]! = fourOf a1 := by
        show (s.lambda.val.map fourOf)[p.val]! = _
        rw [getElem!_pos (List.map _ _) _ (by simpa using hp), List.getElem_map, ha]
      exact ⟨_, rfl, (show i.val = 264 + p.val by omega) ▸ o.bump u3 _ c3 (by rw [v3, v2, vu, this])⟩
    · intro it it' w e
      simp [relation.sum_loop0_loop0.body, e]
    have q := q.on_lins h2
    refine spec_bind (bump_loop (fun v : Fps => v.val) _ _ _ (fun i => fp ti * (x.upsilon[j.val]!).getD i 0) id 128#usize _ q.lin ?_ ?_) fun v3 h3 => ?_
    · intro p it it' w g hp e hw
      have hp' : p.val < 128 := hp
      simp only [relation.sum_loop0_loop1.body, e, bind_tc_ok]
      step as ⟨i, hi⟩
      step with vec_at w i hw (by omega) as ⟨f, back, o⟩
      have := o.canon
      step with row_at hs.2.1 j hj as ⟨a1, ha⟩
      step with array_get a1 p ha hp as ⟨u, cu, vu⟩
      step as ⟨u2, c2, v2⟩
      step as ⟨u3, c3, v3⟩
      exact ⟨_, rfl, (show i.val = id p.val by simp; omega) ▸ o.bump u3 _ c3 (by rw [v3, v2, vu]; rfl)⟩
    · intro it it' w e
      simp [relation.sum_loop0_loop1.body, e]
    refine (spec_ok _).2 ⟨_, rfl, (q.on_lins h3).of_eq ?_⟩
    simp only [d, fj, v8, v5, v7, v4, v6, vl, vt, id, mul_smul, ← smul_sum, show (4#usize).val = 4 from rfl, show (128#usize).val = 128 from rfl]
    rw [const_smul (x.link _), const_smul (x.tie _)]
    show _ = g' + (_ • (_ + _ - fourOf s.link ⟨j.val, hj⟩ • _) + _ • (_ + _ - fourOf s.tie ⟨j.val, hj⟩ • _))
    module
  · intro it it' w e
    simp [relation.sum_loop0.body, e]
  · rintro _ ⟨o, rfl, q⟩
    refine ⟨rfl, q.of_eq ?_⟩
    rw [show (4#usize).val = 4 from rfl, sum_range, ← sum_add_distrib]
    simp only [d, Fin.ofNat_val_eq_self]
variable {m ctx M} (hm : SentIs m L ctx M)
include hm
theorem tests_loop (out : argument.Sum) {G : Law} (ho : Holding L out G) : relation.sum_loop1 ⟨0#usize, m.z.len⟩ m.z g out ⦃ o =>
    Holding L o (G + ∑ j ∈ range L.rows, γ (364 + j) • (entry (533 + j) - const (M.z[j]! : ℤ))) ⦄ := by
  unfold relation.sum_loop1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, py, -⟩ := places_val
  have k5 := constants.2.2.2.2
  have r := (rows_of hs.1).1
  have lz : m.z.val.length = L.rows := by rw [← hm.z.2.1, ← hm.z.1, ints_length]
  refine spec_mono (law_loop (Holding L) id _ G (fun j => γ (364 + j) • (entry (533 + j) - const (M.z[j]! : ℤ))) _ out ho ?_ ?_) ?_
  · intro j it it' w g' hj e q
    have hj : j.val < m.z.val.length := by simpa using hj
    have : j.val < 82 := by omega
    simp only [relation.sum_loop1.body, e, bind_tc_ok, k5]
    step as ⟨i, hi⟩
    step with vec_at w.lin i q.lin (by omega) as ⟨f, back, o⟩
    have := o.canon
    step as ⟨i2, h2⟩
    step with slice_get g i2 hg (by omega) as ⟨f1, c1, v1⟩
    step as ⟨f2, c2, v2⟩
    have q := q.on_lin (p := 533 + j.val) ((show i.val = 533 + j.val by omega) ▸ o.bump f2 _ c2 v2)
    step as ⟨i4, h4⟩
    step with slice_get g i4 hg (by omega) as ⟨f3, c3, v3⟩
    step as ⟨z, hz⟩
    have vz : z.val = M.z[j.val]! := by rw [← hm.z.1, ints, getElem!_pos (List.map _ _) _ (by simpa using hj), List.getElem_map, hz]
    step with Glaze.from_i64_spec z (lt_of_le_of_lt (hm.z.2.2 _ (hm.z.1 ▸ List.mem_map_of_mem (hz ▸ List.getElem_mem _))) (by norm_num)) as ⟨f4, c4, v4⟩
    step as ⟨f5, c5, v5⟩
    step with Glaze.add_assign_spec w.target f5 q.canon c5 as ⟨f6, c6, v6⟩
    refine ⟨_, rfl, (q.on_target c6 v6).of_eq ?_⟩
    rw [v5, v3, v4, v1, h2, h4, vz, const_smul ((M.z[j.val]! : ℤ) : F)]
    module
  · intro it it' w e
    simp [relation.sum_loop1.body, e]
  · rintro o' ⟨o, e, q⟩
    obtain rfl : o = o' := e.symm
    simpa [lz] using q
theorem bits_loop (lin quad : Fps) (t : Fp) {G : Law} (ho : Parts lin.val quad.val t 49 L.pairs G) (on : Std.Array Fp 215#usize) {B : ℕ → F} (hb : Has on.val 215 B) :
    relation.sum_loop2 ⟨0#usize, relation.BITS⟩ s m.flips g lin quad t on ⦃ a b c => Parts a.val b.val c 49 L.pairs
      (G + (∑ i ∈ range 215, γ i • (times (L.bits + i) (L.bits + i) - entry (L.bits + i)) + lifted (bitAt L M) B)) ⦄ := by
  unfold relation.sum_loop2
  have pb := places_val.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have sp := spots hs.1.known
  have cnt := sp.count; have bt := sp.bits
  have lf : m.flips.val.length = 215 := by rw [← hm.flips.2.1, ← hm.flips.1, nats_length]
  rw [← bits_eq, show range 215 = range relation.BITS.val by rw [pb]]
  refine spec_mono (law_loop (fun (w : Fps × Fps × Fp) g => Parts w.1.val w.2.1.val w.2.2 49 L.pairs g) id _ G (fun i => γ i • times (L.bits + i) (L.bits + i) +
    (B i - B i * (M.flips[i]! : ℕ) - B i * (M.flips[i]! : ℕ) - γ i) • entry (L.bits + i) - (-(B i * (M.flips[i]! : ℕ))) • const 1) _ (lin, quad, t) ho ?_ ?_) ?_
  · rintro i it it' ⟨a, b, c⟩ g' hi e q
    rw [pb] at hi
    dsimp only at q
    simp only [relation.sum_loop2.body, e, bind_tc_ok]
    step with bits_at_spec' hs.1 as ⟨i1, h1⟩
    have : i1.val ≤ 615 := by omega
    step as ⟨p, hp⟩
    step with square_spec hs.1 p (by omega) as ⟨i2, h2⟩
    step with quad_at sp.nodup b i2 q.quad (by omega) (L.bits + i.val, L.bits + i.val) (by rw [h2, hp, h1]; exact sp.last _ hi) as ⟨f1, back, c1, put⟩
    step with slice_get g i hg (by omega) as ⟨f2, c2, v2⟩
    step as ⟨f3, c3, v3⟩
    have q := q.on_quad (put f3 _ c3 v3)
    step with array_get on i hb hi as ⟨f4, c4, v4⟩
    step as ⟨d, hd⟩
    step as ⟨d', hd'⟩
    have vd : d'.val = M.flips[i.val]! := by
      rw [← hm.flips.1, nats, getElem!_pos (List.map _ _) _ (by simpa [lf] using hi), List.getElem_map, hd', ← hd]; simp
    step as ⟨f5, c5, v5⟩
    step as ⟨fl, cf, vf⟩
    step with vec_at a p q.lin (by omega) as ⟨f6, back1, o⟩
    have := o.canon
    step with array_get on i hb hi as ⟨f7, c7, v7⟩
    step as ⟨f8, c8, v8⟩
    step as ⟨f9, c9, v9⟩
    step with slice_get g i hg (by omega) as ⟨f10, c10, v10⟩
    step as ⟨f11, c11, v11⟩
    step as ⟨f12, c12, v12⟩
    have q := q.on_lin (p := L.bits + i.val) ((show p.val = L.bits + i.val by omega) ▸ o.bump f12 _ c12 v12)
    step with Glaze.sub_assign_spec c fl q.canon cf as ⟨f13, c13, v13⟩
    refine ⟨_, rfl, (q.on_target (a := -fp fl) c13 (by rw [v13, sub_eq_add_neg])).of_eq ?_⟩
    rw [v11, v9, v8, v7, v10, vf, v4, v5, vd, v2, add_assoc, add_sub_assoc]
  · rintro it it' ⟨a, b, c⟩ e
    simp [relation.sum_loop2.body, e]
  · rintro _ ⟨⟨a, b, c⟩, rfl, q⟩
    exact q

omit hg in
theorem sum_spec (hf : (input s).Formed) {su} (hu : SetupIs su L.block L.pairs) (c : Slice Fp) (hc : Has c.val 256 fun j => chal (input s) (zeta j)) (G : Slice I16)
    (hG : G.length = L.rows * 257) (Γ : List F) (hΓ : Holds g.val Γ ∧ Γ.length = 364 + L.rows) :
    relation.sum su s c G m g ⦃ o => SumIs o (mixed (laws L (input s) (ints G.val) M) Γ) L.block.rows L.pairs ⦄ := by
  unfold relation.sum
  have hg := Has.of_holds' hΓ.1 hΓ.2
  have sp := spots hs.1.known
  obtain ⟨r, rb, -⟩ := rows_of hs.1
  obtain ⟨-, k2, -, -, k5⟩ := constants
  have pn := places_val.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  simp only [k2, k5, bind_tc_ok, lift, Array.to_slice_mut]
  step with sum_new hu as ⟨o0, q0⟩
  rw [sumIs_iff, rb] at q0
  step with from_at g hg relation.NORMED (by omega) as ⟨g1, h1⟩
  rw [pn] at h1
  generalize hz : Array.repeat 215#usize glaze_proof.field.Fp.ZERO = z
  step with sum_shell_spec sp s hf g1 h1 o0 q0 z.to_slice (B := 0) (by rw [to_slice_val, ← hz, Array.repeat_val]; exact Has.zeros _) (by omega) as ⟨o1, b1, q1, a1⟩
  have fs (a : Std.Array Fp 215#usize) (b : Slice Fp) {B} (h : Has b.val 215 B) : (a.from_slice b).val = b.val := by
    rw [Array.from_slice_val _ _ h.length]
  step with sum_roots_spec sp s hf g hg o1 q1 (z.from_slice b1).to_slice (by rw [to_slice_val, fs _ _ a1]; exact a1) (by omega) c hc as ⟨o2, b2, q2, a2⟩
  step as ⟨i1, hi1⟩
  step with from_at g hg i1 (by omega) as ⟨g2, h2⟩
  rw [show i1.val = 353 by omega] at h2
  step with sum_score_spec sp s hf g2 h2 o2 q2 ((z.from_slice b1).from_slice b2).to_slice (by rw [to_slice_val, fs _ _ a2]; exact a2) (by omega) (words_of hs).1 as ⟨o3, b3, q3, a3⟩
  step with links_loop hs g hg o3 q3 as ⟨s', o4, e4, q4⟩
  step with tests_loop hs g hg hm o4 q4 as ⟨o5, q5⟩
  step with from_at g hg 364#usize (by simp) as ⟨g3, h3⟩
  rw [Nat.add_sub_cancel_left] at h3
  step with columns_at _ q5 as ⟨s9, back, c1, c2⟩
  step with add_columns_spec G g3 _ _ h3 ⟨by omega, hG.ge⟩ _ Glaze.one_canon s9 _ c1 as ⟨s10, c3⟩
  have q6 := c2 s10 _ c3
  rw [e4]
  step with bits_loop hs g hg hm _ _ _ q6 (((z.from_slice b1).from_slice b2).from_slice b3) (by rw [fs _ _ a3]; exact a3) as ⟨a, b, t, q7⟩
  rw [sumIs_iff, rb]
  refine q7.of_eq ?_
  have e1 := shell_eq (bitAt L M) (fun i => Γ.getD (215 + i) 0) (input s).shifts
  have e2 := roots_eq (bitAt L M) (Γ.getD · 0) (input s).row.b (input s).rotation (chal (input s))
  have e3 := score_eq (bitAt L M) (fun i => Γ.getD (353 + i) 0) (input s).row (input s).attempt (input s).score
  rw [mixed_laws, rows_sum, Glaze.one_fp, one_smul]
  simp only [turned, Nat.reduceAdd, Nat.add_zero] at e1 e2 e3 ⊢
  rw [← e1, ← e2, ← e3]
  simp only [lifted_add, lifted_zero, smul_sub (Γ.getD (364 + _) 0), smul_add (Γ.getD (364 + _) 0), sum_add_distrib, sum_sub_distrib]
  abel

end Refine.GlazeJoined.Rel
