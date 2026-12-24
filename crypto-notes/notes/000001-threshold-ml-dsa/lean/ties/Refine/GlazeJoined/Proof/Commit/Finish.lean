import Refine.GlazeJoined.Proof.Commit.Parts
/-! # The prover after the combinations -/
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
open Glaze.Argument (Sized taggedF taggedN Rows.push)
open Fips204 (integerToBits bytesToBits)
attribute [local irreducible] Glaze.Runs

variable (w64 : Words64) {su S pairs} (h : SetupIs su S pairs) (x : argument.Committed) (y : Held) (hx : HeldIs x S y)
include h hx
theorem back_spec (c : Slice U8) (hc : c.length ≤ 130) (pos : Slice Usize) (P : List ℕ) (e : nats pos.val = P)
    (g : P.length = S.positions ∧ P.Pairwise (· < ·) ∧ ∀ p ∈ P, p < 2 ^ 14) (out : argument.Writer) (b : List Bool) (hb : Wrote out b ∧ b.length < 2 ^ 32) :
    argument.back su c x pos out ⦃ w => Wrote w (b ++ bitsF (P.flatMap (openedAt S y)) ++
      bytesToBits ((wanted P).flatMap (sentNode cshake S (bytes c.val) y))) ⦄ := by
  unfold argument.back
  have fs := h.fine.facts
  have := fs.positions; have := fs.layers; have := fs.nodes
  obtain ⟨lc, v, ev, hv⟩ := hx.cap
  have hn : Nodes S v.val 512 ((cut S.hash 512 y.cap)[·]!) := .of ((cut_range ..).symm ▸ hv) fun i hi => cut_length lc hi
  have lp : pos.val.length = S.positions := by rw [← g.1, ← e]; simp
  step with hashers_spec h.fine h.p c (by omega) as ⟨hs, hh⟩
  step with open_spec h hh x.batch ⟨hx.lines, (polys_sized hx.sized).1⟩ hx.table pos
    ⟨by simp only [Slice.length]; omega, e ▸ g.2.1, fun p m => g.2.2 _ (e ▸ Glaze.Argument.mem_nats.1 m)⟩ v ev hn as ⟨cols, _, nodes, h1, h2⟩
  rw [e] at h1 h2
  have h1 : Holds cols.val (P.flatMap (openedAt S y)) := by
    convert h1 using 2
    funext p
    refine List.flatMap_congr fun k hk => List.map_congr_left fun r hr => ?_
    have := below (List.mem_range.1 hk) (show r < S.layer by have := fs.layer; have := List.mem_range.1 hr; omega)
    rw [Sealed.polys, getD_halves, List.length_map, List.length_range, if_pos (fs.lines.1 ▸ this),
      List.getD_eq_getElem _ _ (by simpa [fs.lines.1] using this), List.getElem_map, List.getElem_range]
  have a := flat_size P (openedAt S y) (S.layers * 17) fun _ _ => by rw [openedAt, flat_list]; simp
  have : P.length * (S.layers * 17) ≤ 26 * 51 := Nat.mul_le_mul (by omega) (by omega)
  have := wanted_le S h.fine P g
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with writer_fps out hb.1 cols.deref _ (by simpa using h1) (by omega) as ⟨w1, hw⟩
  rw [flat_getD (wanted P) (0, 0)]
  exact write_nodes_spec fs nodes.deref (by rw [deref_val]; exact h2) su.p.digest h.p.hash w1 _ hw (by rw [List.length_append, bitsF_length]; omega)
include w64
theorem front_runs (offsets : Slice Fp) (off : ℕ → F) (ho : Holds offsets.val ((List.range (17 * S.rows)).map off)) (sums : Slice argument.Sum)
    (laws : List Law) (hs : SumsAre sums.val laws S pairs) {l T} (t : glaze_proof.hash.Transcript) (ht : After t.x l T) (out : argument.Writer)
    (b : List Bool) (hb : Wrote out b ∧ b.length < 2 ^ 30) : Runs (argument.front su x offsets sums t out) (frontOf cshake S pairs y off laws l T)
      fun r (z : Option (List Bool × Bytes)) => (r.1 = true ↔ z ≠ none) ∧ ∀ u, z = some u → After r.2.1.x l u.2 ∧ Wrote r.2.2 (b ++ u.1) := by
  unfold argument.front frontOf
  have fs := h.fine.facts
  have := usize_big
  have := fs.rows; have := fs.mixes; have := fs.degree; have := fs.points; have := h.inside.1
  have lq : su.pairs.val.length = pairs.length := by rw [← h.listed]; simp [pairsOf]
  have hp := Polys.of hx.polys ⟨hx.sized.rows, hx.sized.masks⟩
  have lp := List.Forall₂.length_eq hp.rows
  have := hp.count
  have ls := List.Forall₂.length_eq hs.2
  have := hs.1
  refine Glaze.Runs.step (spec_mono (domain_64 h) fun n en => Glaze.Runs.step (spec_mono (root_spec n 6 ⟨by omega, en⟩) fun w ⟨cw, _, ow⟩ => ?_))
  refine Glaze.Runs.step (spec_mono (witness_rows_spec h w ⟨cw, ow⟩ x y hx offsets off ho) fun rows hr => ?_)
  generalize hR : rowPoly S y.sealed off = R at hr
  have := hr.1
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  let G (p x : ℕ) := (R (pairs.getD p (0, 0)).1 * R (pairs.getD p (0, 0)).2).eval (fp w ^ x)
  refine Glaze.Runs.step (spec_mono (P₀ := fun r : Z Mat => Grid r.val.val pairs.length 64 G) ?_ fun prods hg => ?_)
  · unfold argument.front_loop0
    refine index_loop _ (fun k (r : Z Mat) => Grid r.val.val k 64 G) _ _ _ _ (by simp) Grid.nil ?_ ?_
    · rintro k it it' ⟨r⟩ hk e hr'
      have hk : k.val < su.pairs.val.length := by simpa using hk
      have := hr'.1
      dsimp only at *
      simp only [argument.front_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
      step as ⟨a, b, ez⟩
      have ew : pairs.getD k.val (0, 0) = (a.val, b.val) := by
        rw [List.getD_eq_getElem _ _ (by omega)]; simp only [← h.listed, pairsOf, List.getElem_map, ← ez]
      have ins := h.inside.2 (a.val, b.val) (by rw [← ew, List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _)
      dsimp only at ins
      step with domain_64 h as ⟨i3, _⟩
      step with domain_64 h as ⟨i4, e4⟩
      refine spec_bind (Pₘ := fun v : Fps => Fn v.val i4.val (G k.val)) ?_ fun v hv => ?_
      · unfold argument.front_loop0_loop0
        have fa := hr.2 a.val (by omega)
        have fb := hr.2 b.val (by omega)
        have := fa.length; have := fb.length
        refine push_loop _ _ _ _ rfl ?_ ?_
        · intro i it it' u hi e hu
          simp only [argument.front_loop0_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
          step as ⟨v2, e2⟩
          subst e2
          step as ⟨f, ef⟩
          step as ⟨v4, e4⟩
          subst e4
          step as ⟨f1, e1⟩
          obtain ⟨c1, d1⟩ := fa.get (i := i.val) (by omega)
          obtain ⟨c2, d2⟩ := fb.get (i := i.val) (by omega)
          rw [← ef] at c1 d1
          rw [← e1] at c2 d2
          step as ⟨m, c3, d3⟩
          step as ⟨u', eu⟩
          exact ⟨m, u', c3, by simp only [d3, d1, d2, G, ew, Polynomial.eval_mul], eu, rfl⟩
        · intro it it' u e
          simp [argument.front_loop0_loop0.body, e]
      · step as ⟨r', er⟩
        exact ⟨⟨r'⟩, rfl, er ▸ hr'.push (by rwa [e4] at hv)⟩
    · intro it it' r e hr'
      simp only [argument.front_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [lq] using hr'⟩
  let q (k : ℕ) := (List.range k).map (mixAt S pairs y off laws)
  have lsent (k : ℕ) : (mixAt S pairs y off laws k).length = S.degree := by simp [mixAt, coeffs]
  have lq' (k : ℕ) : (q k).flatten.length ≤ k * 60 := by
    simpa [q, List.flatMap_def] using flat_size (List.range k) (mixAt S pairs y off laws) 60 fun _ _ => by rw [lsent]; omega
  refine Glaze.Runs.step (spec_mono (P₀ := fun r : argument.Committed × argument.Writer × Z Mat => r.1 = x ∧
    Wrote r.2.1 (b ++ bitsF (q S.mixes).flatten) ∧ Rows r.2.2.val.val (q S.mixes)) ?_ ?_)
  · unfold argument.front_loop1
    refine index_loop _ (fun k (r : argument.Writer × Z Mat) => Wrote r.1 (b ++ bitsF (q k).flatten) ∧ Rows r.2.val.val (q k)) _ _ _ _ (by simp)
      ⟨by simpa [q, bitsF] using hb.1, .nil⟩ ?_ ?_
    · rintro k it it' ⟨o, ⟨r⟩⟩ hk e ⟨h1, h2⟩
      have hk : k.val < S.mixes := h.p.mixes ▸ hk
      have lr : r.val.length = k.val := by simpa [q] using List.Forall₂.length_eq h2
      have vr := h.p.rows
      have := lq' k.val
      dsimp only at *
      simp only [argument.front_loop1.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      step as ⟨s, es⟩
      have ss : SumIs s (laws.getD k.val 0) S.rows pairs := by
        rw [es, List.getD_eq_getElem _ _ (by omega)]; exact (List.forall₂_iff_get.1 hs.2).2 k.val (by omega) (by omega)
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      step as ⟨m, em⟩
      have hm := Rows.at hp.rows (i := i4.val) (by omega)
      have lm := hp.mask k.val hk
      rw [← em, show i4.val = S.rows + 1 + k.val by omega] at hm
      rw [List.getD_append_right _ _ _ _ (by have := hx.sized.rows.1; omega), hx.sized.rows.1, Nat.add_sub_cancel_left] at hm lm
      step with sent_poly_spec h w ⟨cw, ow⟩ R (hR ▸ rowPoly_degree fs hx.sized off) rows.val.deref prods.val.deref (by rw [deref_val]; exact hr) (by rw [deref_val]; exact hg)
        s _ ss m.deref _ ⟨by simpa using hm, lm⟩ as ⟨v, hv⟩
      have hv : Holds v.val (mixAt S pairs y off laws k.val) := by rwa [mixAt, hR]
      step as ⟨r', er⟩
      step as ⟨v', ev⟩
      have ev : v' = v := by simp [ev, er, ← lr]
      step with writer_fps o h1 v'.deref _ (by simpa [ev] using hv) (by rw [List.length_append, bitsF_length, lsent]; omega) as ⟨o', ho'⟩
      refine ⟨(o', ⟨r'⟩), rfl, ?_⟩
      simp only [q, List.range_succ, List.map_append, List.map_singleton, List.flatten_append, List.flatten_singleton, bitsF_append, er]
      exact ⟨by rwa [← List.append_assoc], Rows.push h2 hv⟩
    · rintro it it' ⟨o, r⟩ e hr'
      simp only [argument.front_loop1.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, rfl, h.p.mixes ▸ hr'⟩
  rintro ⟨x', o1, qs⟩ ⟨e1, h1, h2⟩
  dsimp only at e1 h1 h2 ⊢
  subst x'
  obtain ⟨a, ea, va⟩ := (works_at h.p).1
  refine Glaze.Runs.step (spec_mono (absorb_polys_spec t ht qs.val.deref _ (by simpa using h2)) fun t1 g1 => ?_)
  rw [ea, bind_tc_ok]
  refine Glaze.Runs.step (spec_mono (least_work w64 t1 g1 argument.POINTS "glaze-joined/points" (by unfold argument.POINTS; decide) a (by omega)) ?_)
  rintro o ⟨o1', o2⟩
  rw [va] at o1'
  rw [← o1']
  rcases o with _ | ⟨n, s⟩
  · exact Glaze.Runs.ok ⟨by simp, nofun⟩
  simp only [Option.map_some]
  refine Glaze.Runs.map (draw_points_runs h.fine h.p s (o2 _ rfl)) ?_
  rintro ⟨pts, _⟩ e he hpts
  have le := (points_good he).1
  have gm : Grid x.batch.matrix.val S.lines S.across fun i k => y.sealed.column S (i / S.layer * S.across + k) (i % S.layer) :=
    ⟨by simpa using List.Forall₂.length_eq hx.matrix, fun i hi => by
      have l : x.batch.matrix.val.length = S.lines := by simpa using List.Forall₂.length_eq hx.matrix
      have := Rows.at hx.matrix hi
      rwa [List.getD_eq_getElem _ _ (by simpa [l] using hi), List.getElem_map, List.getElem_range] at this⟩
  step with evals_spec h x.batch _ _ gm ⟨hx.more, hx.sized.more⟩ pts.deref e ⟨by simpa using hpts, le⟩ as ⟨v, m, hv, hm⟩
  have := lq' S.mixes
  have s1 := flat_size (List.range S.points) (fun i => S.sent.map (sumAt S y (e.getD i 0))) 128 fun _ _ => by
    have := fs.fit; simpa [Sizes.sent] using (List.length_filter_le _ _).trans (by simp; omega)
  have s2 := flat_size e (maskedAt S y) 78 fun _ _ => by
    rw [maskedAt, flat_list]; simpa using Nat.mul_le_mul fs.layers fs.positions.2
  rw [List.length_range] at s1
  step as ⟨i4, e4⟩
  have v4 : i4.val = n.val := by rw [e4]; simp
  step with writer_bits o1 h1 i4 32#u32 (by simp) (by rw [v4]; exact n.hBounds) (by rw [List.length_append, bitsF_length]; omega) as ⟨o2', w2⟩
  step with write_values_spec h v.deref (fun i => sumAt S y (e.getD i 0)) (by
    rw [deref_val, Flat, Fn, ← flat_list S.points S.columns fun i => sumAt S y (e.getD i 0), ← le, ← flat_getD e 0 fun z => (List.range S.columns).map (sumAt S y z)]; exact hv) o2' _ w2
    (by simp only [List.length_append, bitsF_length, bits_length, UScalar.ofNatCore_val_eq, q] at *; omega) as ⟨o3, w3⟩
  step with writer_fps o3 w3 m.deref (e.flatMap (maskedAt S y)) (by rw [deref_val]; exact hm)
    (by simp only [List.length_append, bitsF_length, bits_length, UScalar.ofNatCore_val_eq, q] at *; omega) as ⟨o4, w4⟩
  step with absorb_values_spec t1 g1 n v.deref m.deref _ _ (by rw [deref_val]; exact hv) (by rw [deref_val]; exact hm) as ⟨t2, g2⟩
  refine ⟨by simp, ?_⟩
  rintro _ ⟨⟩
  rw [← le, ← flat_getD e 0 fun z => S.sent.map (sumAt S y z), v4] at w4
  exact ⟨g2, by simpa only [List.append_assoc] using w4⟩
theorem finishes (c : Slice U8) (hc : c.length ≤ 130) (offsets : Slice Fp) (off : ℕ → F) (ho : Holds offsets.val ((List.range (17 * S.rows)).map off))
    (sums : Slice argument.Sum) (laws : List Law) (hs : SumsAre sums.val laws S pairs) {l T} (t : glaze_proof.hash.Transcript) (ht : After t.x l T)
    (out : argument.Writer) (b : List Bool) (hb : Wrote out b ∧ b.length < 2 ^ 30) :
    Runs (argument.finish su c x offsets sums t out) (finish cshake S (bytes c.val) pairs y off laws l T) fun r (z : Option (List Bool)) =>
      (r.1 = true ↔ z ≠ none) ∧ ∀ u, z = some u → Wrote r.2 (b ++ u) := by
  unfold argument.finish
  rw [finish_eq]
  refine Glaze.Runs.bind (front_runs w64 h x y hx offsets off ho sums laws hs t ht out b hb) ?_
  rintro ⟨k, t1, o1⟩ z hz ⟨h1, h2⟩
  dsimp only at h1 h2
  rcases z with _ | ⟨u, T'⟩
  · obtain rfl : k = false := by simpa using h1
    exact Glaze.Runs.ok ⟨by simp, nofun⟩
  obtain rfl : k = true := by simpa using h1
  obtain ⟨g1, w1⟩ := h2 _ rfl
  dsimp only at g1 w1
  have small : u.length ≤ 2 ^ 20 := (front_size h.fine hz).trans (by rcases h.fine with rfl | rfl | rfl | rfl <;> decide +kernel)
  obtain ⟨a, ea, va⟩ := (works_at h.p).2
  simp only [uncurry, if_true, ea, bind_tc_ok, backOf]
  refine Glaze.Runs.step (spec_mono (least_work w64 t1 g1 argument.POSITIONS "glaze-joined/positions" (by unfold argument.POSITIONS; decide) a
    (by omega)) ?_)
  rintro o ⟨o1', o2⟩
  rw [va] at o1'
  rw [← o1']
  rcases o with _ | ⟨n, s⟩
  · exact Glaze.Runs.ok ⟨by simp, nofun⟩
  simp only [Option.map_some, uncurry]
  refine Glaze.Runs.step ?_
  step as ⟨i1, e1⟩
  have v1 : i1.val = n.val := by rw [e1]; simp
  refine Glaze.Runs.step (spec_mono (writer_bits o1 w1 i1 32#u32 (by simp) (by rw [v1]; exact n.hBounds) (by rw [List.length_append]; omega))
    fun o2' w2 => ?_)
  refine Glaze.Runs.map (draw_positions_runs h.fine h.p s (o2 _ rfl)) ?_
  rintro ⟨pos, _⟩ P hP e
  refine spec_bind (back_spec h x y hx c hc pos.deref P (by rw [deref_val]; exact e) (positions_good hP) o2' _
    ⟨w2, by simp only [List.length_append, bits_length, UScalar.ofNatCore_val_eq]; omega⟩) fun o3 w3 => (spec_ok _).2 ⟨by simp, ?_⟩
  rintro _ ⟨⟩
  rw [v1] at w3
  simpa only [List.append_assoc, UScalar.ofNatCore_val_eq] using w3
omit w64 h hx in
theorem finish_size {H S ctx pairs y off laws l T u} (f : Fine S) (h : finish H S ctx pairs y off laws l T = some (some u)) :
    u.length + 8 * S.hash + 44 * (S.tests * S.span) ≤ S.fixedBits + 8 * (S.mostNodes * S.hash) := by
  rw [finish_eq] at h
  obtain ⟨z, e, h⟩ := Option.bind_eq_some_iff.1 h
  rcases z with _ | x
  · cases h
  have a := front_size f e
  have b := back_size f h
  simp only [Sizes.fixedBits, mul_add] at *
  omega

end Refine.GlazeJoined
