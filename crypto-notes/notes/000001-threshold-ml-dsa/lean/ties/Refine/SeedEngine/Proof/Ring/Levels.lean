import Refine.SeedEngine.Proof.Ring.Glue
import Refine.SeedEngine.Proof.Ring.Spread
/-! # The values of a level, the fold at a coin and the tested wires -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Polys.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof _root_.SeedEngine
open Finset hiding fold
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check.Proof
open Refine.SeedEngine.Batch.Check (upto blocks Parts Factor blend inSlot)
open Refine.SeedEngine.Batch.Check.Wide
open Refine.Mldsa (Gives read)
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}
variable {w n : ℕ} {val : W → ℕ} {P : Plan} {f : Folds} {s : store.Store}

variable (w64' : Words64) (A : Plain I w val) (hw : w ≤ 64) (h1 : 1 ≤ n) (hn : n ≤ w) (h64 : n < 64) (hf : RingFit n P f)
  {l : ℕ} {c : check.ring.Side W} {σ : Side (Lam n)} (hc : Carries n P f val l c σ)
include w64' A hw h1 hn h64 hf hc

theorem crossed_spec (hl : l < f.blocks.val.length) (hg : GroupsThere P f s l) (b : Usize) (hb : b.val = blocks f l) :
    check.ring.Side.crossed I c s b ⦃ p => let q := σ.main (seen n P s).points
      p.val.length = b.val * b.val ∧ Forms b.val (fun m k => rd (inL n val) p.val (m * b.val + k)) (cross q.xs q.ys (q.near (checkL n) b.val)) ⦄ := by
  have L := A.onL hn
  have h0 : f.blocks.val ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨-, b8⟩ := hb ▸ hf.blocks.1 l hl
  obtain ⟨-, -, -, -, ex, ey⟩ := Carries.folded hc h0 (seen n P s).points
  have := hc.lengths.2
  unfold check.ring.Side.crossed
  refine spec_bind (alloc.vec.Vec.is_empty_spec _ _) fun e he => ?_
  dsimp only
  rw [Carries.near hc h0, ex, ey, cross_crs, Carries.left hc h1 hg, Carries.right hc h1 hg]
  split
  · next k =>
    have k : c.entries.val = [] := by simpa [k] using he.symm
    refine spec_bind (zero_ev (x := genL n) L) fun a ha => spec_bind (mul_ok w64' b b (by nlinarith)) fun i ei => ?_
    refine spec_mono (copies_ok _ a (poly_clone L a) i) fun r er => ⟨by simp [er, ei], (forms_self _ _).congr fun m _ k' _ => ?_⟩
    rw [er, rd_replicate _ ha]
    simp [crs, k, leftAt, rd]
  · next k =>
    have k : c.entries.val ≠ [] := by simpa [k] using he.symm
    obtain ⟨rfl, g0⟩ := Carries.level hc k
    have b8 : b.val = 8 := hb.trans (hf.blocks.2 h0 g0)
    rw [b8]
    exact spec_mono (cross_spec w64' L (root_L n) c (Carries.powers hc h1) s (cnt P) k (by omega) fun e he => (Carries.named hc hg e he).2)
      fun r hr => ⟨hr.1, forms_of_pairs hr.2.1 hr.2.2⟩

theorem values_spec (hl : l < f.blocks.val.length) (hg : GroupsThere P f s l) (b : Usize) (hb : b.val = blocks f l) :
    check.ring.Side.values I c s b ⦃ d => IsLams n d (σ.values (seen n P s) b.val) ⦄ := by
  have L := A.onL hn
  have root := root_L n
  have h0 : f.blocks.val ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨b1, b8⟩ := hb ▸ hf.blocks.1 l hl
  obtain ⟨-, ex, ey, -, -, -⟩ := Carries.folded hc h0 (seen n P s).points
  have := hc.lengths.2
  have en := hc.ring.1
  unfold check.ring.Side.values
  refine spec_bind (crossed_spec w64' A hw h1 hn h64 hf hc hl hg b hb) fun p ⟨lp, form⟩ => ?_
  refine spec_bind (pairs_spec w64' L root c.x.deref c.y.deref b b1 b8 (by simp; omega)) fun sums ⟨ls, hs⟩ => ?_
  refine spec_bind (lend_vec p) ?_
  rintro ⟨p0, back⟩ ⟨e0, hback⟩
  refine spec_bind (join_spec w64' L root p0 sums.deref b b8 (e0 ▸ lp) (by simpa using ls)) fun p1 ⟨l1, hp1⟩ => ?_
  have form2 : Forms b.val (fun m k => rd (inL n val) (back p1).val (m * b.val + k)) (both (checkL n) (σ.main (seen n P s).points) b.val) :=
    (form.add (forms_tri _ _)).congr fun m hm k hk => by
      rw [hback, hp1 m hm k hk, e0]
      simp only [deref_val, hs m hm m hm, hs m hm k hk, hs k hk k hk, if_true, tri, cross_crs, Parts.far, ex, ey, getD_rd, List.length_map]
      split_ifs <;> ring
  subst en
  refine spec_bind (denominators_spec w64' A hw b c.n h1 hn (by omega)) fun under hu => spec_bind (zero_spec L) fun a ha => ?_
  refine zeros_ok L b (fun inner li _ => ?_) a ha
  refine spec_bind (mul_ok w64' _ b (by simp; omega)) fun i ei => spec_bind (sub_ok i _ (by simp at ei ⊢; omega)) fun i1 _ => ?_
  dsimp only
  have lp1 : (back p1).val.length = b.val * b.val := by rw [hback, l1]
  generalize back p1 = q at form2 lp1
  refine spec_bind (Pₘ := fun o => List.Forall₂ (IsL c.n.val) o.val
    ((List.range' 1 (b.val - 1)).map fun m => rd (inL c.n.val val) q.val (m * b.val + m))) ?_ fun o1 ho1 => ?_
  · unfold check.ring.Side.values_loop0
    refine index_loop _ (fun k (o : alloc.vec.Vec lam.Lam) => 1 ≤ k ∧ List.Forall₂ (IsL c.n.val) o.val
      ((List.range' 1 (k - 1)).map fun m => rd (inL c.n.val val) q.val (m * b.val + m))) _ _ _ _ (by simpa using b1) ⟨by simp, by simp⟩ ?_ ?_
    · rintro m it it' o hm e ⟨k, g⟩
      simp only [check.ring.Side.values_loop0.body, e, bind_tc_ok]
      refine place_ok w64' b8 hm hm.le fun j ej => spec_bind (vec_at q j (by rw [ej, lp1]; exact cell_lt hm hm)) fun t ht => ?_
      have := g.length_eq
      refine spec_bind (lam_of_spec A t c.n h64) fun r hr => spec_bind (push_ok w64' o r (by simp at this; omega)) fun o' eo => ?_
      refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
      rw [eo, show m.val + 1 - 1 = m.val - 1 + 1 by omega, List.range'_concat, List.map_append, show 1 + 1 * (m.val - 1) = m.val by omega]
      exact lams_push g (by dsimp only; rwa [← ej, ht.rd])
    · rintro it it' o e g
      simp only [check.ring.Side.values_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g.2⟩
  refine spec_bind (mul_ok w64' _ b (by simp; omega)) fun i2 e2 => spec_bind (sub_ok i2 _ (by simp at e2 ⊢; omega)) fun stop es => ?_
  have es : stop.val = 2 * b.val - 1 := by simp at e2 es; omega
  let F (m : ℕ) := ∑ j ∈ range b.val, lag (nodeL c.n.val) b.val j (nodeL c.n.val m) *
    ∑ k ∈ range b.val, lag (nodeL c.n.val) b.val k (nodeL c.n.val m) * rd (inL c.n.val val) q.val (j * b.val + k)
  refine spec_bind (Pₘ := fun o => List.Forall₂ (IsL c.n.val) o.2.val
    (((List.range' 1 (b.val - 1)).map fun m => rd (inL c.n.val val) q.val (m * b.val + m)) ++ (List.range' b.val (b.val - 1)).map F)) ?_ ?_
  · unfold check.ring.Side.values_loop1
    refine index_loop _ (fun k (o : alloc.vec.Vec (Poly W) × alloc.vec.Vec lam.Lam) => b.val ≤ k ∧ o.1.val.length = b.val ∧
      List.Forall₂ (IsL c.n.val) o.2.val (((List.range' 1 (b.val - 1)).map fun m => rd (inL c.n.val val) q.val (m * b.val + m)) ++
        (List.range' b.val (k - b.val)).map F)) _ _ _ _ (by omega) ⟨le_rfl, li, by simpa using ho1⟩ ?_ ?_
    · rintro m it it' ⟨inner, o⟩ hm e ⟨k, li, g⟩
      simp only [check.ring.Side.values_loop1.body, e, bind_tc_ok]
      refine spec_bind (lend_vec inner) ?_
      rintro ⟨i0, bk⟩ ⟨e0, hbk⟩
      refine spec_bind (at_node_spec w64' L root b8 under.deref q.deref i0 (by simpa using hu) (by simpa using lp1) (e0 ▸ li) m (by omega)) ?_
      rintro ⟨t, i1⟩ ⟨li', ht⟩
      have := g.length_eq
      refine spec_bind (lam_of_spec A t c.n h64) fun r hr => spec_bind (push_ok w64' o r (by simp at this; omega)) fun o' eo => ?_
      refine (spec_ok _).2 ⟨_, rfl, by omega, by rw [hbk]; exact li', ?_⟩
      dsimp only
      rw [eo, show m.val + 1 - b.val = m.val - b.val + 1 by omega, List.range'_concat, List.map_append,
        show b.val + 1 * (m.val - b.val) = m.val by omega, ← List.append_assoc]
      refine lams_push g ?_
      rw [inL, ht] at hr
      simp only [deref_val] at hr
      exact hr
    · rintro it it' ⟨inner, o⟩ e ⟨_, _, g⟩
      simp only [check.ring.Side.values_loop1.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rwa [show stop.val - b.val = b.val - 1 by omega] at g
  rintro ⟨inner, o2⟩ ho2
  refine spec_bind (wipe_polys L _) fun _ _ => spec_bind (wipe_polys L _) fun _ _ => spec_bind (wipe_polys L _) fun _ _ => ?_
  refine (spec_ok _).2 ⟨o2, rfl, ?_⟩
  convert ho2 using 1
  rw [Side.values, Parts.values, show 2 * b.val - 2 = b.val - 1 + (b.val - 1) by omega, ← List.range'_append_1, List.map_append,
    show 1 + (b.val - 1) = b.val by omega]
  congr 1 <;> refine List.map_congr_left fun m hm => ?_
  · have hm : m < b.val := by have := List.mem_range'_1.1 hm; omega
    rw [part_node (C := checkL c.n.val) (nodes_L h1) _ (by omega) hm, ← form2.1 m hm]
  · rw [part_at, ← form2.2]; rfl

omit hw h1 hf hc in
theorem open_spec {z : R} {m : ℕ} (L : Laws I φ) (root : modulusK x = 0) (c : check.ring.Side W) (hp : Powers φ x z m c.e c.powers.val)
    (cnt : ℕ → ℕ) (h0 : c.entries.val ≠ []) (hl : c.x.val.length + 256 * c.entries.val.length < 2 ^ 48) (hl' : c.y.val.length = c.x.val.length)
    (he : ∀ e ∈ c.entries.val, Named s m cnt c.weights.val.length e) (a : Slice (Poly W)) (ha : a.val.length = 8) :
    check.ring.Side.open I c s a ⦃ c' => let B := 256 * upto c.entries.val.length 8
      c'.n = c.n ∧ c'.e = c.e ∧ c'.powers = c.powers ∧ c'.z = c.z ∧ c'.others = c.others ∧ c'.entries.val = [] ∧ ∃ u v,
      c'.x.val = u ++ c.x.val ∧ c'.y.val = v ++ c.y.val ∧ u.length = B ∧ v.length = B ∧ ∀ k < B,
        rd (ev φ x) u k = ∑ j ∈ range 8, rd (ev φ x) a.val j * leftAt x (rd (ev φ x) c.weights.val) (pts z m cnt s) c.entries.val (j * B + k) ∧
        rd (ev φ x) v k = ∑ j ∈ range 8, rd (ev φ x) a.val j * rightAt (pts z m cnt s) c.entries.val (j * B + k) ⦄ := by
  have u8 := upto_le c.entries.val.length (b := 8) (by norm_num)
  have := big w64'
  unfold check.ring.Side.open
  refine spec_bind (ceil_ok _ _ (by simp)) fun i ei => ?_
  have ei : i.val = upto c.entries.val.length 8 := by simpa [upto] using ei
  refine spec_bind (mul_ok w64' _ _ (by simp; omega)) fun j ej => spec_bind (add_ok w64' _ _ (by simp at ej ⊢; omega)) fun len _ => ?_
  refine spec_bind (spread_out_spec w64' L root c hp s cnt h0 (by omega) he a ha _ _ rfl rfl) ?_
  rintro ⟨u, v⟩ ⟨lu, lv, huv⟩
  refine spec_bind (extend_spec' _ (poly_clone L) u c.x.deref (by simp; omega)) fun x2 ex => ?_
  refine spec_bind (extend_spec' _ (poly_clone L) v c.y.deref (by simp; omega)) fun y2 ey => ?_
  refine spec_bind (wipe_polys L _) fun _ _ => spec_bind (wipe_polys L _) fun _ _ => (spec_ok _).2 ?_
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, u.val, v.val, by simpa using ex, by simpa using ey, lu, lv, huv⟩

omit w64' A hw h1 hn h64 hf in
/-- A state with no group left. -/
theorem joined {c' : check.ring.Side W} {p : Parts (Lam n)} (h0 : f.blocks.val ≠ []) (e1 : c'.n = c.n) (e2 : c'.e = c.e) (e3 : c'.powers = c.powers)
    (e4 : c'.others = c.others) (e : c'.entries.val = []) (hx : p.xw = c'.x.val.map (inL n val)) (hy : p.yw = c'.y.val.map (inL n val))
    (hz : p.z = inL n val c'.z) (xs : p.xs = []) (ys : p.ys = []) (l1 : c'.x.val.length = c'.y.val.length) (l2 : 0 < c'.x.val.length)
    (l3 : c'.x.val.length < 2 ^ 48) : Carries n P f val (l + 1) c' ⟨fun _ => p, σ.others⟩ where
  ring := by rw [e1, e2, e3]; exact hc.ring
  lengths := ⟨l1, by simpa [e] using l3⟩
  entries := by simp [e]
  others := e4 ▸ hc.others
  main x := by
    dsimp only
    rw [if_neg h0, elW_eq]
    exact ⟨List.ne_nil_of_length_pos l2, hx, hy, hz, by simp [xs, leftLanes, e], by simp [ys, rightLanes, e]⟩

omit w64' A hw h1 hn h64 hf hc in
theorem blend_eq {T : Type} {g : T → R} {a u : List T} {y v : List R} {b B : ℕ} (ha : a.map g = y) (hb : y.length = b) (lu : u.length = B)
    (h : ∀ k < B, rd g u k = ∑ j ∈ range b, rd g a j * v.getD (j * B + k) 0) : blend y B v = u.map g :=
  ext_getD (by simp [lu]) fun k hk => by
    have hk : k < B := by simpa using hk
    rw [blend_getD _ _ hk, rd_getD, h k hk, hb, ← ha]
    exact sum_congr rfl fun j _ => by rw [rd_getD]

open Classical in
theorem fold_spec (hl : l < f.blocks.val.length) (hg : GroupsThere P f s l) (kept : Slice lam.Lam) (coin : lam.Lam)
    (hk : kept.val.length = 2 * blocks f l - 2) : check.ring.Side.fold I c s kept coin ⦃ r c' =>
      if Meets (nodeL n) (elL n coin) then r = false ∧ c' = c
      else r = true ∧ Carries n P f val (l + 1) c' (σ.fold (seen n P s) (blocks f l) (kept.val.map (elL n)) (elL n coin)) ⦄ := by
  have L := A.onL hn
  have root := root_L n
  have h0 : f.blocks.val ≠ [] := List.ne_nil_of_length_pos (by omega)
  obtain ⟨b1, b8⟩ := hf.blocks.1 l hl
  obtain ⟨x0, ex, ey, ez, exs, eys⟩ := Carries.folded hc h0 (seen n P s).points
  obtain ⟨l1, l2⟩ := hc.lengths
  have en := hc.ring.1
  subst en
  unfold check.ring.Side.fold
  refine spec_bind (div_ok _ _ (by simp)) fun i1 e1 => spec_bind (add_ok w64' i1 1#usize (by simp at e1 ⊢; omega)) fun b eb => ?_
  have eb : b.val = blocks f l := by simp at e1 eb; omega
  rw [← eb] at b1 b8 hk ⊢
  refine read_lam (x := genL c.n.val) L coin fun z hz => spec_bind (low_spec A z) fun k0 hk0 => spec_bind (is_nodeK_spec k0) fun b0 hb0 => ?_
  rw [← elL_ev] at hz
  rw [hk0 _ h1, ← meets_L h1, inL, hz] at hb0
  split
  · next k => exact (spec_ok _).2 (by simp [hb0.1 k])
  next k =>
  have nm : ¬ Meets (nodeL c.n.val) (elL c.n.val coin) := fun m => k (hb0.2 m)
  simp only [if_neg nm]
  refine spec_bind (denominators_spec w64' A hw b c.n h1 hn (by omega)) fun u1 hu1 => ?_
  refine spec_bind (basis_spec L root (b := b.val) (by omega) u1.deref (by simpa using hu1) z) fun near ⟨ln, hnear⟩ => ?_
  refine spec_bind (mul_ok w64' _ b (by simp; omega)) fun i2 e2 => spec_bind (sub_ok i2 _ (by simp at e2 ⊢; omega)) fun i3 e3 => ?_
  have e3 : i3.val = 2 * b.val - 1 := by simp at e2 e3; omega
  refine spec_bind (denominators_spec w64' A hw i3 c.n h1 hn (by omega)) fun u2 hu2 => ?_
  rw [e3] at hu2
  refine spec_bind (basis_spec L root (b := 2 * b.val - 1) (by omega) u2.deref (by simpa using hu2) z) fun far ⟨lf, hfar⟩ => ?_
  rw [hz] at hnear hfar
  refine spec_bind (at_coin_spec w64' L root c.z kept far.deref b1 hk (by simpa using lf)) fun z' hz' => ?_
  have hz' : inL c.n.val val z' = nextZ (checkL c.n.val) b.val (kept.val.map (elL c.n.val)) (elL c.n.val coin) (inL c.n.val val c.z) := by
    rw [inL, hz', nextZ, deref_val, hfar 0 (by omega)]
    simp only [rd_getD, elL_eq]
    congr 1
    exact sum_congr rfl fun m hm => by rw [hfar m (mem_Ico.1 hm).2, elL_eq]; rfl
  have basis : near.val.map (inL c.n.val val) = basisAt (checkL c.n.val) b.val (elL c.n.val coin) :=
    ext_getD (by simp [basisAt, ln]) fun j hj => by
      have hj : j < b.val := by simpa [ln] using hj
      rw [rd_getD, hnear j hj, basisAt, getD_range_map, if_pos hj]; rfl
  have one : ∑ m ∈ range b.val, rd (ev (num (Lam c.n.val) val) (genL c.n.val)) near.deref.val m = 1 := by
    rw [← sum_lag (nodes_L h1) b1 (by omega) (elL c.n.val coin), deref_val]
    exact sum_congr rfl fun m hm => hnear m (mem_range.1 hm)
  refine spec_bind (mix_spec w64' L root c.x near.deref b1 b8 (by simpa using ln) one (by omega)) fun v ⟨lv, hv⟩ => ?_
  refine spec_bind (mix_spec w64' L root c.y near.deref b1 b8 (by simpa using ln) one (by omega)) fun v1 ⟨lv1, hv1⟩ => ?_
  rw [← l1] at lv1 hv1
  rw [deref_val] at hv hv1
  have lb : (basisAt (checkL c.n.val) b.val (elL c.n.val coin)).length = b.val := by simp [basisAt]
  have bx := blend_eq basis lb lv (v := c.x.val.map (inL c.n.val val)) fun k hk => by simp only [rd_getD]; exact hv k hk
  have by' := blend_eq basis lb lv1 (v := c.y.val.map (inL c.n.val val)) fun k hk => by simp only [rd_getD]; exact hv1 k hk
  have x1 : 0 < c.x.val.length := List.length_pos_iff.2 x0
  have s1 := upto_pos x1 b1
  have s2 := upto_le c.x.val.length b1
  have near' := Carries.near hc h0 (seen c.n.val P s).points b.val
  simp only [Side.fold, next_joined, Parts.far, ex, ey, ez, exs, eys, List.length_map, bx, by', near', ← hz']
  refine spec_bind (alloc.vec.Vec.is_empty_spec _ _) fun e he => ?_
  split
  · next k =>
    have k : c.entries.val = [] := by simpa [k] using he.symm
    refine (spec_ok _).2 ⟨rfl, joined hc h0 rfl rfl rfl rfl k ?_ ?_ rfl rfl rfl (by simp [lv, lv1]) (by simp; omega) (by simp; omega)⟩ <;>
      simp [k, upto_zero b1, blend]
  next k =>
  have k : c.entries.val ≠ [] := by simpa [k] using he.symm
  obtain ⟨rfl, g0⟩ := Carries.level hc k
  have b8 : b.val = 8 := eb.trans (hf.blocks.2 h0 g0)
  have u8 := upto_le c.entries.val.length (b := 8) (by norm_num)
  have pw := Carries.powers hc h1
  refine spec_bind (open_spec w64' A hn h64 L root { c with x := v, y := v1, z := z' } pw (cnt P) k (by dsimp only; omega)
    (by dsimp only; omega) (fun e he => (Carries.named hc hg e he).2) near.deref (by simp [ln, b8])) ?_
  rintro c' ⟨e1, e2, e3, e4, e5, e6, u, u', eu, eu', lu, lu', huv⟩
  dsimp only at eu eu' lu lu' huv e4
  rw [deref_val] at huv
  rw [b8] at basis lb ⊢
  refine (spec_ok _).2 ⟨rfl, joined hc h0 e1 e2 e3 e5 e6 ?_ ?_ (by rw [e4]) rfl rfl (by simp [eu, eu']; omega) (by simp [eu]; omega)
    (by simp [eu]; omega)⟩
  · dsimp only
    rw [eu, List.map_append, blend_eq basis lb lu fun k hk => ?_]
    have := (huv k hk).1
    rwa [← Carries.left hc h1 hg] at this
  · dsimp only
    rw [eu', List.map_append, blend_eq basis lb lu' fun k hk => ?_]
    have := (huv k hk).2
    rwa [← Carries.right hc h1 hg] at this

omit w64' A hw h1 hn h64 hf hc in
theorem last_entry {σ : Side (Lam n)} (hc : Carries n P f val f.blocks.val.length c σ) (h0 : f.blocks.val ≠ []) (x : ℕ → List (Lam n)) :
    0 < c.x.val.length ∧ ((σ.main x).laid (checkL n) 1).X () 0 = rd (inL n val) c.x.val 0 ∧
      ((σ.main x).laid (checkL n) 1).Y () 0 = rd (inL n val) c.y.val 0 ∧ ((σ.main x).laid (checkL n) 1).Z () = inL n val c.z := by
  have e1 : c.entries.val = [] := by
    by_contra k
    exact h0 (List.eq_nil_of_length_eq_zero (Carries.level hc k).1)
  obtain ⟨x0, ex, ey, ez, e, -⟩ := Carries.folded hc h0 x
  have := first_entry (C := checkL n) (σ.main x) (by rw [e, leftLanes, e1]; rfl)
  exact ⟨List.length_pos_iff.2 x0, by rw [this.1, ex, rd_getD], by rw [this.2, ey, rd_getD], ez⟩

omit w64' hw h1 hn hf hc in
theorem left_spec (hc : Carries n P f val f.blocks.val.length c σ) (h0 : f.blocks.val ≠ []) (x : Seen (Lam n)) :
    check.ring.Side.left I c ⦃ d => IsLams n d (σ.left x) ⦄ := by
  obtain ⟨x0, eX, -⟩ := last_entry hc h0 x.points
  have en := hc.ring.1
  subst en
  unfold check.ring.Side.left
  refine spec_bind (vec_at c.x 0#usize (by simpa using x0)) fun a ha => spec_bind (lam_of_spec A a c.n h64) fun r hr => ?_
  simp only [lift, bind_tc_ok]
  refine (spec_ok _).2 ⟨_, rfl, ?_⟩
  rw [Side.left, eX, show rd (inL c.n.val val) c.x.val 0 = _ from ha.rd _]
  exact .cons hr .nil

omit hw h1 hc in
theorem tested_spec (hc : Carries n P f val f.blocks.val.length c σ) (ho : OpenThere P f s) :
    check.ring.Side.tested I c P f s ⦃ d => IsLams n d (σ.tested P f (seen n P s)) ⦄ := by
  have L := A.onL hn
  have root := root_L n
  have lo : c.others.val.length = f.further.val.length := by
    rw [← hc.others.2, ← List.length_map (f := elW n val), hc.others.1, List.length_map]
  have := hf.size.2
  rw [cap] at this
  have last := hf.last
  have en := hc.ring.1
  subst en
  unfold check.ring.Side.tested
  refine spec_bind (add_ok w64' _ _ (by simp; omega)) fun i1 _ => ?_
  split
  · next e =>
    rw [e] at last
    refine spec_bind (zero_ev (x := genL c.n.val) L) fun a ha => spec_bind (minus_ev (x := genL c.n.val) L a c.z) fun a1 ha1 => ?_
    refine spec_bind (lam_of_spec A a1 c.n h64) fun r hr => spec_bind (push_ok w64' _ r (by simp)) fun o eo => ?_
    have m := hc.main (seen c.n.val P s).points
    dsimp only at m
    rw [if_pos last, elW_eq] at m
    rw [inL, ha1, ha, zero_sub] at hr
    refine spec_bind (Pₘ := fun o' => List.Forall₂ (IsL c.n.val) o'.val (-inL c.n.val val c.z :: c.others.val.map (inL c.n.val val))) ?_
      fun o' ho' => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · unfold check.ring.Side.tested_loop
      refine index_loop _ (fun k (o' : alloc.vec.Vec lam.Lam) => List.Forall₂ (IsL c.n.val) o'.val
        (-inL c.n.val val c.z :: (c.others.val.take k).map (inL c.n.val val))) _ _ _ _ (by simp) (by simpa [eo] using hr) ?_ ?_
      · rintro j it it' o' hj e g
        have hj : j.val < c.others.val.length := by simpa using hj
        simp only [check.ring.Side.tested_loop.body, e, bind_tc_ok]
        have := g.length_eq
        refine spec_bind (vec_at c.others j hj) fun t ht => spec_bind (lam_of_spec A t c.n h64) fun r hr => ?_
        refine spec_bind (push_ok w64' o' r (by simp at this; omega)) fun o2 e2 => (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [e2, List.take_succ, show c.others.val[j.val]? = some t from ht, List.map_append, ← List.cons_append]
        exact lams_push g hr
      · rintro it it' o' e g
        simp only [check.ring.Side.tested_loop.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by simpa using g⟩
    · simp only [Side.tested, e, List.map_cons, ← m, ← hc.others.1, elW_eq]
      exact ho'
  · next a e =>
    obtain ⟨m, p⟩ := a
    rw [e] at last
    obtain ⟨h0, -, hp, pub⟩ := last
    dsimp only at hp pub ⊢
    rw [alloc.vec.Vec.index_slice_index]
    refine spec_bind (Batch.Proof.step_at p hp) fun st est => ?_
    subst est
    obtain ⟨u, eu⟩ := Option.isSome_iff_exists.1 pub
    obtain ⟨v, ev', v0⟩ := ho _ e u eu
    obtain ⟨x0, eX, eY, eZ⟩ := last_entry hc h0 (seen c.n.val P s).points
    have := hc.lengths.1
    obtain ⟨hu, ev2⟩ := List.getElem?_eq_some_iff.1 ev'
    simp only [eu]
    refine spec_bind (Batch.Proof.public_spec s u hu) fun d hd => spec_bind (Batch.Proof.dataL_spec d) fun t ht => ?_
    rw [hd, ev2, Batch.Proof.lsOf] at ht
    refine spec_bind (slice_at t 0#usize (by simpa [ht] using List.length_pos_iff.2 v0)) fun y hy => ?_
    refine read_lam (x := genL c.n.val) L y fun z hz => spec_bind (vec_at c.x 0#usize (by simpa using x0)) fun a ha => ?_
    refine spec_bind (minus_ev (x := genL c.n.val) L a z) fun a1 ha1 => spec_bind (lam_of_spec A a1 c.n h64) fun r1 hr1 => ?_
    refine spec_bind (push_ok w64' _ r1 (by simp)) fun o eo => spec_bind (vec_at c.y 0#usize (by simp; omega)) fun a2 ha2 => ?_
    refine spec_bind (times_spec L root z a2) fun a3 ha3 => spec_bind (minus_ev (x := genL c.n.val) L a3 c.z) fun a4 ha4 => ?_
    refine spec_bind (lam_of_spec A a4 c.n h64) fun r2 hr2 => spec_bind (push_ok w64' _ r2 (by simp [eo])) fun o2 eo2 => ?_
    have shown : ((seen c.n.val P s).publics u.val).getD 0 0 = inL c.n.val val z := by
      simp only [seen, ev', rd_getD]
      rw [← ht, show rd (elL c.n.val) t.val 0 = _ from hy.rd _, elL_ev, inL, hz]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [Side.tested, e, List.map_cons, List.map_nil, Triple.tested, if_true, eX, eY, eZ, eu, Option.elim, shown, eo2, eo,
      show rd (inL c.n.val val) c.x.val 0 = _ from ha.rd _, show rd (inL c.n.val val) c.y.val 0 = _ from ha2.rd _]
    rw [inL, ha1] at hr1
    rw [inL, ha4, ha3] at hr2
    exact .cons hr1 (.cons hr2 .nil)

end Refine.SeedEngine.Polys.Ring
