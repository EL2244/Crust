import Refine.SeedEngine.Proof.LargeDraw.Words
import Refine.SeedEngine.Proof.Draw.Spread
import Refine.SeedEngine.Proof.Draw.Keep
/-! # Regions of strings for the large prime -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.LargeDraw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Draw
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

theorem largeAt_cast (aes form κ s) :
    (largeAt aes form κ s : Large.Fp) = mended aes form κ (wordAt (longTape aes form κ) s) (2 * s) := by
  rw [largeAt, ZMod.natCast_mod]; rfl
theorem span_spec : draw.large.SPAN ⦃ r => r.val = 2 ^ 14 ⦄ := by
  unfold draw.large.SPAN draw.large.MOST
  step as ⟨r, hr⟩
  · rcases System.Platform.numBits_eq with e | e <;> simp [e]
  rw [hr, Nat.one_shiftLeft]
  rcases System.Platform.numBits_eq with e | e <;> simp [Usize.size, Usize.numBits, e]
/-- The sum for string s over the first n streams. -/
def sumAt (aes : Cipher) (form : keys.Long) (streams : List (Array U8 64#usize)) (y : ℕ → Large.Fp) (n s : ℕ) : Large.Fp :=
  ∑ i ∈ Finset.range n, y i * largeAt aes form (keyAt streams i) s

theorem run_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) {form} (streams : Slice (Array U8 64#usize)) (weights : Slice U64)
    {y : ℕ → Large.Fp} (hl : weights.val.length = streams.val.length) (hy : ∀ i < streams.val.length, Large.IsP weights.val[i]! (y i))
    (first blocks : Usize) (hb : first.val + blocks.val < 2 ^ 54) (reader : long.Reader) (hr : Reads reader form)
    (x : draw.large.Strings) (sums : Slice U128) {len : ℕ} (lx : x.val.val.length = len) (ls : sums.val.length = len) (h : 2 * blocks.val ≤ len) :
    draw.large.run form (streams, weights) (first, blocks) reader x sums ⦃ reader' x' sums' => Reads reader' form ∧ x'.val.val.length = len ∧
      sums'.val.length = len ∧ ∀ j < 2 * blocks.val, Large.IsP x'.val.val[j]! (sumAt aes form streams.val y streams.val.length (2 * first.val + j)) ⦄ := by
  have um := umax W
  have := streams.property
  unfold draw.large.run
  dsimp only
  step as ⟨count, hc⟩
  refine spec_bind (core.slice.Slice.fill.spec core.clone.CloneU128 sums 0#u128 ((spec_ok _).2 rfl)) fun s0 ⟨_, e0⟩ => ?_
  unfold draw.large.run_loop
  refine spec_bind (index_loop _ (fun i (z : long.Reader × draw.large.Strings × Slice U128) => Reads z.1 form ∧ z.2.1.val.val.length = len ∧
      z.2.2.val.length = len ∧ ∀ j < count.val, (z.2.2.val[j]!).val < (i % 2 ^ 14 + 1) * 2 ^ 113 ∧
        ((z.2.2.val[j]!).val : Large.Fp) = sumAt aes form streams.val y i (2 * first.val + j))
    (fun z => Reads z.1 form ∧ z.2.1.val.val.length = len ∧ z.2.2.val.length = len ∧ ∀ j < count.val,
      ((z.2.2.val[j]!).val : Large.Fp) = sumAt aes form streams.val y streams.val.length (2 * first.val + j)) _ _ _ (by simp)
    ⟨hr, lx, by simp [e0, ls], fun j hj => ?_⟩ ?_ ?_) ?_
  · dsimp only
    rw [e0, getElem!_pos (List.replicate _ _) j (by simp; omega), List.getElem_replicate]
    exact ⟨by show 0 < _; positivity, by rw [sumAt]; exact Nat.cast_zero⟩
  · rintro i it it' ⟨rd, z, s⟩ hi e ⟨g1, g2, g3, g4⟩
    dsimp only at g1 g2 g3 g4
    have hi : i.val < streams.val.length := by simpa using hi
    simp only [draw.large.run_loop.body, e, bind_tc_ok]
    step with at_spec streams i hi as ⟨key, hkey⟩
    step with pour_spec W A g1 key first blocks z (by omega) ⟨g2, by simp⟩ _ (keeps W _ _ _ len h) as ⟨rd', z1, q1, l1, q2⟩
    step with at_spec streams i hi as ⟨key', hkey'⟩
    rw [← hkey] at hkey'
    subst key'
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok,
      uncurry_apply_pair]
    step as ⟨a, back, a1, a2, a3⟩
    have a2 : a.val.length = count.val := a2
    step with mend_spec W A form key first a (by omega) (by omega) as ⟨m, lm, qm⟩
    have eb : (back m).val = z1.val.val.setSlice! 0 m.val := by rw [a3]
    have lb : (back m).val.length = len := by rw [eb, List.length_setSlice!, l1]
    step as ⟨b, b1, b2⟩
    have b2 : b.val.length = count.val := b2
    have qb : ∀ j < count.val, ((b.val[j]!).val : Large.Fp) = largeAt aes form (keyAt streams.val i.val) (2 * first.val + j) := fun j hj => by
      rw [b1, List.getElem!_slice _ _ _ _ (by omega), eb, List.getElem!_setSlice!_middle _ _ _ _ (by omega), Nat.zero_add, Nat.sub_zero,
        qm j (by omega), a1, List.getElem!_slice _ _ _ _ (by omega), Nat.zero_add, q2 j (by omega), largeAt_cast, keyAt, ← hkey]
      congr 2; omega
    step with at_spec weights i (by omega) as ⟨w, hw⟩
    have pw := hw ▸ hy _ hi
    have w49 : w.val < 2 ^ 49 := pw.1.trans (by rw [Large.P_eq]; norm_num)
    have lt : i.val % 2 ^ 14 < 2 ^ 14 := Nat.mod_lt _ (by norm_num)
    step with add_spec s b w w49 (by omega) (fun j hj => by have := (g4 j (by omega)).1; omega) as ⟨s1, l2, q3⟩
    have val : ∀ j < count.val, ((s1.val[j]!).val : Large.Fp) = sumAt aes form streams.val y (i.val + 1) (2 * first.val + j) := fun j hj => by
      rw [q3 j (by omega), Nat.cast_add, Nat.cast_mul, (g4 j hj).2, qb j hj, sumAt, sumAt, Finset.sum_range_succ, ← pw.2, Large.resP,
        mul_comm (w.val : Large.Fp)]
    step as ⟨i1, e1⟩
    step with span_spec as ⟨sp, hsp⟩
    simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, bind_tc_ok]
    split
    · step as ⟨c, back1, c1, c2, c3⟩
      have c2 : c.val.length = count.val := c2
      step with shorten_spec c as ⟨d, ld, qd⟩
      refine ⟨_, rfl, q1, lb, by simp [c3, l2, g3], fun j hj => ?_⟩
      dsimp only
      rw [c3, List.getElem!_setSlice!_middle _ _ _ _ (by omega), Nat.sub_zero, qd j (by omega), c1,
        List.getElem!_slice _ _ _ _ (by omega), Nat.zero_add, ZMod.natCast_mod]
      have : (s1.val[j]!).val % Large.P < 2 ^ 49 := (Nat.mod_lt _ Large.P_pos).trans (by rw [Large.P_eq]; norm_num)
      exact ⟨by omega, val j hj⟩
    · rename_i c
      have c : (i.val + 1) % 2 ^ 14 ≠ 0 := by simpa [e1, hsp] using c
      refine (spec_ok _).2 ⟨_, rfl, q1, lb, l2.trans g3, fun j hj => ⟨?_, val j hj⟩⟩
      have bv : (b.val[j]!).val < 2 ^ 64 := (b.val[j]!).hBounds
      have := Nat.mul_lt_mul'' bv w49
      have := (g4 j hj).1
      dsimp only
      rw [q3 j (by omega)]; omega
  · rintro it it' ⟨rd, z, s⟩ e ⟨g1, g2, g3, g4⟩
    simp only [draw.large.run_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, g2, g3, fun j hj => by simpa using (g4 j hj).2⟩
  rintro ⟨rd, z, s⟩ ⟨g1, g2, g3, g4⟩
  dsimp only at g1 g2 g3 g4
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, uncurry_apply_pair]
  step as ⟨a, back, a1, a2, a3⟩
  have a2 : a.val.length = count.val := a2
  step with reduce_spec a s (by omega) as ⟨m, lm, qm⟩
  have eb : (back m).val = z.val.val.setSlice! 0 m.val := by rw [a3]
  refine ⟨g1, by show (back m).val.length = _; rw [eb, List.length_setSlice!, g2], g3, fun j hj => ?_⟩
  show Large.IsP (back m).val[j]! _
  rw [eb, List.getElem!_setSlice!_middle _ _ _ _ (by omega), Nat.sub_zero, ← g4 j (by omega)]
  exact Large.isP_mod (qm j (by omega))

variable {aes : Cipher} {P : Plan} {k : keys.Keys} {u : Use} {rid : Bytes} {streams : List (Array U8 64#usize)}
/-- The weight of set number i. -/
def weightAt (k : keys.Keys) (i : ℕ) : Large.Fp := phi Large.pointP 0 (setAt k i) k.me.val
theorem phis_g (t s j U) : (phis t s j U).g = phi Large.pointP 0 U j := rfl
/-- A full part gives the points of its wire. -/
theorem put_spec (C : Ready P k u rid streams) {G : Region} (hu : G.stream = u) (h1 : G.unit = .Large) (h2 : G.family = .All)
    (p : draw.Part U64) (hw : p.wire.val < P.nodes.val.length) (n : Node) (en : n = node P p.wire.val) (hn : n.ring = .Large ∨ n.ring = .Large6)
    (hl : p.points.val.length = pieces n)
    (h : ∀ t < pieces n, Large.IsP p.points.val[t]! (sumAt aes k.terms.long streams (weightAt k) k.sets.val.length (2 * G.start.val + (p.at.val + t))))
    (s : store.Store) (hs : s.points.val.length = P.nodes.val.length) (b slot : ℕ) :
    draw.large.put P p s ⦃ s' => ∃ d, IsVec (deg P) (deg P) n.ring n.count.val d (total aes k rid G n p.at.val b id (phis P.terms slot k.me.val)) ∧
      s' = { s with points := s'.points } ∧ s'.points.val = s.points.val.set p.wire.val d ⦄ := by
  have all : inFamily k G = Finset.range k.sets.val.length := by simp [inFamily, h2, InFamily]
  have red : Large.RedP p.points.val := Large.redP_of fun t ht => (h t (hl ▸ ht)).1
  unfold draw.large.put
  refine spec_bind (node_at p.wire hw) ?_
  rintro _ rfl
  rw [← en, ringEq_eq, bind_tc_ok]
  rcases hn with hn | hn <;> simp only [pieces, hn] at hl h <;>
    simp only [total, hn, cellAt, h1, id, reduceCtorEq, decide_false, decide_true, Bool.false_eq_true, if_false, if_true, overSets_eq C hu, all]
  · step as ⟨_, back, _, hback⟩
    refine ⟨.Wide p.points, ⟨rfl, hl, red, List.ext_getElem (by rw [List.length_map, List.length_map, List.length_range, hl]) fun j j1 j2 => ?_⟩,
      by rw [hback, alloc.vec.Vec.set_val_eq]⟩
    have hj : j < p.points.val.length := by simpa using j1
    have := (h j (hl ▸ hj)).2
    rw [getElem!_pos p.points.val j hj] at this
    rw [List.getElem_map, List.getElem_map, List.getElem_range, this, sumAt]
    exact Finset.sum_congr rfl fun i _ => by rw [phis_g, weightAt]
  · step with Large.elementsP_spec as ⟨v, hv⟩
    rw [deref_val, hl, Nat.mul_div_cancel_left _ (by norm_num)] at hv
    step as ⟨_, back, _, hback⟩
    refine spec_bind (wipe_spec _ Refine.Mldsa.u64_returns p.points) fun _ _ => (spec_ok _).2 ?_
    have lv : v.val.length = n.count.val := by simpa using congrArg List.length hv
    have get : ∀ j (hj : j < v.val.length), Large.IsSix v.val[j] (∑ i ∈ Finset.range k.sets.val.length, Large.inSix (weightAt k i) *
        Large.sixFrom ((List.range 6).map fun c => largeAt aes k.terms.long (keyAt streams i) (2 * G.start.val + (p.at.val + 6 * j + c)))) :=
      fun j hj => by
      have e : v.val[j].val = (p.points.val.drop (6 * j)).take 6 := by
        have := congrArg (·[j]?) hv
        simpa [hj, lv ▸ hj] using this
      refine Large.isSix_of _ (fun c hc => by
        rw [e, show ((p.points.val.drop (6 * j)).take 6)[c]! = p.points.val[6 * j + c]! by simp [List.getElem!_eq_getElem?_getD, hc]]
        exact h _ (by omega)) ?_
      simp only [Large.sixFrom, Finset.mul_sum, sumAt, Large.inSix, map_sum, map_mul, map_natCast, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c hc => ?_
      rw [getElem!_pos (List.map _ _) c (by simpa using hc), List.getElem_map, List.getElem_range, mul_assoc, Nat.add_assoc p.at.val]
    refine ⟨.Large v, ⟨rfl, lv, fun a ha => ?_, List.ext_getElem (by simp [Large.elsSix, lv]) fun j j1 j2 => ?_⟩, rfl, by simp [hback]⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      exact (get j hj).1
    · simpa only [Large.elsSix, List.getElem_map, List.getElem_range, phis_g, weightAt] using (get j (by simpa [Large.elsSix] using j1)).2

/-- **draw** sets the points of the wires of region r. -/
theorem draw_spec (W : Words64) [X : Ext] (A : Aes X aes) (streams : Slice (Array U8 64#usize)) (C : Ready P k u rid streams.val) (r : Usize)
    (hr : r.val < P.regions.val.length) (L : LargeRegion P r.val) (hu : (region P r.val).stream = u) (wires : Slice Usize)
    (hw : nats wires.val = wiresOf P r.val) (reader : long.Reader) (rd : Reads reader k.terms.long) {s x} (h : Stands P s x) :
    draw.large.draw k P (r, wires) streams reader s ⦃ reader' s' => Reads reader' k.terms.long ∧
      Stands P s' (drawnOn aes P k rid (· = r.val) x) ⦄ := by
  have um := umax W
  obtain ⟨-, ⟨b1, b2⟩, -⟩ := C.ok.regions _ (region_mem hr)
  have b2 : (region P r.val).len.val < 2 ^ 32 := b2
  unfold draw.large.draw
  refine spec_bind (region_at r hr) ?_
  rintro _ rfl
  generalize eG : region P r.val = G at *
  step with weights_spec W C.fit as ⟨ws, lw, qw⟩
  step with chunk_spec rd true as ⟨chunk, hch⟩
  have ch : 0 < chunk.val ∧ chunk.val < 2 ^ 32 := by rw [hch]; cases k.terms.long <;> simp [chunkOf]
  refine spec_bind (core.num.Usize.div_ceil_spec _ 2#usize (by simp)) fun blocks hb => ?_
  have hb : blocks.val = (G.len.val + 1) / 2 := by simpa using hb
  refine spec_bind (Pₘ := fun (m : Usize) => m.val = min blocks.val chunk.val) (by split <;> simp only [spec_ok] <;> scalar_tac) fun m hm => ?_
  step as ⟨len, hlen⟩
  step with fromElem_spec core.clone.CloneU64 0#u64 rfl len as ⟨v, hv⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  step with fromElem_spec core.clone.CloneU128 0#u128 rfl len as ⟨v1, hv1⟩
  let g : ℕ → ℕ → U64 → Prop := fun _ t a => Large.IsP a (sumAt aes k.terms.long streams.val (weightAt k) k.sets.val.length (2 * G.start.val + t))
  step with parts_spec W C.ok core.marker.CopyU64 core.default.DefaultU64 rfl rfl wires hw (.inr (.inr L.1)) 1#usize (by simp) false g
    as ⟨all, M, S⟩
  rw [eG] at S
  generalize marks all.val = l at M S
  unfold draw.large.draw_loop0
  refine spec_bind (loop.spec_decr_nat (post := fun z => Reads z.1 k.terms.long ∧ ∃ next, Spread 1 false G.len.val g l (2 * blocks.val) next z.2.val)
    (fun z => blocks.val - z.2.1.val) (fun z => Reads z.1 k.terms.long ∧ z.2.1.val ≤ blocks.val ∧
    z.2.2.2.1.val.val.length = len.val ∧ z.2.2.2.2.1.val.val.length = len.val ∧
    Spread 1 false G.len.val g l (2 * z.2.1.val) z.2.2.1.val z.2.2.2.2.2.val) _ _ ?_ ⟨rd, by simp, by simp [hv], by simp [hv1], S⟩) ?_
  · rintro ⟨rd', a, next, z, sums, parts⟩ ⟨g1, g2, g3, g4, g5⟩
    dsimp only at g1 g2 g3 g4 g5
    simp only [draw.large.draw_loop0.body]
    split
    swap
    · rename_i c
      have c : ¬ a.val < blocks.val := c
      exact (spec_ok _).2 ⟨g1, _, (show a.val = blocks.val by omega) ▸ g5⟩
    rename_i c
    have c : a.val < blocks.val := c
    step with run_end_spec W chunk G a blocks ch.1 ch.2 (by omega) c as ⟨b, c1, c2, c3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, alloc.vec.Vec.deref_mut,
      lift, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (run_spec W A streams ws.deref (y := weightAt k) (by simp [lw, C.length]) (by simpa [C.length, weightAt] using qw) i4 i5 (by omega)
      rd' g1 z sums.val.slice (len := len.val) g3 g4 (by omega)) ?_
    rintro ⟨rd2, z', s2⟩ ⟨q1, q2, q3, q4⟩
    simp only [uncurry_apply_pair]
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    refine spec_bind (spread_own W core.marker.CopyU64 parts.slice next z'.val.deref 1#usize len i6 i8 (own := false) (len := G.len.val) (G := g) (l := l)
      (e6 ▸ g5) (by omega) (by omega) (by simp [q2]) (by simp [q2]; omega) (by simp) (by omega) fun c hc o t ht _ => ?_) ?_
    · obtain rfl : c = 0 := by have : c ≠ 1 := fun e => by simpa using o e
                               simp at hc; omega
      have := q4 t (by omega)
      rw [C.length, show 2 * i4.val + t = 2 * G.start.val + (i6.val + t) by omega] at this
      simpa [g] using this
    rintro ⟨next', parts'⟩ q5
    exact (spec_ok _).2 ⟨q1, c2, q2, q3, (show i6.val + i8.val = 2 * b.val by omega) ▸ q5, by dsimp only; omega⟩
  rintro ⟨rd', parts⟩ ⟨g1, next, S⟩
  dsimp only at g1 S
  simp only [uncurry_apply_pair]
  refine spec_bind (Pₘ := fun s' => Stands P s' (drawnOn aes P k rid (· = r.val) x)) ?_ fun s' h' => (spec_ok _).2 ⟨g1, h'⟩
  have h0 : Kept P (drawnOn aes P k rid (· = r.val) x) false (wiresOf P r.val) s := Kept.start (by simp [eG ▸ L.2.1, eG, Owns]) h
  rw [← M.1, ← S.marks, marks, List.map_map] at h0
  unfold draw.large.draw_loop1
  refine loop.spec_decr_nat (fun z => z.1.val.length) (fun z => (∀ p ∈ z.1.val, p ∈ parts.val) ∧
    Kept P (drawnOn aes P k rid (· = r.val) x) false (z.1.val.map (·.wire.val)) z.2) _ _ _ ?_ ⟨fun _ h => h, h0⟩
  rintro ⟨ps, t⟩ ⟨sub, K⟩
  dsimp only at sub K
  simp only [draw.large.draw_loop1.body]
  step as ⟨o, ps', e1, e2⟩
  rcases List.eq_nil_or_concat' ps.val with c | ⟨front, p, c⟩
  · rw [c] at e1 K
    subst e1
    exact (spec_ok _).2 K.stands
  rw [c] at e1 e2 K sub
  rw [List.getLast?_concat] at e1
  rw [List.dropLast_concat] at e2
  subst e1
  have m := sub p (by simp)
  have mk : (p.wire, p.at, p.len) ∈ l := S.marks ▸ List.mem_map_of_mem (f := fun p : draw.Part U64 => (p.wire, p.at, p.len)) m
  obtain ⟨⟨r', o, er⟩, lp⟩ := M.2 _ mk
  have wi : p.wire.val ∈ wiresOf P r.val := M.1 ▸ List.mem_map_of_mem (f := fun y : Usize × Usize × Usize => y.1.val) mk
  obtain ⟨-, -, -, -, -, -, fit⟩ := C.ok.drawn (.inr (.inr L.1)) wi
  have hn : (node P p.wire.val).ring = .Large ∨ (node P p.wire.val).ring = .Large6 := by
    rw [L.1] at fit
    cases q : (node P p.wire.val).ring <;> simp_all [FitsUnit, Numbered]
  have lt := (C.ok.piece wi).1
  obtain ⟨r0, r1, r2, -⟩ := S.room p m
  dsimp only at o lp
  refine spec_bind (put_spec C hu (eG ▸ L.1) (eG ▸ L.2.1) p lt _ rfl hn (by omega)
    (fun j hj => by simpa [g] using (S.filled p m j (by omega) (by omega)).1 0 (by simp)) t K.lengths.1 (heldBits P p.wire.val) G.slot.val) ?_
  rintro t' ⟨d, hd, et, ep⟩
  have lp := K.lengths.1
  refine (spec_ok _).2 ⟨fun q hq => sub q (by simp [← e2, hq]), ⟨⟨by simp [ep, lp], et ▸ K.lengths.2⟩, fun w hw' a => ?_,
    fun w hw' _ => et ▸ K.values w hw' (.inr rfl), et ▸ K.publics, et ▸ K.handed, et ▸ K.stars, K.held⟩, by simp [e2, c]⟩
  rw [ep, get_set (lp ▸ lt)]
  split
  · subst w
    simpa only [drawnOn, o, er, eG, if_true] using hd
  · exact K.points w hw' (by simpa [‹¬ w = _›, ← e2] using a)

end Refine.SeedEngine.Batch.Proof.LargeDraw
