import Refine.SeedEngine.Proof.Draw.Order
import Refine.SeedEngine.Proof.Draw.Room
import Refine.SeedEngine.Proof.Draw.Of
import Refine.SeedEngine.Proof.Short
/-! # Full parts are the points and values of their wires -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

variable {aes : Cipher} {P : Plan} {k : keys.Keys} {u : Use} {rid : Bytes} {streams : List (Array U8 64#usize)} {r upto next : ℕ}
  {l : List (Usize × Usize × Usize)} {s : store.Store} {x : Mem}

/-! ## From planes to sums -/
/-- With all m planes, a lane is the sum of the bits of the streams times the weights. -/
theorem lane_points {m len base j : ℕ} {S e t} {a : List U64} (he : ∀ i ∈ S, e i < 2 ^ m) (hj : j < 64 * len)
    (h : ∀ c < m, ∀ w < len, WordSum m S e t base c w a[c * len + w]!) :
    laneIn m m len a j = ∑ i ∈ S, inE m (e i) * bitK ((wordAt (t i) (base + j / 64)).testBit (j % 64)) := by
  have : ∀ c ∈ Finset.range m, bitK (bit a (64 * (c * len) + j)) * zeta m ^ c = ∑ i ∈ S,
      bitK ((e i).testBit c) * zeta m ^ c * bitK ((wordAt (t i) (base + j / 64)).testBit (j % 64)) := fun c hc => by
    have hc := Finset.mem_range.1 hc
    have := congrFun (h c hc (j / 64) (by omega)) (j % 64)
    rw [bit_plane, show bitK _ = _ from this, Finset.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Nat.add_comm (e i), Nat.testBit_two_pow_add_gt hc]
    simp only [Pi.smul_apply, smul_eq_mul, bitsK]; ring
  rw [laneIn, Finset.sum_congr rfl this, Finset.sum_comm]
  exact Finset.sum_congr rfl fun i hi => by rw [← Finset.sum_mul, inE, digits_eq _ (he i hi)]; rfl
/-- In the plane of values it is the plain sum. -/
theorem lane_values {m len base j : ℕ} {S e t} {a : List U64} (he : ∀ i ∈ S, e i < 2 ^ m) (hj : j < 64 * len)
    (h : ∀ w < len, WordSum m S e t base m w a[w]!) :
    laneIn m 1 len a j = ∑ i ∈ S, 1 * bitK ((wordAt (t i) (base + j / 64)).testBit (j % 64)) := by
  have := congrFun (h (j / 64) (by omega)) (j % 64)
  rw [laneIn, Finset.sum_range_one, bit_plane, pow_zero, mul_one, Nat.zero_mul, Nat.zero_add, show bitK _ = _ from this, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Nat.add_comm (e i), Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (he i hi)]
  simp [bitsK]
/-- Four words of a stream are an element of K. -/
theorem kOf_words (t : Tape) (a i : ℕ) : kOf (read t (8 * (a + 4 * i)) 32) =
    ∑ b ∈ Finset.range 256, gen ^ b * bitK ((wordAt t (a + (256 * i + b) / 64)).testBit ((256 * i + b) % 64)) := by
  have h : number (read t (8 * (a + 4 * i)) 32) < 2 ^ 256 := by simpa using number_lt (read t (8 * (a + 4 * i)) 32)
  rw [kOf, digits_eq _ h]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb := Finset.mem_range.1 hb
  rw [wordAt, number_testBit, number_testBit, Reader.getD_read _ _ _ _ (by omega), Reader.getD_read _ _ _ _ (by omega), mul_comm,
    show 8 * (a + (256 * i + b) / 64) + (256 * i + b) % 64 / 8 = 8 * (a + 4 * i) + b / 8 by omega,
    show (256 * i + b) % 64 % 8 = b % 8 by omega]
  rfl
theorem overSets_eq (C : Ready P k u rid streams) {G : Region} (hu : G.stream = u) {R : Type} [AddCommMonoid R] (g : ℕ → Bytes → R) :
    overSets k rid G g = ∑ i ∈ inFamily k G, g (setAt k i) (keyAt streams i) :=
  Finset.sum_congr rfl fun i hi => by rw [C.streams i (Finset.mem_range.1 (Finset.mem_filter.1 hi).1), hu]; rfl

/-- Planes whose lanes are the sums with the factors y give the vector total. -/
theorem of_words_total (C : Ready P k u rid streams) {G : Region} (hu : G.stream = u) (n : Node) (hn : n.ring = .Bit ∨ n.ring = .K) (a : ℕ)
    (z : Array seed_engine.k.K 8#usize) (hz : ArePowers (deg P) z) (planes : Usize) (h1 : 1 ≤ planes.val) (hp : planes.val ≤ deg P)
    (all : alloc.vec.Vec U64) (hl : all.val.length = planes.val * pieces n) (b : ℕ) (y : ℕ → Weights)
    (h : ∀ j < 64 * pieces n, laneIn (deg P) planes.val (pieces n) all.val j = ∑ i ∈ inFamily k G, (y (setAt k i)).k *
      bitK ((wordAt (longTape aes k.terms.long (keyAt streams i)) (2 * G.start.val + a + j / 64)).testBit (j % 64))) :
    draw.of_words z n.ring n.count all planes ⦃ d => IsVec (deg P) planes.val n.ring n.count.val d (total aes k rid G n a b id y) ⦄ := by
  rcases hn with hn | hn <;> simp only [pieces, hn] at hl h <;> simp only [total, hn]
  · refine spec_mono (of_bits_spec (m := deg P) z n.count planes all h1 hl) fun d hd => ?_
    convert hd using 2
    refine List.map_congr_left fun j hj => ?_
    have := List.mem_range.1 hj
    rw [h j (by omega), overSets_eq C hu]
    simp only [pieceK, if_true, wordAt]
  · refine spec_mono (of_k_spec C.ok.degree z hz n.count planes all h1 hp hl planes.val) fun d hd => ?_
    convert hd using 2
    refine List.map_congr_left fun j hj => ?_
    have := List.mem_range.1 hj
    rw [overSets_eq C hu]
    refine Eq.trans ?_ (Finset.sum_congr rfl fun b hb => by rw [h _ (by have := Finset.mem_range.1 hb; omega), Finset.mul_sum]).symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [pieceK, reduceCtorEq, if_false, kOf_words, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
/-- The same for residues. -/
theorem of_residues_total (C : Ready P k u rid streams) {G : Region} (hu : G.stream = u) (hs : G.unit = .String) (n : Node)
    (hn : n.ring = .Residue ∨ n.ring = .F) (a planes : ℕ) (all : alloc.vec.Vec U32) (hl : all.val.length = pieces n) (b : ℕ) (y : ℕ → Weights)
    (h : ∀ j < pieces n, IsQ all.val[j]! (∑ i ∈ inFamily k G, (y (setAt k i)).q *
      (residueAt aes k.terms.long (keyAt streams i) (4 * G.start.val + (a + j)) : ℕ))) :
    draw.of_residues n.ring n.count all ⦃ d => IsVec (deg P) planes n.ring n.count.val d (total aes k rid G n a b id y) ⦄ := by
  rcases hn with hn | hn <;> simp only [pieces, hn] at hl h <;> simp only [total, hn, cellAt, hs, id]
  · rw [of_q_spec]
    refine (spec_ok _).2 ⟨rfl, hl, Residue.red_of fun j hj => (h j (hl ▸ hj)).1, List.ext_getElem (by simp [hl]) fun j h1 h2 => ?_⟩
    have hj : j < all.val.length := by simpa using h1
    have := (h j (hl ▸ hj)).2
    rw [getElem!_pos all.val j hj] at this
    simp only [List.getElem_map, List.getElem_range, overSets_eq C hu, this]
  · refine spec_mono (of_f_spec n.count all hl) ?_
    rintro _ ⟨out, rfl, lo, p⟩
    have is : ∀ j < n.count.val, IsF out.val[j]! (∑ i ∈ inFamily k G, inF (y (setAt k i)).q *
        pieceF (fun c => residueAt aes k.terms.long (keyAt streams i) (4 * G.start.val + c)) a j) := fun j hj => by
      refine Residue.isF_of _ (fun c hc => by rw [p j hj c hc]; exact h _ (by omega)) ?_
      simp only [inF, map_sum, map_mul, map_natCast, Finset.sum_mul, pieceF, Rings.fOf_eq, List.length_map, List.length_range, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c hc => ?_
      have hc := Finset.mem_range.1 hc
      rw [List.getD_eq_getElem _ _ (by simpa using hc), List.getElem_map, List.getElem_range, mul_assoc, Nat.add_assoc _ (11 * j)]
    refine ⟨rfl, lo, fun f hf => ?_, List.ext_getElem (by simp [elsF, lo]) fun j h1 h2 => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hf
      have := (is j (lo ▸ hj)).1
      rwa [getElem!_pos out.val j hj] at this
    · have hj : j < out.val.length := by simpa [elsF] using h1
      have := (is j (lo ▸ hj)).2
      rw [getElem!_pos out.val j hj] at this
      simp only [elsF, List.getElem_map, List.getElem_range, overSets_eq C hu, this]

/-- The same modulo p. -/
theorem of_shorts_total (C : Ready P k u rid streams) {G : Region} (hu : G.stream = u) (hs : G.unit = .Short) (n : Node)
    (hn : n.ring = .Short ∨ n.ring = .P26) (a planes : ℕ) (all : alloc.vec.Vec U32) (hl : all.val.length = pieces n) (b : ℕ) (y : ℕ → Weights)
    (h : ∀ j < pieces n, IsS all.val[j]! (∑ i ∈ inFamily k G, (y (setAt k i)).s *
      (shortAt aes k.terms.long (keyAt streams i) (12 * G.start.val + (a + j)) : ℕ))) :
    draw.of_residues n.ring n.count all ⦃ d => IsVec (deg P) planes n.ring n.count.val d (total aes k rid G n a b id y) ⦄ := by
  have red : RedS all.val := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact getElem!_pos all.val j hj ▸ (h j (hl ▸ hj)).1
  rcases hn with hn | hn <;> simp only [pieces, hn] at hl h <;> simp only [total, hn, cellAt, hs, id, draw.of_residues, ringEq_eq, bind_tc_ok,
    reduceCtorEq, decide_false, decide_true, Bool.false_eq_true, if_false, if_true]
  · refine (spec_ok _).2 ⟨rfl, hl, red, List.ext_getElem (by simp [hl]) fun j h1 h2 => ?_⟩
    have hj : j < all.val.length := by simpa using h1
    have := (h j (hl ▸ hj)).2
    rw [getElem!_pos all.val j hj] at this
    simp only [List.getElem_map, List.getElem_range, overSets_eq C hu, this]
  · refine spec_bind (fp.elements_spec all.deref (by rwa [deref_val])) fun out ⟨o1, o2⟩ => ?_
    refine spec_bind (wipe_spec _ Refine.Mldsa.u32_returns all) fun _ _ => ?_
    rw [deref_val, hl, Nat.mul_div_cancel_left _ (by norm_num)] at o2
    refine (spec_ok _).2 ⟨rfl, by simpa [elsP, pList] using congrArg List.length o2, o1, o2.trans (List.map_congr_left fun j hj => ?_)⟩
    have hj := List.mem_range.1 hj
    have len : (((nats all.val).drop (26 * j)).take 26).length = 26 := by simp; omega
    rw [overSets_eq C hu, pOf_eq, len]
    simp only [pOf_eq, List.length_map, List.length_range, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc := Finset.mem_range.1 hc
    have e := congrArg inP (h (26 * j + c) (by omega)).2
    simp only [inP, resS, map_sum, map_mul, map_natCast] at e
    rw [show (((nats all.val).drop (26 * j)).take 26)[c]! = (all.val[26 * j + c]!).val by
      rw [← Residue.nats_get]; simp [List.getElem!_eq_getElem?_getD, hc], e, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [getElem!_pos (List.map _ _) c (by simpa using hc), List.getElem_map, List.getElem_range, mul_assoc, Nat.add_assoc a]; rfl

/-! ## The store, while parts are left -/
/-- The store holds Y, but for the wires that are left. Their values stand already if own is not set. -/
structure Kept (P : Plan) (Y : Mem) (own : Bool) (left : List ℕ) (s : store.Store) : Prop where
  lengths : s.points.val.length = P.nodes.val.length ∧ s.values.val.length = P.nodes.val.length
  points : ∀ w < P.nodes.val.length, w ∉ left → IsVec (deg P) (deg P) (node P w).ring (node P w).count.val s.points.val[w]! (Y.points w)
  values : ∀ w < P.nodes.val.length, w ∉ left ∨ own = false →
    IsVec (deg P) 1 (node P w).ring (node P w).count.val s.values.val[w]! (Y.values w)
  publics : Shows P s.publics.val Y.publics
  handed : s.handed.val.length = P.steps.val.length ∧ ∀ p (h : p < s.handed.val.length),
    IsVec (deg P) 1 (step P p).ring (step P p).count.val s.handed.val[p] (Y.handed p)
  stars : List.Forall₂ (IsStar (deg P)) s.stars.val Y.stars
  held : ∀ w < P.nodes.val.length, ∀ h l, Y.points w = .two h l → h = heldBits P w
theorem Kept.start {own : Bool} (ho : own = true ↔ Owns (region P r).family k.me.val) (hs : Stands P s x) :
    Kept P (drawnOn aes P k rid (· = r) x) own (wiresOf P r) s := by
  have out := fun w (hw : w < P.nodes.val.length) (h : w ∉ wiresOf P r) => drawnOn_at (aes := aes) (k := k) (rid := rid) x (D := (· = r))
    (D' := fun _ => False) (w := w) fun j c => iff_of_false (fun e => h (mem_wiresOf.2 ⟨hw, e ▸ c⟩)) id
  simp only [drawnOn_none] at out
  refine ⟨⟨hs.points.1, hs.values.1⟩, fun w hw h => (out w hw h).1 ▸ stands_point hs hw, fun w hw h => ?_, hs.publics, hs.handed, hs.stars,
    fun w hw => drawnOn_held (hs.held w hw)⟩
  rcases h with h | h
  · exact (out w hw h).2 ▸ stands_value hs hw
  · simp only [drawnOn]
    split
    · rw [if_neg]; exact stands_value hs hw
      rintro ⟨rfl, c⟩
      simp [ho.2 c] at h
    · exact stands_value hs hw
theorem Kept.stands {Y own} (h : Kept P Y own [] s) : Stands P s Y :=
  ⟨⟨h.lengths.1, fun w hw => getElem!_pos s.points.val w hw ▸ h.points w (h.lengths.1 ▸ hw) (by simp)⟩,
    ⟨h.lengths.2, fun w hw => getElem!_pos s.values.val w hw ▸ h.values w (h.lengths.2 ▸ hw) (.inl (by simp))⟩, h.publics, h.handed, h.stars,
    h.held⟩
theorem get_set {a : List store.Data} {w v : ℕ} (h : w < a.length) (d : store.Data) : (a.set w d)[v]! = if v = w then d else a[v]! := by
  split
  · subst v; simp [h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ‹_›)]

/-- The loop of both calls. cp and cv give the points and the values of a part. -/
theorem keep_loop {T : Type} {Y : Mem} (cp cv : Ring → Usize → draw.Part T → Result store.Data)
    (body : alloc.vec.Vec (draw.Part T) × Bool × store.Store → Result (ControlFlow (alloc.vec.Vec (draw.Part T) × Bool × store.Store) store.Store))
    (hb : ∀ parts own s, body (parts, own, s) = (do
      let (o, parts1) ← alloc.vec.Vec.pop Global parts
      match o with
      | none => ok (.done s)
      | some p =>
        let n ← cell P.nodes p.wire
        let n1 ← cell P.nodes p.wire
        let d ← cp n.ring n1.count p
        let (_, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice store.Data) s.points p.wire
        if own then
          let d1 ← cv n.ring n1.count p
          let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice store.Data) s.values p.wire
          ok (.cont (parts1, true, { s with points := back d, values := back1 d1 }))
        else ok (.cont (parts1, false, { s with points := back d }))))
    (parts : alloc.vec.Vec (draw.Part T)) (own : Bool) (h0 : Kept P Y own (parts.val.map (·.wire.val)) s)
    (hp : ∀ p ∈ parts.val, let n := node P p.wire.val
      p.wire.val < P.nodes.val.length ∧ cp n.ring n.count p ⦃ d => IsVec (deg P) (deg P) n.ring n.count.val d (Y.points p.wire.val) ⦄ ∧
        (own = true → cv n.ring n.count p ⦃ d => IsVec (deg P) 1 n.ring n.count.val d (Y.values p.wire.val) ⦄)) :
    loop body (parts, own, s) ⦃ s' => Stands P s' Y ⦄ := by
  refine loop.spec_decr_nat (fun z => z.1.val.length) (fun z => z.2.1 = own ∧ (∀ p ∈ z.1.val, p ∈ parts.val) ∧
    Kept P Y own (z.1.val.map (·.wire.val)) z.2.2) _ _ _ ?_ ⟨rfl, fun _ h => h, h0⟩
  rintro ⟨ps, own', t⟩ ⟨same, sub, h⟩
  dsimp only at same sub h
  subst own'
  rw [hb]
  step as ⟨o, ps', e1, e2⟩
  rcases List.eq_nil_or_concat' ps.val with c | ⟨L, p, c⟩
  · rw [c] at e1 h
    subst e1
    exact (spec_ok _).2 h.stands
  rw [c] at e1 e2 h sub
  rw [List.getLast?_concat] at e1
  rw [List.dropLast_concat] at e2
  subst e1
  obtain ⟨hw, h1, h2⟩ := hp p (sub p (by simp))
  have left : ∀ w, w ∉ L.map (·.wire.val) → w ≠ p.wire.val → w ∉ (L ++ [p]).map (·.wire.val) := fun w a b => by simpa [b] using a
  have lp := h.lengths.1
  have lv := h.lengths.2
  refine spec_bind (node_at p.wire hw) ?_
  rintro _ rfl
  refine spec_bind (node_at p.wire hw) ?_
  rintro _ rfl
  refine spec_bind h1 fun d hd => ?_
  step as ⟨old, back, hold, hback⟩
  have points : ∀ w < P.nodes.val.length, w ∉ L.map (·.wire.val) →
      IsVec (deg P) (deg P) (node P w).ring (node P w).count.val (back d).val[w]! (Y.points w) := fun w hw' a => by
    rw [hback, alloc.vec.Vec.set_val_eq, get_set (lp ▸ hw)]
    split
    · subst w; exact hd
    · exact h.points w hw' (left w a ‹_›)
  split
  · rename_i yes
    refine spec_bind (h2 yes) fun d1 hd1 => ?_
    step as ⟨old1, back1, hold1, hback1⟩
    refine ⟨yes.symm, fun q hq => sub q (by simp [← e2, hq]), ⟨⟨by simp [hback, lp], by simp [hback1, lv]⟩, e2 ▸ points, fun w hw' a => ?_,
      h.publics, h.handed, h.stars, h.held⟩, by simp [e2, c]⟩
    show IsVec _ _ _ _ (back1 d1).val[w]! _
    rw [hback1, alloc.vec.Vec.set_val_eq, get_set (lv ▸ hw)]
    split
    · subst w; exact hd1
    · exact h.values w hw' (a.imp_left fun a => left w (e2 ▸ a) ‹_›)
  · rename_i no
    have no : own = false := by simpa using no
    exact (spec_ok _).2 ⟨no.symm, fun q hq => sub q (by simp [← e2, hq]), ⟨⟨by simp [hback, lp], lv⟩, e2 ▸ points,
      fun w hw' _ => h.values w hw' (.inr no), h.publics, h.handed, h.stars, h.held⟩, by simp [e2, c]⟩

/-- What the marks say of one part. -/
theorem part_facts {T : Type} {parts : List (draw.Part T)} (hp : Drawable P) (hl : MarksOf P r (marks parts)) {p} (h : p ∈ parts) :
    p.wire.val < P.nodes.val.length ∧ p.len.val = pieces (node P p.wire.val) ∧
    RingOk (node P p.wire.val).ring ∧
    FitsUnit (node P p.wire.val).ring (region P r).unit ∧ ∃ r', (node P p.wire.val).op = .Drawn r' p.at ∧ r'.val = r := by
  have m : (p.wire, p.at, p.len) ∈ marks parts := List.mem_map_of_mem (f := fun p : draw.Part T => (p.wire, p.at, p.len)) h
  obtain ⟨⟨r', e, rfl⟩, e'⟩ := hl.2 _ m
  have hw : p.wire.val ∈ wiresOf P r'.val := hl.1 ▸ List.mem_map_of_mem (f := fun x : Usize × Usize × Usize => x.1.val) m
  have hw := (mem_wiresOf.1 hw).1
  have ok := hp.nodes _ hw
  dsimp only at e
  simp only [PieceOk, e] at ok
  exact ⟨hw, e', ok.2.1, ok.2.2, r', e, rfl⟩
/-- The rings that read each plain unit. -/
theorem fits_cases {g : Ring} {v : program.Unit} (h : RingOk g) (f : FitsUnit g v) :
    (v = .Word → g = .Bit ∨ g = .K) ∧ (v = .String → g = .Residue ∨ g = .F) ∧ (v = .Short → g = .Short ∨ g = .P26) := by
  refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> cases g <;> simp_all [FitsUnit, Numbered, RingOk, PlainRing, WideRing, ShortRing]
theorem wires_eq {T : Type} {parts : List (draw.Part T)} (hl : MarksOf P r (marks parts)) : parts.map (·.wire.val) = wiresOf P r := by
  rw [← hl.1, marks, List.map_map]; rfl

theorem keep_words_spec (_ : Words64) (C : Ready P k u rid streams) (hr : r < P.regions.val.length) (hu : (region P r).stream = u)
    (hw : (region P r).unit = .Word) (parts : alloc.vec.Vec (draw.Part U64)) (own : Bool)
    (ho : own = true ↔ Owns (region P r).family k.me.val) (hl : MarksOf P r l)
    (h : Spread (deg P) own (region P r).len.val (WordSum (deg P) (inFamily k (region P r)) (weightE k (region P r).slot.val)
      (fun i => longTape aes k.terms.long (keyAt streams i)) (2 * (region P r).start.val)) l upto next parts.val)
    (hf : (region P r).len.val ≤ upto) (hs : Stands P s x) :
    draw.keep_words P parts own s ⦃ s' => Stands P s' (drawnOn aes P k rid (· = r) x) ⦄ := by
  obtain rfl := h.marks
  unfold draw.keep_words
  refine spec_bind (small_spec P.terms C.ok.terms) fun e he => ?_
  refine spec_bind (powers_spec e he) fun z hz => ?_
  have hm : e.m.val = deg P := he.2.1
  have hd := C.ok.deg_bounds
  have slot : (region P r).slot.val < k.terms.slots.val := C.terms ▸ (C.ok.regions _ (region_mem hr)).1
  have weight : ∀ i ∈ inFamily k (region P r), weightE k (region P r).slot.val i < 2 ^ deg P ∧ inE (deg P) (weightE k (region P r).slot.val i) =
      phi (pointE (deg P)) (slotE P.terms (region P r).slot.val) (setAt k i) k.me.val := fun i hi => by
    have := weightE_spec C.fit slot (Finset.mem_range.1 (Finset.mem_filter.1 hi).1)
    rwa [C.terms] at this
  unfold draw.keep_words_loop
  refine keep_loop (fun g c p => draw.of_words z g c p.points e.m) (fun g c p => draw.of_words z g c p.values 1#usize) _
    (fun _ _ _ => by simp only [draw.keep_words_loop.body]; congr 1; funext ⟨o, _⟩; cases o <;> rfl)
    parts own (wires_eq hl ▸ Kept.start ho hs) fun p hp => ?_
  obtain ⟨h1, h2, h3, h4, r', h5, rfl⟩ := part_facts C.ok hl hp
  obtain ⟨-, g2, g3, g4⟩ := h.room p hp
  have ring := (fits_cases h3 h4).1 hw
  have fill := fun t ht => h.filled p hp t ht (by omega)
  rw [h2] at g3 g4 fill
  refine ⟨h1, ?_, fun yes => ?_⟩
  · simp only [drawnOn, h5, if_true]
    refine spec_mono (of_words_total C hu _ ring _ z hz e.m (by omega) (by omega) _ (hm ▸ g3) _ _ fun j hj => ?_) fun d hd => by rwa [hm] at hd
    rw [hm, lane_points (base := 2 * (region P r'.val).start.val + p.at.val) (fun i hi => (weight i hi).1) hj fun c hc w hw => by
      simpa only [WordSum, Nat.add_assoc] using (fill w hw).1 c hc]
    exact Finset.sum_congr rfl fun i hi => by rw [(weight i hi).2]; rfl
  · simp only [drawnOn, h5, true_and, if_pos (ho.1 yes)]
    refine of_words_total C hu _ ring _ z hz 1#usize (by simp) (by simp; omega) _ (by simpa [yes] using g4) _ _ fun j hj => ?_
    exact lane_values (base := 2 * (region P r'.val).start.val + p.at.val) (fun i hi => (weight i hi).1) hj fun w hw => by
      simpa only [WordSum, Nat.add_assoc] using (fill w hw).2 yes
theorem keep_residues_spec (_ : Words64) (C : Ready P k u rid streams) (hr : r < P.regions.val.length) (hu : (region P r).stream = u)
    (hw : (region P r).unit = .String) (parts : alloc.vec.Vec (draw.Part U32)) (own : Bool)
    (ho : own = true ↔ Owns (region P r).family k.me.val) (hl : MarksOf P r l)
    (h : Spread 1 own (region P r).len.val (StringSum (inFamily k (region P r)) (weightQ k (region P r).slot.val)
      (fun i => residueAt aes k.terms.long (keyAt streams i)) (4 * (region P r).start.val)) l upto next parts.val)
    (hf : (region P r).len.val ≤ upto) (hs : Stands P s x) :
    draw.keep_residues P parts own s ⦃ s' => Stands P s' (drawnOn aes P k rid (· = r) x) ⦄ := by
  obtain rfl := h.marks
  unfold draw.keep_residues draw.keep_residues_loop
  refine keep_loop (fun g c p => draw.of_residues g c p.points) (fun g c p => draw.of_residues g c p.values) _
    (fun _ _ _ => by simp only [draw.keep_residues_loop.body]; congr 1; funext ⟨o, _⟩; cases o <;> rfl)
    parts own (wires_eq hl ▸ Kept.start ho hs) fun p hp => ?_
  obtain ⟨h1, h2, h3, h4, r', h5, rfl⟩ := part_facts C.ok hl hp
  obtain ⟨-, g2, g3, g4⟩ := h.room p hp
  have ring := (fits_cases h3 h4).2.1 hw
  have fill := fun t ht => h.filled p hp t ht (by omega)
  rw [h2] at g3 g4 fill
  refine ⟨h1, ?_, fun yes => ?_⟩
  · simp only [drawnOn, h5, if_true]
    refine of_residues_total C hu hw _ ring _ _ _ (by simpa using g3) _ _ fun j hj => ?_
    simpa only [StringSum, weightQ, phis, if_true, Nat.zero_mul, Nat.zero_add] using (fill j hj).1 0 (by omega)
  · simp only [drawnOn, h5, true_and, if_pos (ho.1 yes)]
    refine of_residues_total C hu hw _ ring _ _ _ (by simpa [yes] using g4) _ _ fun j hj => ?_
    exact (fill j hj).2 yes

theorem keep_shorts_spec (_ : Words64) (C : Ready P k u rid streams) (hr : r < P.regions.val.length) (hu : (region P r).stream = u)
    (hw : (region P r).unit = .Short) (parts : alloc.vec.Vec (draw.Part U32)) (own : Bool)
    (ho : own = true ↔ Owns (region P r).family k.me.val) (hl : MarksOf P r l)
    (h : Spread 1 own (region P r).len.val (ShortSum (inFamily k (region P r)) (weightS k (region P r).slot.val)
      (fun i => shortAt aes k.terms.long (keyAt streams i)) (12 * (region P r).start.val)) l upto next parts.val)
    (hf : (region P r).len.val ≤ upto) (hs : Stands P s x) :
    draw.keep_residues P parts own s ⦃ s' => Stands P s' (drawnOn aes P k rid (· = r) x) ⦄ := by
  obtain rfl := h.marks
  unfold draw.keep_residues draw.keep_residues_loop
  refine keep_loop (fun g c p => draw.of_residues g c p.points) (fun g c p => draw.of_residues g c p.values) _
    (fun _ _ _ => by simp only [draw.keep_residues_loop.body]; congr 1; funext ⟨o, _⟩; cases o <;> rfl)
    parts own (wires_eq hl ▸ Kept.start ho hs) fun p hp => ?_
  obtain ⟨h1, h2, h3, h4, r', h5, rfl⟩ := part_facts C.ok hl hp
  obtain ⟨-, g2, g3, g4⟩ := h.room p hp
  have ring := (fits_cases h3 h4).2.2 hw
  have fill := fun t ht => h.filled p hp t ht (by omega)
  rw [h2] at g3 g4 fill
  refine ⟨h1, ?_, fun yes => ?_⟩
  · simp only [drawnOn, h5, if_true]
    refine of_shorts_total C hu hw _ ring _ _ _ (by simpa using g3) _ _ fun j hj => ?_
    simpa only [ShortSum, weightS, phis, if_true, Nat.zero_mul, Nat.zero_add] using (fill j hj).1 0 (by omega)
  · simp only [drawnOn, h5, true_and, if_pos (ho.1 yes)]
    refine of_shorts_total C hu hw _ ring _ _ _ (by simpa [yes] using g4) _ _ fun j hj => ?_
    exact (fill j hj).2 yes

end Refine.SeedEngine.Batch.Proof.Draw
