import Refine.SeedEngine.Proof.Numbers.Task
/-! # A region of numbers or strings of eight bytes, with its copies -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Num
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Draw
open seed_engine.program hiding Ring Unit Numbers
open Common (Bytes)
open Refine.Mldsa (read)

variable {k : keys.Keys} {P : Plan} {T : ℕ → Prop} {r c₀ : ℕ}

/-- The region and the place that wire w reads. -/
def source (P : Plan) (w : ℕ) : ℕ × ℕ := match (node P w).op with
  | .Drawn r a | .Second r a => (r.val, a.val)
  | _ => (0, 0)
/-- The bits of the points modulo 2^n from the region G. -/
def bitsIn (G : Region) (c₀ n : ℕ) : ℕ := if G.unit = .Small then min 32 (max n c₀) else max n c₀
/-- d holds the sums modulo P for the wire n at place a, with the factors y. -/
def PrimesAt (S : Finset ℕ) (y : ℕ → Fp) (x : ℕ → ℕ → ℕ) (n : Node) (a : ℕ) (d : store.Data) : Prop :=
  if n.ring = .Six then IsSixes n.count.val (fun i => ∑ c ∈ Finset.range 6, inSix (∑ j ∈ S, y j * x j (a + (6 * i + c))) * genS ^ c) d
  else IsPs n.count.val (fun i => ∑ j ∈ S, y j * x j (a + i)) d
/-- d holds the points of wire w, whose pieces are those of the region G. -/
def PointsAt (aes : Cipher) (k : keys.Keys) (streams : List (Array U8 64#usize)) (P : Plan) (G : Region) (c₀ w : ℕ) (d : store.Data) : Prop :=
  let n := node P w
  let slot := (region P (source P w).1).slot.val
  let a := (source P w).2
  let z := fun j => pieceZ aes k.terms.long G (keyAt streams j)
  let x := fun j => pieceP aes k.terms.long G (keyAt streams j)
  match n.ring with
  | .Z b => IsZ (deg P) (bitsIn G c₀ b.val) n.count.val (fun i => ∑ j ∈ inFamily k G, weightL k slot (bitsIn G c₀ b.val) j * z j (a + i)) d
  | .L b => IsLs b.val n.count.val (fun i => ∑ j ∈ inFamily k G, weightL k slot b.val j * along (genL b.val) 256 fun c => z j (a + (256 * i + c))) d
  | .Residue => ∃ l, d = .Residues l ∧ l.val.length = n.count.val ∧ Red l.val ∧
      l.val.map res = (List.range n.count.val).map fun i => ∑ j ∈ inFamily k G, Draw.weightQ k 0 j * x j (a + i)
  | _ => PrimesAt (inFamily k G) (weightP k) x n a d
def ValuesAt (aes : Cipher) (k : keys.Keys) (streams : List (Array U8 64#usize)) (P : Plan) (G : Region) (w : ℕ) (d : store.Data) : Prop :=
  PrimesAt (inFamily k G) 1 (fun j => pieceP aes k.terms.long G (keyAt streams j)) (node P w) (source P w).2 d

theorem source_eq {c w : ℕ} (h : w ∈ readers P T c) {b a} (e : placeOf P b w = some a) : source P w = (c, a.val) := by
  obtain ⟨-, r', a', rfl, o | o⟩ := of_decide_eq_true (List.mem_filter.1 h).2 <;> cases b <;> simp_all [placeOf, source]
theorem placed {c w : ℕ} (h : w ∈ readers P T c) (b : Bool) : (placeOf P b w).isSome ∨ (placeOf P (!b) w).isSome := by
  obtain ⟨-, r', a', rfl, o | o⟩ := of_decide_eq_true (List.mem_filter.1 h).2 <;> cases b <;> simp [placeOf, o]
theorem Marked.part {α : Type} {c b} {parts : List (draw.Part α)} (h : Marked P T c b (marks parts)) {p} (hp : p ∈ parts) :
    p.wire.val ∈ readers P T c ∧ placeOf P b p.wire.val = some p.at ∧ p.len.val = units (node P p.wire.val) := by
  have m : (p.wire, p.at, p.len) ∈ marks parts := List.mem_map_of_mem (f := fun p : draw.Part α => (p.wire, p.at, p.len)) hp
  exact ⟨(List.mem_filter.1 (h.1 ▸ List.mem_map_of_mem (f := fun x : Usize × Usize × Usize => x.1.val) m)).1, h.2 _ m⟩
theorem Marked.has {c b l} (h : Marked P T c b l) {w} (hw : w ∈ readers P T c) (e : (placeOf P b w).isSome) : ∃ x ∈ l, w = x.1.val := by
  have : w ∈ l.map (·.1.val) := h.1 ▸ List.mem_filter.2 ⟨hw, e⟩
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 this
  exact ⟨x, hx, rfl⟩
theorem mem_marks {α : Type} {parts : List (draw.Part α)} {w : ℕ} : (∃ x ∈ marks parts, w = x.1.val) ↔ ∃ p ∈ parts, w = p.wire.val := by
  simp [marks]
/-- Residues modulo P, or elements over P, from a plane of sums. -/
theorem primes_at {S : Finset ℕ} {y : ℕ → Fp} {x : ℕ → ℕ → ℕ} {n : Node} {a : ℕ} (hn : n.ring = .P ∨ n.ring = .Six) (all : alloc.vec.Vec U64) (hl : all.val.length = units n)
    (h : ∀ t < units n, IsP all.val[t]! (∑ j ∈ S, y j * x j (a + t))) : draw.of_primes n.ring all ⦃ PrimesAt S y x n a ⦄ := by
  unfold PrimesAt
  rcases hn with e | e <;> simp only [units, e, reduceCtorEq, if_false, if_true] at hl h ⊢
  exacts [of_p_spec all hl h, of_six_spec all hl (y := fun t => ∑ j ∈ S, y j * x j (a + t)) h]
theorem prime_part {aes streams} {G : Region} {len own l upto next} {parts : List (draw.Part U64)} (hu : len ≤ upto)
    (h : Spread 1 own len (PrimeSum (inFamily k G) (weightP k) fun i => pieceP aes k.terms.long G (keyAt streams i)) l upto next parts)
    {p} (hp : p ∈ parts) {c b} (m : p.wire.val ∈ readers P T c ∧ placeOf P b p.wire.val = some p.at ∧ p.len.val = units (node P p.wire.val))
    (hn : (node P p.wire.val).ring = .P ∨ (node P p.wire.val).ring = .Six) : p.wire.val < P.nodes.val.length ∧ p.values.val.isEmpty = !own ∧
      draw.of_primes (node P p.wire.val).ring p.points ⦃ PointsAt aes k streams P G c₀ p.wire.val ⦄ ∧
      (own = true → draw.of_primes (node P p.wire.val).ring p.values ⦃ ValuesAt aes k streams P G p.wire.val ⦄) := by
  obtain ⟨g1, g2, g3, g4⟩ := h.room p hp
  have fill := fun t ht => h.filled p hp t ht (by omega)
  rw [m.2.2] at g1 g3 g4 fill
  refine ⟨readers_lt m.1, ?_, ?_, fun o => ?_⟩
  · cases own <;> simp only [Bool.false_eq_true, if_false, if_true] at g4
    · simpa using g4
    · simpa [← List.length_eq_zero_iff, g4] using g1.ne'
  · refine spec_mono (primes_at (S := inFamily k G) (y := weightP k) (x := fun j => pieceP aes k.terms.long G (keyAt streams j))
      (a := p.at.val) hn _ (by simpa using g3) fun t ht => by simpa [PrimeSum] using (fill t ht).1 0 (by omega)) fun d hd => ?_
    unfold PointsAt
    rcases hn with e | e <;> simpa only [e, source_eq m.1 m.2.1] using hd
  · unfold ValuesAt
    rw [source_eq m.1 m.2.1]
    exact primes_at hn _ (by simpa [o] using g4) fun t ht => by simpa [PrimeSum] using (fill t ht).2 o
theorem ring_part (W : Words64) {aes streams} (hk : Keyed k) (ht : k.terms = P.terms) (S : Shaped P T r c₀) {c b l upto next}
    (hc : c ∈ copiesOf P r) {x : ℕ} (hx : unitSize (region P r).unit ≤ x)
    (hb : if (region P r).unit = .Small then x = 4 else c₀ ≤ bitsOf x) (e : b = bitsOf x) {parts : List (draw.Part U64)}
    (hu : (region P r).len.val ≤ upto) (h : Spread (degreeOf k.terms) false (region P r).len.val (RingSum b (inFamily k (region P r))
      (wordG k (region P c).slot.val) fun i => pieceZ aes k.terms.long (region P r) (keyAt streams i)) l upto next parts)
    (hm : Marked P T c ((region P r).unit = .Down) l) {p} (hp : p ∈ parts) : p.wire.val < P.nodes.val.length ∧
      draw.numbers.of_numbers P p.wire p.points ⦃ PointsAt aes k streams P (region P r) c₀ p.wire.val ⦄ := by
  obtain rfl := h.marks
  obtain ⟨m1, m2, m3⟩ := hm.part hp
  obtain ⟨slot, within, -, rings⟩ := S.copies c hc
  obtain ⟨n, hn, n1, n2, n3⟩ := (rings _ m1).2 (by simp [m2])
  obtain ⟨-, g2, g3, -⟩ := h.room p hp
  have fill := fun t ht => (h.filled p hp t ht (by omega)).1
  have dk : degreeOf k.terms = deg P := by rw [ht]; rfl
  have c48 := S.held.1
  have nb : n.val ≤ b := by rw [e, bitsOf]; split_ifs <;> omega
  have sum {h'} (h1 : 1 ≤ h') (h2 : h' ≤ b) (h3 : h' ≤ 64) (t) (ht' : t < p.len.val) := lane_sum hk (G := region P r) (ht ▸ slot) h1 h2 h3
    (x := fun i => pieceZ aes k.terms.long (region P r) (keyAt streams i) (p.at.val + t))
    (f := fun c => (nats p.points.val)[c * p.len.val + t]!) fun c hc => by rw [Residue.nats_get]; exact (fill t ht' c hc).1
  refine ⟨readers_lt m1, ?_⟩
  unfold PointsAt
  rcases hn with hn | hn <;> simp only [units, hn] at m3 <;> simp only [hn, source_eq m1 m2] <;> rw [m3, dk] at g3 sum
  · have le : bitsIn (region P r) c₀ n.val ≤ b ∧ (bitsIn (region P r) c₀ n.val = max n.val c₀ ∨ b ≤ 32 ∧ bitsIn (region P r) c₀ n.val = b) := by
      rw [bitsIn, e]
      split
      · rw [if_pos ‹_›] at hb; rw [hb, show bitsOf 4 = 32 from rfl]; omega
      · rw [if_neg ‹_›] at hb; omega
    refine of_z_spec p.wire (readers_lt m1) hn (S.held.2 n) (by omega) (by unfold bitsIn; split <;> omega) _ g3 (le.2.imp_right fun c v hv => ?_)
      fun i hi => sum (by unfold bitsIn; split <;> omega) le.1 (by unfold bitsIn; split <;> omega) i hi
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
    have pos := (within _ m1).1
    have := (fill (j % p.len.val) (Nat.mod_lt _ (by omega)) (j / p.len.val) (by
      rw [Nat.div_lt_iff_lt_mul (by omega), dk, m3]; omega)).2 c.1
    rwa [Nat.div_add_mod', getElem!_pos p.points.val j hj, ← c.2] at this
  · refine of_l_spec W S.terms p.wire (readers_lt m1) hn n1 (by omega) (within _ m1).2.1 _ g3 fun i hi => ?_
    rw [Finset.sum_congr rfl fun a ha => by rw [sum n1 nb (by omega) (256 * i + a) (by have := Finset.mem_range.1 ha; omega)]]
    simp only [along, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => by ring

theorem self_copy (S : Shaped P T r c₀) (h : (region P r).unit ≠ .Prime) : r ∈ copiesOf P r := by
  rw [copiesOf, if_neg h]; simpa using S.lt.1
/-- numbers::draw sets the points of all wires that read region r or a copy, and the values of those of r if the holder knows them. -/
theorem numbers_frame (W : Words64) [X : Ext] {aes} (A : Aes X aes) (r : Usize) (streams : Slice (Array U8 64#usize))
    (C : Scene k streams.val (region P r.val)) (ht : k.terms = P.terms) (S : Shaped P T r.val c₀) (wires : Slice (alloc.vec.Vec Usize))
    (hl : wires.val.length = P.regions.val.length) (hw : ∀ c, c = r.val ∨ c ∈ copiesOf P r.val → nats (wires.val[c]!).val = readers P T c)
    (reader : long.Reader) (hr : Reads reader k.terms.long) (s : store.Store) (l1 : s.points.val.length = P.nodes.val.length)
    (l2 : s.values.val.length = P.nodes.val.length) :
    draw.numbers.draw k P (r, wires) streams reader s ⦃ reader' s' => Reads reader' k.terms.long ∧
      Frame (PointsAt aes k streams.val P (region P r.val) c₀) (ValuesAt aes k streams.val P (region P r.val))
        (fun w => ∃ c, (c = r.val ∨ c ∈ copiesOf P r.val) ∧ w ∈ readers P T c)
        (fun w => Owns (region P r.val).family k.me.val ∧ w ∈ readers P T r.val) s s' ⦄ := by
  have me : k.me.val < 32 := by have := C.fit.me; have := C.fit.valid.2.2.1; omega
  unfold draw.numbers.draw
  simp only [uncurry_apply_pair]
  refine spec_bind (region_at r S.lt.1) ?_
  rintro _ rfl
  refine spec_bind (region_at r S.lt.1) ?_
  rintro _ rfl
  refine spec_bind (knows_spec k _ me) fun own ho => ?_
  have prime : own = true → (region P r.val).unit = .Prime := fun o => by_contra fun c => by simpa [S.family.1 c, Owns] using ho.1 o
  obtain ⟨x, ex, x1, x2, x3⟩ := spec_imp_exists (width_spec W S)
  refine spec_bind (task_spec W (aes := aes) (streams := streams.val) C.fit ht r S wires hl hw own prime (bitsOf x.val)) ?_
  rintro t ⟨L, fit, rfl, slots, pm, rm, h1, h2⟩
  rw [ex, bind_tc_ok]
  refine spec_bind (fill_spec W A streams C fit x x1 x2 S.unit (fun c => by rwa [if_pos c] at x3) t h1 h2 reader hr) ?_
  rintro ⟨t', rd⟩ ⟨g1, upto, g2, F⟩
  simp only [uncurry_apply_pair]
  have ls : L.slots.length = (copiesOf P r.val).length := by simp [slots]
  have ring (i) (hi : i < t'.wires.rings.val.length) : (copiesOf P r.val)[i]! ∈ copiesOf P r.val ∧
      Marked P T (copiesOf P r.val)[i]! ((region P r.val).unit = .Down) (marks t'.wires.rings.val[i].val) ∧ ∀ p ∈ t'.wires.rings.val[i].val,
        p.wire.val < P.nodes.val.length ∧ draw.numbers.of_numbers P p.wire p.points ⦃ PointsAt aes k streams.val P (region P r.val) c₀ p.wire.val ⦄ := by
    have hs : i < L.slots.length := F.lengths.1 ▸ hi
    have m : (copiesOf P r.val)[i]! ∈ copiesOf P r.val := by rw [getElem!_pos (copiesOf P r.val) i (ls ▸ hs)]; exact List.getElem_mem _
    have sp := F.rings i hs
    rw [getElem!_pos t'.wires.rings.val i hi, show L.slots[i]! = (region P (copiesOf P r.val)[i]!).slot.val by
      simp only [slots]; rw [getElem!_pos _ i (by simpa using ls ▸ hs), List.getElem_map, getElem!_pos (copiesOf P r.val) i (ls ▸ hs)]] at sp
    exact ⟨m, sp.marks ▸ rm i hs, fun p hp => ring_part W C.fit ht S m x2 x3 rfl g2 sp (rm i hs) hp⟩
  obtain ⟨next, Fq'⟩ := F.residues
  rw [← F.primes.marks, ← Fq'.marks] at pm
  have prim : ∀ p ∈ t'.wires.primes.val, ∃ b, (p.wire.val ∈ readers P T r.val ∧ placeOf P b p.wire.val = some p.at ∧
      p.len.val = units (node P p.wire.val)) ∧ ((node P p.wire.val).ring = .P ∨ (node P p.wire.val).ring = .Six) := fun p hp => by
    rcases S.unit with ⟨n, u, -⟩ | u | u | u | u <;> simp only [PrimeMarks, u] at pm
    · rw [marks, List.map_eq_nil_iff] at pm; simp [pm.1] at hp
    · have m := pm.1.part hp
      exact ⟨_, m, .inl ((S.primes _ m.1).2.1 u (by simp [m.2.1]))⟩
    · obtain ⟨w, w', e, rw', -⟩ := S.small u
      have e1 := pm.1.1
      obtain ⟨y, hy⟩ := List.length_eq_one_iff.1 (show t'.wires.primes.val.length = 1 by simpa [marks] using pm.2)
      obtain rfl : p = y := by simpa [hy] using hp
      have m : (p.wire, p.at, p.len) ∈ marks t'.wires.primes.val ++ marks t'.wires.residues.val := by simp [hy, marks]
      rw [e, hy] at e1
      have : p.wire.val = w := by simp [marks] at e1; exact e1.1
      exact ⟨_, ⟨(List.mem_filter.1 (show p.wire.val ∈ List.filter _ _ by rw [e, this]; simp)).1, pm.1.2 _ m⟩, .inl (this ▸ rw')⟩
    all_goals
      have m := pm.1.part hp
      exact ⟨_, m, (S.primes _ m.1).1 (by simp [u]) (by simp [m.2.1])⟩
  have resid : ∀ p ∈ t'.wires.residues.val, (p.wire.val ∈ readers P T r.val ∧ placeOf P true p.wire.val = some p.at ∧
      p.len.val = units (node P p.wire.val)) ∧ (node P p.wire.val).ring = .Residue := fun p hp => by
    have u : (region P r.val).unit = .Small := by_contra fun c => by
      have := Fq'.marks.trans (fit.small c)
      rw [marks, List.map_eq_nil_iff] at this; simp [this] at hp
    simp only [PrimeMarks, u] at pm
    obtain ⟨w, w', e, -, rw', -⟩ := S.small u
    have e1 := pm.1.1
    obtain ⟨y, hy⟩ := List.length_eq_one_iff.1 pm.2
    have m : (p.wire, p.at, p.len) ∈ marks t'.wires.residues.val := List.mem_map_of_mem (f := fun p : draw.Part U32 => (p.wire, p.at, p.len)) hp
    rw [e, hy, List.map_append] at e1
    have : p.wire.val = w' := by
      have := List.mem_map_of_mem (f := fun x : Usize × Usize × Usize => x.1.val) m
      rw [show List.map _ (marks t'.wires.residues.val) = [w'] from (List.cons.inj e1).2] at this
      simpa using this
    exact ⟨⟨(List.mem_filter.1 (show p.wire.val ∈ List.filter _ _ by rw [e, this]; simp)).1, pm.1.2 _ (List.mem_append_right _ m)⟩, this ▸ rw'⟩
  refine spec_bind (keep_rings_spec (A := PointsAt aes k streams.val P (region P r.val) c₀) (B := ValuesAt aes k streams.val P (region P r.val))
    _ fun parts hp p c => ?_) fun s1 F1 => ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
    exact l1 ▸ (ring i hi).2.2 p c
  refine spec_bind (keep_primes_spec (A := PointsAt aes k streams.val P (region P r.val) c₀) (B := ValuesAt aes k streams.val P (region P r.val))
    _ L.own (F1.lengths.1.trans l1) (F1.lengths.2.trans l2) fun p hp => ?_) fun s2 F2 => ?_
  · obtain ⟨b, m, hn⟩ := prim p hp
    exact prime_part (c₀ := c₀) g2 F.primes hp m hn
  have F2 := F1.trans F2
  refine spec_bind (keep_small_spec (A := PointsAt aes k streams.val P (region P r.val) c₀) (B := ValuesAt aes k streams.val P (region P r.val)) _
    fun p hp => ?_) fun s3 F3 => (spec_ok _).2 ⟨g1, (F2.trans F3).congr (fun w => ⟨?_, ?_⟩) fun w => ⟨?_, ?_⟩⟩
  · obtain ⟨m, hn⟩ := resid p hp
    obtain ⟨-, q2, q3, -⟩ := Fq'.room p hp
    have fill := fun t ht => (Fq'.filled p hp t ht (by omega)).1 0 (by omega)
    have m3 := m.2.2
    simp only [units, hn] at m3
    rw [m3] at q3 fill
    refine ⟨(F2.lengths.1.trans l1) ▸ readers_lt m.1, ?_⟩
    unfold PointsAt
    simp only [hn, source_eq m.1 m.2.1]
    have q3 : p.points.val.length = (node P p.wire.val).count.val := by simpa using q3
    refine ⟨_, rfl, q3, Residue.red_of fun j hj => by simpa using (fill j (q3 ▸ hj)).1, List.ext_getElem (by simp [q3]) fun j a1 _ => ?_⟩
    have hj : j < p.points.val.length := by simpa using a1
    have := (fill j (q3 ▸ hj)).2
    rw [Nat.zero_mul, Nat.zero_add, getElem!_pos p.points.val j hj] at this
    simpa using this
  · rintro ⟨c, hc, m⟩
    have inRing (hc : c ∈ copiesOf P r.val) (e : (placeOf P ((region P r.val).unit = .Down) w).isSome) :
        ∃ parts ∈ t'.wires.rings.val, ∃ p ∈ parts.val, w = p.wire.val := by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      have hi' : i < t'.wires.rings.val.length := by rw [F.lengths.1, ls]; exact hi
      have := (ring i hi').2.1
      rw [getElem!_pos (copiesOf P r.val) i hi] at this
      exact ⟨_, List.getElem_mem hi', mem_marks.1 (this.has m e)⟩
    by_cases e : c = r.val
    swap
    · exact .inl (.inl (inRing (hc.resolve_left e) (((S.copies c (hc.resolve_left e)).2.2.2 w m).1 e)))
    subst e
    have no := (S.primes w m).2.2
    rcases S.unit with ⟨n, u, -⟩ | u | u | u | u <;> simp only [PrimeMarks, u] at pm
    · exact .inl (.inl (inRing (self_copy S (by simp [u])) (by simpa [u, no (.inl ⟨n, u⟩)] using placed m false)))
    · exact (placed m false).elim (fun e => .inl (.inl (inRing (self_copy S (by simp [u])) (by simpa [u] using e))))
        fun e => .inl (.inr (mem_marks.1 (pm.1.has m e)))
    · refine (placed m false).elim (fun e => .inl (.inl (inRing (self_copy S (by simp [u])) (by simpa [u] using e)))) fun e => ?_
      obtain ⟨y, hy, e⟩ := pm.1.has m e
      exact (List.mem_append.1 hy).elim (fun c => .inl (.inr (mem_marks.1 ⟨y, c, e⟩))) fun c => .inr (mem_marks.1 ⟨y, c, e⟩)
    · exact .inl (.inr (mem_marks.1 (pm.1.has m (by simpa [no (.inr u)] using placed m false))))
    · exact (placed m true).elim (fun e => .inl (.inl (inRing (self_copy S (by simp [u])) (by simpa [u] using e))))
        fun e => .inl (.inr (mem_marks.1 (pm.1.has m e)))
  · rintro ((⟨parts, hp, p, c, rfl⟩ | ⟨p, c, rfl⟩) | ⟨p, c, rfl⟩)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
      exact ⟨_, .inr (ring i hi).1, ((ring i hi).2.1.part c).1⟩
    · obtain ⟨b, m, -⟩ := prim p c
      exact ⟨_, .inl rfl, m.1⟩
    · exact ⟨_, .inl rfl, (resid p c).1.1⟩
  · rintro ⟨o, m⟩
    have u := prime (ho.2 o)
    simp only [PrimeMarks, u] at pm
    exact .inl (.inr ⟨ho.2 o, mem_marks.1 (pm.1.has m (by simpa [(S.primes w m).2.2 (.inr u)] using placed m false))⟩)
  · rintro ((c | ⟨o, p, c, rfl⟩) | c)
    · exact c.elim
    · obtain ⟨b, m, -⟩ := prim p c
      exact ⟨ho.1 o, m.1⟩
    · exact c.elim

end Refine.SeedEngine.Batch.Proof.Num
