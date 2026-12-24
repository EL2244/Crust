import Refine.SeedEngine.Proof.Numbers.WideState
/-! # One group of seeds joins the sums of eight bytes -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Num
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Draw
open seed_engine.program hiding Ring Unit Numbers
open Common (Bytes)
open Refine.Mldsa (read)

variable {u : program.Unit} {own : Bool} {n m room count t c : ℕ} {w : ℕ → Fp} {Y Z : ℕ → ℕ → ℕ} {x : draw.numbers.Wide}

theorem product_lt (a : U64) {b : U64} {y} (h : IsP b y) : a.val * b.val < 2 ^ 113 :=
  (Nat.mul_lt_mul'' (show a.val < 2 ^ 64 from a.hBounds) (h.1.trans (show wideP < 2 ^ 49 by decide))).trans_le (by norm_num)
/-- The strings of set t join the sums. -/
theorem add_set (totals : Slice U128) (xs : Slice U64) (weight : U64) {ups} (h : Primed u own room xs.val.length t c w Y totals.val ups)
    (s : Strung u) (hl : totals.val.length = 2 * room) (hx : xs.val.length ≤ room) (hc : c < 2 ^ 14) (ht : t < 2 ^ 22) (hw : IsP weight (w t))
    (hY : ∀ i < xs.val.length, (xs.val[i]!).val = Y t i) : draw.numbers.add_strings totals xs weight own ⦃ r =>
      r.val.length = 2 * room ∧ Primed u own room xs.val.length (t + 1) (c + 1) w Y r.val ups ⦄ := by
  have lt (i : ℕ) : (xs.val[i]!).val < 2 ^ 64 := (xs.val[i]!).hBounds
  refine spec_mono (add_strings_wide totals xs weight own hl hx (fun i hi => ?_) fun o i hi => ?_) fun r ⟨l, p⟩ =>
    ⟨l, fun _ i hi => ?_, fun e => by rcases s with s | s <;> rw [s] at e <;> cases e⟩
  · have := (h.strings s i hi).1.2
    have := product_lt xs.val[i]! hw
    omega
  · have := ((h.strings s i hi).2 o).2
    have := lt i
    omega
  · obtain ⟨⟨a, b⟩, d⟩ := h.strings s i hi
    obtain ⟨p1, p2⟩ := p i (by omega)
    have := product_lt xs.val[i]! hw
    have := lt i
    rw [if_pos hi] at p1
    refine ⟨⟨?_, by omega⟩, fun o => ?_⟩
    · rw [p1, Finset.sum_range_succ, ← a, ← hY i hi, ← hw.2, resP]; push_cast; ring
    · rw [if_pos ⟨o, hi⟩] at p2
      have := (d o).2
      exact ⟨by rw [p2, Finset.sum_range_succ, ← (d o).1, ← hY i hi]; push_cast; rfl, by omega⟩

theorem head_get {T : Type} [Inhabited T] {l : List T} {a i : ℕ} (hi : i < a) (ha : a ≤ l.length) : (l.slice 0 a)[i]! = l[i]! := by
  rw [List.getElem!_slice _ _ _ _ (by omega), Nat.zero_add]
theorem put_head {T : Type} [Inhabited T] {l r : List T} {i : ℕ} (hi : i < r.length) (ha : r.length ≤ l.length) : (l.setSlice! 0 r)[i]! = r[i]! := by
  rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), Nat.sub_zero]

theorem wide_second (W : Words64) [X : Ext] {aes} (A : Aes X aes) {G : Region} (hu : WideUnit G.unit) (h : WideShape G.unit own n m room x)
    (k : keys.Keys) (key : Array U8 64#usize) (a cnt : Usize) (primes : draw.numbers.Primes) (U : U32) {base : ℕ} (ha : a.val < 2 ^ 56)
    (hb : Strung G.unit → 4 * a.val = 4 * G.start.val + 2 * base) (hr : cnt.val ≤ room) (hr' : room < 2 ^ 20) (hc : c < 2 ^ 14) (ht : t < 2 ^ 22)
    (hw : draw.numbers.Primes.of primes U ⦃ r => IsP r (w t) ⦄)
    (hx : ∀ i < cnt.val, (x.x.all.val[i]!).val = numberAt aes k.terms.long G (bytes key.val) (base + i))
    (hY : ∀ i < cnt.val, Y t i = pieceP aes k.terms.long G (bytes key.val) (base + i))
    (hp : Primed G.unit own room cnt.val t c w Y x.totals.val x.ups.val) :
    draw.numbers.Wide.second x k key a cnt primes U ⦃ x' => WideShape G.unit own n m room x' ∧
      Primed G.unit own room cnt.val (t + 1) (c + 1) w Y x'.totals.val x'.ups.val ∧ x'.split = x.split ∧ x'.sums = x.sums ∧
      (G.unit ≠ .Prime → ∀ i < cnt.val, (x'.x.all.val[i]!).val = pieceZ aes k.terms.long G (bytes key.val) (base + i)) ⦄ := by
  have um := umax W
  have la := h.all
  have eu := h.unit
  have mended (s : Strung G.unit) {β : Type} (f : alloc.vec.Vec U64 → Slice U128 → Result β) (post : β → Prop)
      (hf : ∀ v r, v.val.length = room → (∀ i < cnt.val, (v.val[i]!).val = stringAt aes k.terms.long G (bytes key.val) (base + i)) →
        r.val.length = 2 * room → Primed G.unit own room cnt.val (t + 1) (c + 1) w Y r.val x.ups.val → f v r ⦃ post ⦄) : (do
      let i ← 4#usize * a
      let (s, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U64) x.x.all { «end» := cnt }
      let s1 ← draw.numbers.mend k key i s
      let s3 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice U64) (back s1) { «end» := cnt }
      let i1 ← draw.numbers.Primes.of primes U
      let s4 ← draw.numbers.add_strings x.totals.slice s3 i1 x.own
      f (back s1) s4) ⦃ post ⦄ := by
    step as ⟨i, hi⟩
    step with alloc.vec.Vec.index_mut_RangeTo_spec x.x.all ⟨cnt⟩ (show cnt.val ≤ x.x.all.val.length by omega) as ⟨y, back, y1, y2, y3⟩
    have y2 : y.val.length = cnt.val := y2
    step with mend_wide W A k key i y (by omega) as ⟨r, r1, r2⟩
    have e : (back r).val = x.x.all.val.setSlice! 0 r.val := y3 r
    have lb : (back r).val.length = room := by rw [e, List.length_setSlice!, la]
    have g : ∀ j < cnt.val, ((back r).val[j]!).val = stringAt aes k.terms.long G (bytes key.val) (base + j) := fun j hj => by
      rw [e, put_head (by omega) (by omega), r2 j (by omega), y1, head_get hj (by omega), hx j hj, stringAt, hi, hb s]
      congr 2; omega
    step with alloc.vec.Vec.index_RangeTo_spec (back r) ⟨cnt⟩ (show cnt.val ≤ (back r).val.length by omega) as ⟨z, z1, z2⟩
    have z2 : z.val.length = cnt.val := z2
    step with hw as ⟨wt, hwt⟩
    have lt := h.totals
    rw [if_pos s] at lt
    rw [h.owns]
    refine spec_bind (add_set x.totals.slice z wt (z2 ▸ hp) s lt (by omega) hc ht hwt fun j hj => ?_) fun r' ⟨l', p'⟩ => hf _ _ lb g l' (z2 ▸ p')
    rw [z1, head_get (by omega) (by omega), g j (by omega), hY j (by omega), pieceP]
    rcases s with s | s <;> simp [s]
  unfold draw.numbers.Wide.second
  simp only [unit_eq', bind_tc_ok, alloc.vec.Vec.deref_mut, lift, uncurry_apply_pair]
  rcases hu with ⟨s, e, -⟩ | e | e | e
  · rw [if_neg (by simp [eu, e]), if_neg (by simp [eu, e]), if_neg (by simp [eu, e])]
    refine (spec_ok _).2 ⟨h, ⟨fun z => ?_, fun z => ?_⟩, rfl, rfl, fun _ i hi => by rw [hx i hi, pieceZ, if_neg (by simp [e])]⟩
    · rcases z with z | z <;> rw [e] at z <;> cases z
    · rw [e] at z; cases z
  · rw [if_pos (by simp [eu, e])]
    step with alloc.vec.Vec.index_RangeTo_spec x.x.all ⟨cnt⟩ (show cnt.val ≤ x.x.all.val.length by omega) as ⟨z, z1, z2⟩
    have z2 : z.val.length = cnt.val := z2
    step with hw as ⟨wt, hwt⟩
    refine spec_bind (add_up_spec narrow_holds.2.2.1 x.ups.slice z wt (z2 ▸ hp.ups e) (by omega) ht hwt) fun r p => (spec_ok _).2 ?_
    rw [z2] at p
    refine ⟨{ h with ups := by rw [if_pos e]; exact p.1 }, ⟨fun z => ?_, fun _ => ⟨p.1, fun i hi => ?_⟩⟩, rfl, rfl,
      fun _ i hi => by rw [hx i hi, pieceZ, if_neg (by simp [e])]⟩
    · rcases z with z | z <;> rw [e] at z <;> cases z
    · obtain ⟨p1, p2, p3⟩ := p.2 i hi
      refine ⟨p1, p2, p3.trans ?_⟩
      beta_reduce
      rw [Finset.sum_range_succ, z1, head_get hi (by omega), hx i hi, hY i hi, pieceP, if_pos e]
  · rw [if_neg (by simp [eu, e]), if_pos (by simp [eu, e])]
    refine mended (.inl e) (fun v r => ok { x with x := { x.x with all := v }, totals := ⟨r⟩ }) _ fun v r lv _ lr p => ?_
    exact (spec_ok _).2 ⟨{ h with all := lv, totals := by rw [if_pos (.inl e)]; exact lr }, p, rfl, rfl, fun ne => absurd e ne⟩
  · rw [if_neg (by simp [eu, e]), if_neg (by simp [eu, e]), if_pos (by simp [eu, e])]
    refine mended (.inr e) (fun v r => do
      let (s5, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U64) v { «end» := cnt }
      let s6 ← draw.numbers.down s5
      ok { x with x := { x.x with all := back s6 }, totals := ⟨r⟩ }) _ fun v r lv g lr p => ?_
    step with alloc.vec.Vec.index_mut_RangeTo_spec v ⟨cnt⟩ (show cnt.val ≤ v.val.length by omega) as ⟨y, back, y1, y2, y3⟩
    have y2 : y.val.length = cnt.val := y2
    refine spec_bind (down_spec y) fun d ⟨d1, d2⟩ => (spec_ok _).2 ?_
    have e' : (back d).val = v.val.setSlice! 0 d.val := y3 d
    refine ⟨{ h with all := by show (back d).val.length = _; rw [e', List.length_setSlice!, lv], totals := by rw [if_pos (.inr e)]; exact lr },
      p, rfl, rfl, fun _ i hi => ?_⟩
    show ((back d).val[i]!).val = _
    rw [e', put_head (by omega) (by omega), d2 i (by omega), y1, head_get hi (by omega), g i hi, pieceZ, if_pos e]

/-- The pieces of the held set number j, from place base on, and its weights. -/
def zOf (aes : Cipher) (k : keys.Keys) (streams : List (Array U8 64#usize)) (G : Region) (base j i : ℕ) : ℕ :=
  pieceZ aes k.terms.long G (keyAt streams (heldOf k G)[j]!) (base + i)
def pOf (aes : Cipher) (k : keys.Keys) (streams : List (Array U8 64#usize)) (G : Region) (base j i : ℕ) : ℕ :=
  pieceP aes k.terms.long G (keyAt streams (heldOf k G)[j]!) (base + i)
def wOf (k : keys.Keys) (G : Region) (j : ℕ) : Fp := weightP k (heldOf k G)[j]!

theorem wide_read (W : Words64) [X : Ext] {aes} (A : Aes X aes) {k : keys.Keys} {G : Region} (streams : Slice (Array U8 64#usize))
    (C : Scene k streams.val G) (hu : WideUnit G.unit) (hn : G.unit = .Prime → n = 0) (h : WideShape G.unit own n m room x) (h16 : 16 ∣ room)
    (hr' : room < 2 ^ 20) (s : draw.numbers.Seeds) (hh : nats s.held.val = heldOf k G) (hs : WeighsP k s.primes)
    (hf : s.first.val ≤ (heldOf k G).length) (reader : long.Reader) (hr : Reads reader k.terms.long) (a nb : Usize) {b : ℕ}
    (ha : a.val = G.start.val + b) (hb : b + nb.val < 2 ^ 40) (hc : 16 / unitSize G.unit * nb.val ≤ room) (hc' : c + 8 ≤ 2 ^ 14)
    (hp : Primed G.unit own room (16 / unitSize G.unit * nb.val) s.first.val c (wOf k G) (pOf aes k streams.val G (16 / unitSize G.unit * b))
      x.totals.val x.ups.val) :
    draw.numbers.Wide.read x s k streams reader (a, nb) ⦃ x' reader' => let g := min 8 ((heldOf k G).length - s.first.val)
      Reads reader' k.terms.long ∧ WideShape G.unit own n m room x' ∧ x'.sums = x.sums ∧
      Primed G.unit own room (16 / unitSize G.unit * nb.val) (s.first.val + g) (c + 8) (wOf k G)
        (pOf aes k streams.val G (16 / unitSize G.unit * b)) x'.totals.val x'.ups.val ∧
      Celled (16 / unitSize G.unit * nb.val) s.first.val g (zOf aes k streams.val G (16 / unitSize G.unit * b)) x'.split.val ⦄ := by
  have um := umax W
  have size := hu.size
  have hsz := h.size
  have most := (held_le k G).trans (sets_most C.fit)
  have st := C.start
  have lh : s.held.val.length = (heldOf k G).length := by rw [← hh, nats_length]
  unfold draw.numbers.Wide.read
  have : x.x.size.val ≠ 0 := by omega
  step as ⟨each, he⟩
  have he : each.val = 16 / unitSize G.unit := by rw [he, hsz]
  rw [← he] at hc hp ⊢
  step as ⟨cnt, hcnt⟩
  step as ⟨left, hleft⟩
  step as ⟨g, hg⟩
  have hg : g.val = min 8 ((heldOf k G).length - s.first.val) := by rw [hg]; simp [group_eight, hleft, lh]
  rw [← hcnt] at hc hp ⊢
  rw [← hg]
  unfold draw.numbers.Wide.read_loop
  refine index_loop _ (fun j (z : draw.numbers.Wide × long.Reader) => Reads z.2 k.terms.long ∧ WideShape G.unit own n m room z.1 ∧ z.1.sums = x.sums ∧
    Primed G.unit own room cnt.val (s.first.val + j) (c + j) (wOf k G) (pOf aes k streams.val G (each.val * b)) z.1.totals.val z.1.ups.val ∧
    Celled cnt.val s.first.val j (zOf aes k streams.val G (each.val * b)) z.1.split.val) _ _ _ _ (by simp)
    ⟨hr, h, rfl, hp, fun _ _ hj => absurd hj (by simp)⟩ ?_ ?_
  · rintro j it it' ⟨y, rd⟩ hj e ⟨r1, hy, e1, p1, c1⟩
    dsimp only at r1 hy e1 p1 c1
    simp only [draw.numbers.Wide.read_loop.body, e, bind_tc_ok]
    step as ⟨i3, h3⟩
    have lt : s.first.val + j.val < (heldOf k G).length := by omega
    refine spec_bind (cell_spec s.held i3 (by omega)) fun i hi => ?_
    have ei : i.val = (heldOf k G)[s.first.val + j.val]! := by rw [hi, ← hh, Residue.nats_get, h3]
    have il : i.val < k.sets.val.length := ei ▸ held_lt lt
    step with Residue.slice_at_spec streams i (C.length ▸ il) as ⟨key, hkey⟩
    have ek : bytes key.val = keyAt streams.val (heldOf k G)[s.first.val + j.val]! := by rw [hkey, ← ei]; rfl
    refine spec_bind (pour_spec W A r1 key a nb y.x (by omega)
      (I := RowUp (longTape aes k.terms.long (bytes key.val)) a.val nb.val 0 (unitSize G.unit) y.x.all.val)
      ⟨hy.first, hy.size, rfl, by simp, fun _ _ => rfl⟩ _
      (rows_keeps W narrow_holds.2.2.1 _ size (by simp only [UScalarTy.numBits]; omega) (by rw [hy.all, ← he]; omega))) ?_
    rintro ⟨rd', row⟩ ⟨r2, q1, q2, q3, q4, -⟩
    simp only [uncurry_apply_pair]
    step with Residue.slice_at_spec streams i (C.length ▸ il) as ⟨key', hkey'⟩
    obtain rfl : key' = key := hkey'.trans hkey.symm
    refine spec_bind (cell_spec k.sets i il) fun U hU => ?_
    rw [getElem!_pos k.sets.val _ il] at hU
    have mul : unitSize G.unit * each.val = 16 := by rw [he]; rcases size with z | z | z <;> rw [z]
    refine spec_bind (wide_second W A hu (x := { y with x := row }) { hy with first := q1, size := q2, all := q3.trans hy.all } k key' a cnt s.primes U
      (base := each.val * b) (by omega) (fun z => ?_) hc hr' (by omega) (by omega) (by rw [hU, wOf, ← ei]; exact (hs i.val il).1) (fun l hl => ?_)
      (fun l _ => by rw [pOf, ek]) p1) fun y1 ⟨s1, p2, e2, e3, z1⟩ => ?_
    · have : each.val = 2 := by rw [he]; rcases z with z | z <;> rw [z] <;> rfl
      rw [this]; omega
    · have := q4 l (by rw [← he]; omega)
      rw [Nat.zero_add] at this
      refine this.trans ?_
      rw [numberAt, ha, Nat.mul_add (unitSize _), ← Nat.mul_assoc, mul]
      congr 2; omega
    refine spec_bind (wide_part s1 h16 j cnt (by omega) hc (first := s.first.val) (Z := zOf aes k streams.val G (each.val * b))
      (fun n0 l hl => by rw [z1 (mt hn n0) l hl, zOf, ek]) (e2 ▸ c1)) fun y2 ⟨s2, c2, e4, e5, e6⟩ => ?_
    exact (spec_ok _).2 ⟨_, rfl, r2, s2, e4.trans (e3.trans e1), e5 ▸ e6 ▸ p2, c2⟩
  · rintro it it' ⟨y, rd⟩ e ⟨r1, hy, e1, p1, c1⟩
    simp only [draw.numbers.Wide.read_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, r1, hy, e1, p1.more (by omega), c1⟩

end Refine.SeedEngine.Batch.Proof.Num
