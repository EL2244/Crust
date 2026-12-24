import Refine.SeedEngine.Proof.Draw.ShortStep
import Refine.SeedEngine.Proof.Numbers.Tables
import Refine.SeedEngine.Proof.Numbers.Leaves
/-! # One group of sets, for sums of two or four bytes -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Num
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Draw
open seed_engine.program hiding Ring Unit Numbers
open Common (Bytes)
open Refine.Mldsa (read)

variable {ty : UScalarTy} {inst : draw.kernels.Number (UScalar ty)} {aes : Cipher} {k : keys.Keys} {streams : List (Array U8 64#usize)}
  {G : Region} {L : Layout} {room cnt a j n : ℕ}

theorem is_up (u : program.Unit) : program.Unit.Insts.CoreCmpPartialEqUnit.eq u .Up = ok (decide (u = .Up)) := by
  cases u <;> simp [program.Unit.Insts.CoreCmpPartialEqUnit.eq, read_discriminant, program.Unit.read_discriminant]
theorem is_small (u : program.Unit) : program.Unit.Insts.CoreCmpPartialEqUnit.eq u .Small = ok (decide (u = .Small)) := by
  cases u <;> simp [program.Unit.Insts.CoreCmpPartialEqUnit.eq, read_discriminant, program.Unit.read_discriminant]

/-- The key of held set number j of the family. -/
def keyOf (k : keys.Keys) (streams : List (Array U8 64#usize)) (G : Region) (j : ℕ) : Bytes := keyAt streams (heldOf k G)[j]!
/-- The sizes of the memory, for n slots and planes of room places. -/
structure Shape (k : keys.Keys) (G : Region) (n room : ℕ) (x : draw.numbers.Narrow (UScalar ty)) : Prop where
  unit : x.unit = G.unit
  wide : x.room.val = room
  size : x.x.size.val = unitSize G.unit
  all : x.x.all.val.length = 8 * room
  sums : x.sums.val.length = n * (degreeOf k.terms * room)
  halves : x.halves.val.length = if G.unit = .Up then 2 * room else 0
  both : x.both.val.length = if G.unit = .Small then 2 * room else 0
  low : x.low.val.length = if G.unit = .Small then room else 0
  run : x.run.val.length = degreeOf k.terms * room
/-- The sums modulo P and q over the first j sets, on cnt places from place a on. -/
def Seconds (aes : Cipher) (k : keys.Keys) (streams : List (Array U8 64#usize)) (G : Region) (room cnt a j : ℕ) (halves : List U64)
    (both : List U128) : Prop :=
  let x (g i : ℕ) : ℕ := pieceP aes k.terms.long G (keyOf k streams G g) (a + i)
  (G.unit = .Up → Halves room cnt j halves fun i => ∑ g ∈ Finset.range j, weightP k (heldOf k G)[g]! * x g i) ∧
  (G.unit = .Small → Smalls room cnt j both (fun i => ∑ g ∈ Finset.range j, weightP k (heldOf k G)[g]! * x g i)
    fun i => ∑ g ∈ Finset.range j, Draw.weightQ k 0 (heldOf k G)[g]! * x g i)
theorem Halves.congr {c l T T'} (h : Halves room cnt c l T) (e : ∀ i < cnt, T i = T' i) : Halves room cnt c l T' :=
  ⟨h.1, fun i hi => ⟨(h.2 i hi).1, (h.2 i hi).2.1, (h.2 i hi).2.2.trans (e i hi)⟩⟩
theorem Smalls.congr {c l T T' U U'} (h : Smalls room cnt c l T U) (e : ∀ i < cnt, T i = T' i ∧ U i = U' i) : Smalls room cnt c l T' U' :=
  ⟨h.1, fun i hi => ⟨(h.2 i hi).1, (h.2 i hi).2.1, fun q => ⟨((h.2 i hi).2.2 q).1.trans (e i q).1, ((h.2 i hi).2.2 q).2.trans (e i q).2⟩⟩⟩

theorem second_spec (hi : SeedEngine.Numbers inst) (hk : Keyed k) (x : draw.numbers.Narrow (UScalar ty)) (count : Usize) (primes : draw.numbers.Primes)
    (hp : WeighsP k primes) (hj : j < (heldOf k G).length) (h : Shape k G n room x) (hc : count.val ≤ room)
    (hf : x.x.first.val + count.val ≤ 8 * room) (h2 : Seconds aes k streams G room count.val a j x.halves.val x.both.val)
    (hx : ∀ i < count.val, (x.x.all.val[x.x.first.val + i]!).val = numberAt aes k.terms.long G (keyOf k streams G j) (a + i)) :
    draw.numbers.Narrow.second inst x count primes (k.sets.val[(heldOf k G)[j]!]'(held_lt hj)) ⦃ r => Shape k G n room r ∧ r.x = x.x ∧
      r.sums = x.sums ∧ Seconds aes k streams G room count.val a (j + 1) r.halves.val r.both.val ⦄ := by
  have big := x.x.all.property
  have all := h.all
  have few : j < 2 ^ 22 := hj.trans_le ((held_le k G).trans (sets_most hk))
  obtain ⟨p1, p2⟩ := hp _ (held_lt hj)
  unfold draw.numbers.Narrow.second
  have hu := h.unit
  rw [is_up, is_small, bind_tc_ok]
  split
  · rename_i u
    have u : G.unit = .Up := by simpa [hu] using u
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    step as ⟨i, e⟩
    step as ⟨s, g1, g2⟩
    have g2 : s.val.length = count.val := by have : s.val.length = _ := g2; omega
    step with p1 as ⟨y, hy⟩
    refine spec_bind (add_up_spec hi x.halves.slice s y (g2 ▸ h2.1 u) (by omega) few hy) fun r hr => ?_
    refine (spec_ok _).2 ⟨{ h with halves := by rw [if_pos u]; exact hr.1 }, rfl, rfl, fun _ => ?_, fun c => by rw [u] at c; cases c⟩
    rw [g2] at hr
    refine hr.congr fun t ht => ?_
    rw [Finset.sum_range_succ, g1, List.getElem!_slice _ _ _ _ (by omega), hx t ht]
    simp only [pieceP, if_pos u]
  · rename_i u
    have u : G.unit ≠ .Up := by simpa [hu] using u
    rw [bind_tc_ok]
    split
    · rename_i v
      have v : G.unit = .Small := by simpa [hu] using v
      simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
      step as ⟨i, e⟩
      step as ⟨s, g1, g2⟩
      have g2 : s.val.length = count.val := by have : s.val.length = _ := g2; omega
      step with p1 as ⟨y, hy⟩
      step with p2 as ⟨z, hz⟩
      refine spec_bind (add_small_spec hi x.both.slice s y z (g2 ▸ h2.2 v) (by omega) few hy hz) fun r hr => ?_
      refine (spec_ok _).2 ⟨{ h with both := by rw [if_pos v]; exact hr.1 }, rfl, rfl, fun c => absurd c u, fun _ => ?_⟩
      rw [g2] at hr
      refine hr.congr fun t ht => ?_
      rw [Finset.sum_range_succ, Finset.sum_range_succ, g1, List.getElem!_slice _ _ _ _ (by omega), hx t ht]
      simp only [pieceP, if_neg u, if_pos v, and_self]
    · rename_i v
      exact (spec_ok _).2 ⟨h, rfl, rfl, fun c => absurd c u, fun c => absurd c (by simpa [hu] using v)⟩

theorem group_val : draw.kernels.GROUP.val = 8 := by unfold draw.kernels.GROUP; rfl
/-- The rows hold the numbers of the group of sets from number f on. -/
def Rows (aes : Cipher) (k : keys.Keys) (streams : List (Array U8 64#usize)) (G : Region) (room cnt a f upto : ℕ) (all : List (UScalar ty)) : Prop :=
  ∀ g < upto, f + g < (heldOf k G).length → ∀ i < cnt, (all[g * room + i]!).val = numberAt aes k.terms.long G (keyOf k streams G (f + g)) (a + i)

theorem read_spec (W : Words64) [X : Ext] (A : Aes X aes) (hi : SeedEngine.Numbers inst) (streams : Slice (Array U8 64#usize))
    (C : Scene k streams.val G) (hs : unitSize G.unit = 2 ∨ unitSize G.unit = 4) (hb : 8 * unitSize G.unit ≤ ty.numBits)
    (x : draw.numbers.Narrow (UScalar ty)) (s : draw.numbers.Seeds) (hh : nats s.held.val = heldOf k G) (hp : WeighsP k s.primes)
    (hf : s.first.val < (heldOf k G).length) (sets : Slice U32) (es : sets.val = k.sets.val) (reader : long.Reader)
    (hr : Reads reader k.terms.long) (start len : Usize) {b : ℕ} (e1 : start.val = G.start.val + b) (e2 : a = 16 / unitSize G.unit * b)
    (e3 : cnt = 16 / unitSize G.unit * len.val) (hl : start.val + len.val < 2 ^ 56) (hc : cnt ≤ room) (h : Shape k G n room x)
    (h2 : Seconds aes k streams.val G room cnt a s.first.val x.halves.val x.both.val) :
    draw.numbers.Narrow.read inst x s sets streams reader (start, len) ⦃ r reader' => Reads reader' k.terms.long ∧ Shape k G n room r ∧
      r.sums = x.sums ∧ Seconds aes k streams.val G room cnt a (min (s.first.val + 8) (heldOf k G).length) r.halves.val r.both.val ∧
      Rows aes k streams.val G room cnt a s.first.val 8 r.x.all.val ⦄ := by
  have lh : s.held.val.length = (heldOf k G).length := by rw [← hh, nats_length]
  have big := s.held.property
  have g8 := group_val
  obtain ⟨each, he, hm⟩ : ∃ each, 16 / unitSize G.unit = each ∧ unitSize G.unit * each = 16 := by rcases hs with e | e <;> simp [e]
  unfold draw.numbers.Narrow.read
  step as ⟨i1, f1⟩
  step as ⟨i2, f2⟩
  have f2 : i2.val = min 8 ((heldOf k G).length - s.first.val) := by rw [f2, ← lh, ← g8]; simp [f1]
  unfold draw.numbers.Narrow.read_loop
  refine index_loop _ (fun g (z : draw.numbers.Narrow (UScalar ty) × long.Reader) => Reads z.2 k.terms.long ∧ Shape k G n room z.1 ∧
    z.1.sums = x.sums ∧ Seconds aes k streams.val G room cnt a (s.first.val + g) z.1.halves.val z.1.both.val ∧
    Rows aes k streams.val G room cnt a s.first.val g z.1.x.all.val) _ _ _ _ (by simp) ⟨hr, h, rfl, h2, fun _ c => by simp at c⟩ ?_ ?_
  · rintro g it it' ⟨y, rd⟩ hg e ⟨r1, r2, r3, r4, r5⟩
    dsimp only at r1 r2 r3 r4 r5
    have hj : s.first.val + g.val < (heldOf k G).length := by omega
    have big' := y.x.all.property
    have all := r2.all
    have wide := r2.wide
    have pl := plane_le (n := room) (show g.val < 8 by omega)
    simp only [draw.numbers.Narrow.read_loop.body, e, bind_tc_ok]
    step as ⟨i, hi'⟩
    refine spec_bind (cell_spec s.held i (by omega)) fun t ht => ?_
    have ht : t.val = (heldOf k G)[s.first.val + g.val]! := by rw [ht, ← hh, Residue.nats_get, hi']
    have lt := ht ▸ held_lt hj
    have : g.val * y.room.val ≤ Usize.max := by rw [wide]; omega
    step as ⟨f, hf'⟩
    rw [wide] at hf'
    refine spec_bind (Residue.slice_at_spec streams t (C.length ▸ lt)) fun key hkey => ?_
    have hkey : bytes key.val = keyOf k streams.val G (s.first.val + g.val) := by rw [hkey, keyOf, keyAt, ht]
    refine spec_bind (pour_spec W A r1 key start len { y.x with first := f } hl (I := RowUp (longTape aes k.terms.long (bytes key.val)) start.val len.val f.val
      (unitSize G.unit) y.x.all.val) ⟨rfl, r2.size, rfl, by simp, fun _ _ => rfl⟩ _
      (rows_keeps W hi _ (hs.imp_right .inl) hb (by omega))) ?_
    rintro ⟨rd', z⟩ ⟨q1, q2, q3, q4, q5, q6⟩
    have : z.size.val ≠ 0 := by omega
    step as ⟨i5, e5⟩
    have e5 : i5.val = each := by rw [e5, q3, ← he]
    have : i5.val * len.val ≤ Usize.max := by rw [e5, ← he, ← e3]; omega
    step as ⟨i6, e6⟩
    have e6 : i6.val = cnt := by rw [e6, e5, e3, he]
    step as ⟨U, hU⟩
    have hU : U = k.sets.val[(heldOf k G)[s.first.val + g.val]!]'(held_lt hj) := by rw [hU]; simp only [es, ht]
    have row : ∀ i < cnt, (z.all.val[z.first.val + i]!).val =
        numberAt aes k.terms.long G (keyOf k streams.val G (s.first.val + g.val)) (a + i) := fun i hi => by
      rw [q2, q5 i (e3 ▸ hi), numberAt, hkey, e1, e2, he, Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, hm, Nat.add_assoc]
    subst e6
    rw [hU]
    refine spec_bind (second_spec (aes := aes) (streams := streams.val) (a := a) (n := n) hi C.fit { y with x := z } i6 s.primes hp hj
      { r2 with size := q3, all := q4.trans all } hc (by show z.first.val + _ ≤ _; omega) r4 row) fun y' ⟨t1, t2, t3, t4⟩ => ?_
    refine (spec_ok _).2 ⟨_, rfl, q1, t1, t3.trans r3, t4, fun d hd hd' i hi => ?_⟩
    rw [t2]
    by_cases c : d = g.val
    · subst c; rw [← row i hi, q2, hf']
    · have := plane_le (n := room) (show d < g.val by omega)
      dsimp only
      rw [q6 _ (.inl (by omega))]
      exact r5 d (by omega) hd' i hi
  · rintro it it' ⟨y, rd⟩ e ⟨r1, r2, r3, r4, r5⟩
    simp only [draw.numbers.Narrow.read_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, r1, r2, r3, ?_, fun g hg hg' => r5 g (by omega) hg'⟩
    rwa [show min (s.first.val + 8) (heldOf k G).length = s.first.val + i2.val by omega]

/-- The sums in the Galois ring over the first j sets, for the slots under upto. -/
def Sums (aes : Cipher) (k : keys.Keys) (streams : List (Array U8 64#usize)) (G : Region) (L : Layout) (Wd room cnt a : ℕ) (j : ℕ → ℕ)
    (sums : List (UScalar ty)) : Prop := ∀ s < L.slots.length, ∀ c < degreeOf k.terms, ∀ i < cnt,
  (sums[s * (degreeOf k.terms * room) + blockAt (degreeOf k.terms) Wd c i]!).val ≡ ∑ g ∈ Finset.range (j s),
    numberAt aes k.terms.long G (keyOf k streams G g) (a + i) * wordG k L.slots[s]! (heldOf k G)[g]! c [MOD 2 ^ ty.numBits]
theorem sum_group (f len : ℕ) (hf : f ≤ len) (x : ℕ → ℕ) :
    ∑ g ∈ Finset.range (min (f + 8) len), x g = ∑ g ∈ Finset.range f, x g + ∑ g ∈ Finset.range 8, if f + g < len then x (f + g) else 0 := by
  rw [show min (f + 8) len = f + min 8 (len - f) by omega, Finset.sum_range_add, ← Finset.sum_filter]
  congr 2
  ext g; simp only [Finset.mem_range, Finset.mem_filter]; omega

theorem weigh_spec (W : Words64) (hi : SeedEngine.Numbers inst) (hk : Keyed k) (hL : L.Ok k G) (M Wd : Usize) (hM : M.val = degreeOf k.terms)
    (h0 : 0 < Wd.val) (hW : Wd.val ∣ room) (h64 : Wd.val ≤ 64) (x : draw.numbers.Narrow (UScalar ty)) (w : Slice draw.numbers.Weights)
    (s : draw.numbers.Seeds) (hT : Tabled k G L s w.val) (hf : s.first.val < (heldOf k G).length) (sets : Slice U32)
    (es : sets.val = k.sets.val) (count : Usize) (hc : count.val ≤ room) (h : Shape k G L.slots.length room x)
    (h1 : Rows aes k streams G room count.val a s.first.val 8 x.x.all.val)
    (h2 : Sums aes k streams G L Wd.val room count.val a (fun _ => s.first.val) x.sums.val) :
    draw.numbers.Narrow.weigh M Wd inst x w s sets count ⦃ r w' => Tabled k G L s w'.val ∧ Shape k G L.slots.length room r ∧
      r.halves = x.halves ∧ r.both = x.both ∧
      Sums aes k streams G L Wd.val room count.val a (fun _ => min (s.first.val + 8) (heldOf k G).length) r.sums.val ⦄ := by
  have um := umax W
  have m8 := (degree_of hk.valid).1.bounds.2.1
  have lh : s.held.val.length = (heldOf k G).length := by rw [← hT.held, nats_length]
  have big := x.run.property
  have run := h.run
  have wide := h.wide
  unfold draw.numbers.Narrow.weigh
  have : M.val * x.room.val ≤ Usize.max := by rw [hM, wide]; omega
  step as ⟨len, hl⟩
  rw [hM, wide] at hl
  have key : draw.numbers.Narrow.weigh_loop M Wd inst ⟨0#usize, w.len⟩ x.room x.x x.sums w s sets count len ⦃ r v w' => r = x.x ∧
      v.val.length = x.sums.val.length ∧ Tabled k G L s w'.val ∧
      Sums aes k streams G L Wd.val room count.val a (fun _ => min (s.first.val + 8) (heldOf k G).length) v.val ⦄ := by
    unfold draw.numbers.Narrow.weigh_loop
    refine index_loop _ (fun t (z : alloc.vec.Vec (UScalar ty) × Slice draw.numbers.Weights) => z.1.val.length = x.sums.val.length ∧
      Tabled k G L s z.2.val ∧ Sums aes k streams G L Wd.val room count.val a
        (fun d => if d < t then min (s.first.val + 8) (heldOf k G).length else s.first.val) z.1.val) _ _ _ _ (by simp) ⟨rfl, hT, by simpa using h2⟩ ?_ ?_
    · rintro t it it' ⟨v, ws⟩ ht e ⟨r1, r2, r3⟩
      dsimp only at r1 r2 r3
      have ht : t.val < L.slots.length := by rw [← hT.weights.1]; simpa using ht
      have lw := r2.weights.1
      have lv := r1.trans h.sums
      have big' := v.property
      have pl := plane_le (n := degreeOf k.terms * room) ht
      simp only [draw.numbers.Narrow.weigh_loop.body, e, bind_tc_ok]
      step as ⟨u, back, hu, hback⟩
      have hu : WeighsG k L.slots[t.val]! u := by have := r2.weights.2 t.val (by omega); rwa [getElem!_pos ws.val _ (by omega), ← hu] at this
      step with group_spec W hk (hL.slots _ (by rw [getElem!_pos L.slots _ ht]; exact List.getElem_mem ht)) u hu sets es s.held.deref
        (fun i m => by rw [deref_val, hT.held] at m; exact List.mem_range.1 (List.mem_filter.1 m).1) s.first (by simp; omega) as ⟨out, u', g1, g2⟩
      have : t.val * len.val ≤ Usize.max := by rw [hl]; omega
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      have : i2.val * len.val ≤ Usize.max := by rw [hl, e2, Nat.add_mul]; omega
      step as ⟨i3, e3⟩
      rw [hl] at e1
      rw [hl, e2, Nat.add_mul, Nat.one_mul] at e3
      step as ⟨y, back1, y1, y2, y3⟩
      have y2 : y.val.length = degreeOf k.terms * room := by have : y.val.length = _ := y2; omega
      have mw : M.val * Wd.val ≤ 8 * 64 := Nat.mul_le_mul (by omega) h64
      step with narrow_holds.2.2.2 inst hi M Wd x.room count y x.x.all.deref out h0 (wide ▸ hW) (by omega) (by omega) (by omega)
        (by rw [deref_val, h.all, wide]) (by rw [hM, wide, y2]) as ⟨z, z1, z2, _⟩
      have ez : (back1 z).val = v.val.setSlice! i1.val z.val := by rw [y3]; exact Slice.setSlice!_val _ _ _
      refine ⟨_, rfl, by show (back1 z).val.length = _; rw [ez, List.length_setSlice!, r1], ⟨hT.held, hT.primes, by simp [hback, lw], fun d hd => ?_⟩,
        fun d hd c hc' i hi' => ?_⟩
      · simp only [hback, Slice.set_val_eq, List.length_set] at hd ⊢
        rw [table_set _ _ _ _ (by omega)]
        split
        · subst d; exact g1
        · exact r2.weights.2 d hd
      · have lt := blockAt_lt h0 hW hc' (hi'.trans_le hc)
        have old := r3 d hd c hc' i hi'
        dsimp only at old ⊢
        rw [ez, e1, set_weight (by omega) (by omega) d _ lt]
        by_cases q : d = t.val
        · subst q
          have lanes : i < Wd.val * ((count.val + Wd.val - 1) / Wd.val) := by
            have := Nat.div_add_mod (count.val + Wd.val - 1) Wd.val
            have := Nat.mod_lt (count.val + Wd.val - 1) h0
            omega
          have := z2 c (by omega) i lanes
          rw [Residue.nats_get, Residue.nats_get, hM, y1, List.getElem!_slice _ _ _ _ (by omega), e1] at this
          simp only [lt_irrefl, if_false] at old
          rw [if_pos rfl, this, if_pos (Nat.lt_succ_self _), sum_group _ _ hf.le]
          refine (Nat.mod_modEq _ _).trans (old.add (congrArg (· % 2 ^ ty.numBits) (Finset.sum_congr rfl fun g hg => ?_)))
          have hg := Finset.mem_range.1 hg
          rw [g2 g hg c (by omega), deref_val, deref_val, lh, hT.held, Residue.nats_get, wide]
          split
          · rw [h1 g hg ‹_› i hi']
          · rfl
        · rw [if_neg q]
          convert old using 3
          exact if_congr (by omega) rfl rfl
    · rintro it it' ⟨v, ws⟩ e ⟨r1, r2, r3⟩
      simp only [draw.numbers.Narrow.weigh_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, rfl, r1, r2, fun d hd c hc' i hi' => ?_⟩
      have := r3 d hd c hc' i hi'
      dsimp only at this ⊢
      rwa [if_pos (by simpa [hT.weights.1] using hd)] at this
  refine spec_bind key ?_
  rintro ⟨r, v, w'⟩ ⟨rfl, k2, k3, k4⟩
  exact (spec_ok _).2 ⟨k3, { h with sums := k2.trans h.sums }, rfl, rfl, k4⟩

end Refine.SeedEngine.Batch.Proof.Num
