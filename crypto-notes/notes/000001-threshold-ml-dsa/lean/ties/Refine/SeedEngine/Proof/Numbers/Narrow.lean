import Refine.SeedEngine.Proof.Numbers.NarrowGroup
/-! # Regions whose sums have two or four bytes -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Num
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Draw
open seed_engine.program hiding Ring Unit Numbers
open Common (Bytes)
open Refine.Mldsa (read)

variable {ty : UScalarTy} {inst : draw.kernels.Number (UScalar ty)} {aes : Cipher} {k : keys.Keys} {G : Region} {L : Layout} {room cnt a n : ℕ}

theorem bytes_one (u : program.Unit) (hu : (∃ s, u = .Number s) ∨ u = .Up ∨ u = .Small) :
    program.Unit.bytes u 1#usize ⦃ r => r.val = unitSize u ⦄ := by
  rcases hu with ⟨s, rfl⟩ | rfl | rfl <;> simp only [program.Unit.bytes, unitSize] <;> step as ⟨r, hr⟩ <;> simp [hr]
theorem flag_val (p : Prop) [Decidable p] : (UScalar.cast_fromBool .Usize (decide p)).val = if p then 1 else 0 := by
  by_cases h : p <;> simp [h]

theorem new_spec (W : Words64) (hi : SeedEngine.Numbers inst) (hu : (∃ s, G.unit = .Number s) ∨ G.unit = .Up ∨ G.unit = .Small)
    (slots m room : Usize) (hs : slots.val < 2 ^ 32) (hm : m.val = degreeOf k.terms) (h8 : m.val ≤ 8) (hr : room.val < 2 ^ 20) :
    draw.numbers.Narrow.new inst G.unit slots m room ⦃ Shape k G slots.val room.val ⦄ := by
  have um := umax W
  have g8 := group_val
  obtain ⟨d, hd, -⟩ := hi.zero
  have m1 : slots.val * m.val ≤ 2 ^ 32 * 8 := Nat.mul_le_mul hs.le h8
  have m2 : slots.val * m.val * room.val ≤ 2 ^ 32 * 8 * 2 ^ 20 := Nat.mul_le_mul m1 hr.le
  have m3 : m.val * room.val ≤ 8 * 2 ^ 20 := Nat.mul_le_mul h8 hr.le
  unfold draw.numbers.Narrow.new
  simp only [is_up, is_small, hd, lift, bind_tc_ok]
  have up := flag_val (G.unit = .Up)
  have small := flag_val (G.unit = .Small)
  generalize UScalar.cast_fromBool .Usize (decide (G.unit = .Up)) = x at up
  generalize UScalar.cast_fromBool .Usize (decide (G.unit = .Small)) = y at small
  have x1 : x.val ≤ 1 := by rw [up]; split <;> omega
  have y1 : y.val ≤ 1 := by rw [small]; split <;> omega
  have : draw.kernels.GROUP.val * room.val ≤ Usize.max := by rw [g8]; omega
  step as ⟨i, e0⟩
  step with fromElem_spec _ _ (hi.clone d) as ⟨v, hv⟩
  step with bytes_one _ hu as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  have : i2.val * room.val ≤ Usize.max := by rw [e2]; omega
  step as ⟨i3, e3⟩
  step with fromElem_spec _ _ (hi.clone d) as ⟨v1, hv1⟩
  step as ⟨i4, e4⟩
  have : i4.val * room.val ≤ 2 * room.val := Nat.mul_le_mul_right _ (by omega)
  step as ⟨i5, e5⟩
  step with fromElem_spec as ⟨v2, hv2⟩
  step as ⟨i6, e6⟩
  have : i6.val * room.val ≤ 2 * room.val := Nat.mul_le_mul_right _ (by omega)
  step as ⟨i7, e7⟩
  step with fromElem_spec as ⟨v3, hv3⟩
  have : y.val * room.val ≤ 1 * room.val := Nat.mul_le_mul_right _ y1
  step as ⟨i8, e8⟩
  step with fromElem_spec as ⟨v4, hv4⟩
  step as ⟨i9, e9⟩
  step with fromElem_spec as ⟨v5, hv5⟩
  refine ⟨rfl, rfl, e1, by simp [hv, e0, g8], by simp [hv1, e3, e2, hm, Nat.mul_assoc], ?_, ?_, ?_, by simp [hv5, e9, hm]⟩
  · simp only [hv2, List.length_replicate, e5, e4, up]; split <;> simp
  · simp only [hv3, List.length_replicate, e7, e6, small]; split <;> simp
  · simp only [hv4, List.length_replicate, e8, small]; split <;> simp

theorem clear_spec (hi : SeedEngine.Numbers inst) {streams} (Wd : ℕ) (x : draw.numbers.Narrow (UScalar ty)) (h : Shape k G n room x) :
    draw.numbers.Narrow.clear inst x ⦃ r => Shape k G n room r ∧ Seconds aes k streams G room cnt a 0 r.halves.val r.both.val ∧
      Sums aes k streams G L Wd room cnt a (fun _ => 0) r.sums.val ⦄ := by
  obtain ⟨d, hd, d0⟩ := hi.zero
  unfold draw.numbers.Narrow.clear
  simp only [hd, alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind (core.slice.Slice.fill.spec _ x.sums.slice d ((hi.clone d).symm ▸ (spec_ok _).2 rfl)) fun s1 ⟨l1, z1⟩ => ?_
  refine spec_bind (core.slice.Slice.fill.spec core.clone.CloneU64 x.halves.slice 0#u64 ((spec_ok _).2 rfl)) fun s2 ⟨l2, z2⟩ => ?_
  refine spec_bind (core.slice.Slice.fill.spec core.clone.CloneU128 x.both.slice 0#u128 ((spec_ok _).2 rfl)) fun s3 ⟨l3, z3⟩ => ?_
  have z1 : ∀ i : ℕ, (s1.val[i]!).val = 0 := fun i => by rw [z1]; exact Residue.replicate_zero d0 _ _
  have z2 : ∀ i : ℕ, (s2.val[i]!).val = 0 := fun i => by rw [z2]; exact Residue.replicate_zero rfl _ _
  have z3 : ∀ i : ℕ, (s3.val[i]!).val = 0 := fun i => by rw [z3]; exact Residue.replicate_zero rfl _ _
  have l2 : s2.val.length = _ := l2.trans h.halves
  have l3 : s3.val.length = _ := l3.trans h.both
  refine (spec_ok _).2 ⟨{ h with sums := l1.trans h.sums, halves := l2, both := l3 }, ⟨fun u => ⟨by rw [← if_pos u (t := 2 * room)]; exact l2,
    fun i _ => ?_⟩, fun u => ⟨by rw [← if_pos u (t := 2 * room)]; exact l3, fun i _ => ?_⟩⟩, fun s _ c _ i _ => ?_⟩
  · simp only [vec_mk_val, z2]; simp
  · simp only [vec_mk_val, z3]; simp
  · simp only [vec_mk_val, z1]; simp [Nat.ModEq]

theorem run_spec (W : Words64) [X : Ext] (A : Aes X aes) (hi : SeedEngine.Numbers inst) (streams : Slice (Array U8 64#usize))
    (C : Scene k streams.val G) (hL : L.Ok k G) (M Wd : Usize) (hM : M.val = degreeOf k.terms) (h0 : 0 < Wd.val) (hW : Wd.val ∣ room)
    (h64 : Wd.val ≤ 64) (hs : unitSize G.unit = 2 ∨ unitSize G.unit = 4) (hb : 8 * unitSize G.unit ≤ ty.numBits)
    (t : draw.numbers.Task) (hT : Tabled k G L t.seeds t.weights.val) (x : draw.numbers.Narrow (UScalar ty)) (sets : Slice U32)
    (es : sets.val = k.sets.val) (reader : long.Reader) (hr : Reads reader k.terms.long) (start len : Usize) {b : ℕ}
    (e1 : start.val = G.start.val + b) (e2 : a = 16 / unitSize G.unit * b) (e3 : cnt = 16 / unitSize G.unit * len.val)
    (hl : start.val + len.val < 2 ^ 56) (hc : cnt ≤ room) (h : Shape k G L.slots.length room x) :
    draw.numbers.Task.narrow_run M Wd inst t x sets streams reader (start, len) ⦃ t' r reader' => Reads reader' k.terms.long ∧
      Tabled k G L t'.seeds t'.weights.val ∧ t'.wires = t.wires ∧ Shape k G L.slots.length room r ∧
      Seconds aes k streams.val G room cnt a (heldOf k G).length r.halves.val r.both.val ∧
      Sums aes k streams.val G L Wd.val room cnt a (fun _ => (heldOf k G).length) r.sums.val ⦄ := by
  have um := umax W
  have g8 := group_val
  have lh : t.seeds.held.val.length = (heldOf k G).length := by rw [← hT.held, nats_length]
  have few := (held_le k G).trans (sets_most C.fit)
  unfold draw.numbers.Task.narrow_run
  step with clear_spec (aes := aes) (streams := streams.val) (L := L) (cnt := cnt) (a := a) hi Wd.val x h as ⟨y, c1, c2, c3⟩
  step as ⟨groups, hg⟩
  have hg : groups.val = ((heldOf k G).length + 7) / 8 := by rw [hg, g8, ← lh]; simp
  have key : draw.numbers.Task.narrow_run_loop M Wd inst ⟨0#usize, groups⟩ t.seeds.held t.seeds.primes t.seeds.first t.weights y sets streams reader
      (start, len) ⦃ _ v r reader' => Reads reader' k.terms.long ∧ Tabled k G L t.seeds v.val ∧ Shape k G L.slots.length room r ∧
        Seconds aes k streams.val G room cnt a (heldOf k G).length r.halves.val r.both.val ∧
        Sums aes k streams.val G L Wd.val room cnt a (fun _ => (heldOf k G).length) r.sums.val ⦄ := by
    unfold draw.numbers.Task.narrow_run_loop
    refine index_loop _ (fun g (z : Usize × alloc.vec.Vec draw.numbers.Weights × draw.numbers.Narrow (UScalar ty) × long.Reader) =>
      Reads z.2.2.2 k.terms.long ∧ Tabled k G L t.seeds z.2.1.val ∧ Shape k G L.slots.length room z.2.2.1 ∧
      Seconds aes k streams.val G room cnt a (min (8 * g) (heldOf k G).length) z.2.2.1.halves.val z.2.2.1.both.val ∧
      Sums aes k streams.val G L Wd.val room cnt a (fun _ => min (8 * g) (heldOf k G).length) z.2.2.1.sums.val) _ _ _ _ (by simp)
      ⟨hr, hT, c1, by simpa using c2, by simpa using c3⟩ ?_ ?_
    · rintro g it it' ⟨f, v, z, rd⟩ hg' e ⟨r1, r2, r3, r4, r5⟩
      dsimp only at r1 r2 r3 r4 r5
      simp only [draw.numbers.Task.narrow_run_loop.body, e, bind_tc_ok]
      have : draw.kernels.GROUP.val * g.val ≤ Usize.max := by rw [g8]; omega
      step as ⟨i1, f1⟩
      rw [g8] at f1
      have lt : i1.val < (heldOf k G).length := by omega
      rw [show min (8 * g.val) (heldOf k G).length = i1.val by omega] at r4 r5
      refine spec_bind (read_spec W A hi streams C hs hb z ⟨t.seeds.held, t.seeds.primes, i1⟩ r2.held r2.primes lt sets es rd r1 start len e1 e2 e3
        hl hc r3 r4) ?_
      rintro ⟨z1, rd1⟩ ⟨q1, q2, q3, q4, q5⟩
      have sz := q2.size
      have big := z1.x.all.property
      have all := q2.all
      simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
      have : z1.x.size.val ≠ 0 := by omega
      step as ⟨i2, f2⟩
      have f2 : i2.val = 16 / unitSize G.unit := by rw [f2, sz]
      have : i2.val * len.val ≤ Usize.max := by rw [f2, ← e3]; omega
      step as ⟨i4, f4⟩
      have f4 : i4.val = cnt := by rw [f4, f2, e3]
      subst f4
      refine spec_bind (weigh_spec (aes := aes) (streams := streams.val) (a := a) W hi C.fit hL M Wd hM h0 hW h64 z1 v.slice
        ⟨t.seeds.held, t.seeds.primes, i1⟩ ⟨r2.held, r2.primes, r2.weights⟩ lt sets es i4 hc q2 q5 (q3 ▸ r5)) ?_
      rintro ⟨z2, w'⟩ ⟨p1, p2, p3, p4, p5⟩
      have en : min (8 * (g.val + 1)) (heldOf k G).length = min (i1.val + 8) (heldOf k G).length := by omega
      refine (spec_ok _).2 ⟨_, rfl, q1, ⟨p1.held, p1.primes, p1.weights⟩, p2, ?_, ?_⟩
      · rw [en]; dsimp only; rw [p3, p4]; exact q4
      · rw [en]; exact p5
    · rintro it it' ⟨f, v, z, rd⟩ e ⟨r1, r2, r3, r4, r5⟩
      rw [show min (8 * groups.val) (heldOf k G).length = (heldOf k G).length by omega] at r4 r5
      simp only [draw.numbers.Task.narrow_run_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, r1, r2, r3, r4, r5⟩
  refine spec_bind key ?_
  rintro ⟨f, v, r, rd⟩ ⟨k1, k2, k3, k4, k5⟩
  exact (spec_ok _).2 ⟨k1, ⟨k2.held, k2.primes, k2.weights⟩, rfl, k3, k4, k5⟩

/-- Parts that end with the region are not full before its end. -/
theorem next_zero {T : Type} [Inhabited T] {planes own len g l upto next} {parts : List (draw.Part T)}
    (h : Spread planes own len g l upto next parts) (hw : ∀ x ∈ l, x.2.1.val + x.2.2.val = len) (hu : upto < len) : next = 0 := by
  by_contra c
  have lt : 0 < parts.length := by have := h.next.1; omega
  have := (h.next.2 0 lt).1 (by omega)
  have e := hw (parts[0].wire, parts[0].at, parts[0].len)
    (by rw [← h.marks]; exact List.mem_map_of_mem (f := fun p : draw.Part T => (p.wire, p.at, p.len)) (List.getElem_mem lt))
  dsimp only at e
  omega

theorem put_spec (W : Words64) (hi : SeedEngine.Numbers inst) {streams} (C : Scene k streams G) (hL : L.Ok k G) (M Wd : Usize)
    (hM : M.val = degreeOf k.terms) (h0 : 0 < Wd.val) (hW : Wd.val ∣ room) (h64 : Wd.val ≤ 64)
    (hu : (∃ s, G.unit = .Number s) ∨ G.unit = .Up ∨ G.unit = .Small) (x : draw.numbers.Narrow (UScalar ty)) (w : draw.numbers.Wires)
    (a count : Usize) (ha : a.val < G.len.val) (hc : count.val ≤ room) (hr : room < 2 ^ 20) (h : Shape k G L.slots.length room x)
    (h1 : Seconds aes k streams G room count.val a.val (heldOf k G).length x.halves.val x.both.val)
    (h2 : Sums aes k streams G L Wd.val room count.val a.val (fun _ => (heldOf k G).length) x.sums.val)
    (h3 : Filling aes k streams G L ty.numBits a.val w) :
    draw.numbers.Narrow.put M Wd inst x w a count ⦃ r w' => Shape k G L.slots.length room r ∧
      Filling aes k streams G L ty.numBits (a.val + count.val) w' ⦄ := by
  have um := umax W
  obtain ⟨m2, m8, -⟩ := (degree_of C.fit.valid).1.bounds
  have mr : degreeOf k.terms * room ≤ 8 * room := Nat.mul_le_mul_right _ m8
  have rm : 1 * room ≤ degreeOf k.terms * room := Nat.mul_le_mul_right _ (by omega)
  have few := (held_le k G).trans (sets_most C.fit)
  have wide := h.wide
  have cap := C.len
  have down : G.unit ≠ .Down := by rcases hu with ⟨s, e⟩ | e | e <;> simp [e]
  have own : L.own = false := by
    by_contra c
    rcases hL.own (by simpa using c) with e | e <;> rcases hu with ⟨s, e'⟩ | e' | e' <;> simp [e] at e'
  unfold draw.numbers.Narrow.put
  have : M.val * x.room.val ≤ Usize.max := by rw [hM, wide]; omega
  step as ⟨len, hl⟩
  rw [hM, wide] at hl
  have key : draw.numbers.Narrow.put_loop M Wd inst ⟨0#usize, w.rings.len⟩ x.room x.sums x.run w.rings w.next a count len ⦃ run rings next =>
      run.val.length = degreeOf k.terms * room ∧ rings.val.length = L.slots.length ∧ next.val.length = L.slots.length + 1 ∧
      next.val[0]! = w.next.val[0]! ∧ ∀ s < L.slots.length, Spread (degreeOf k.terms) false G.len.val (RingSum ty.numBits (inFamily k G)
        (wordG k L.slots[s]!) fun i => pieceZ aes k.terms.long G (keyAt streams i)) (L.rings s) (a.val + count.val) (next.val[s + 1]!).val
        (rings.val[s]!).val ⦄ := by
    unfold draw.numbers.Narrow.put_loop
    refine index_loop _ (fun t (z : alloc.vec.Vec U64 × alloc.vec.Vec (alloc.vec.Vec (draw.Part U64)) × alloc.vec.Vec Usize) =>
      z.1.val.length = degreeOf k.terms * room ∧ z.2.1.val.length = L.slots.length ∧ z.2.2.val.length = L.slots.length + 1 ∧
      z.2.2.val[0]! = w.next.val[0]! ∧ ∀ s < L.slots.length, Spread (degreeOf k.terms) false G.len.val (RingSum ty.numBits (inFamily k G)
        (wordG k L.slots[s]!) fun i => pieceZ aes k.terms.long G (keyAt streams i)) (L.rings s) (if s < t then a.val + count.val else a.val)
        (z.2.2.val[s + 1]!).val (z.2.1.val[s]!).val) _ _ _ _ (by simp) ⟨h.run, h3.lengths.1, h3.lengths.2, rfl, by simpa using h3.rings⟩ ?_ ?_
    · rintro t it it' ⟨run, rings, next⟩ ht e ⟨r1, r2, r3, r4, r5⟩
      dsimp only at r1 r2 r3 r4 r5
      have ht : t.val < L.slots.length := by rw [← h3.lengths.1]; simpa using ht
      have ls := h.sums
      have big := x.sums.property
      have big' := next.property
      have pl := plane_le (n := degreeOf k.terms * room) ht
      simp only [draw.numbers.Narrow.put_loop.body, e, alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
      have : t.val * len.val ≤ Usize.max := by rw [hl]; omega
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      have : i2.val * len.val ≤ Usize.max := by rw [hl, e2, Nat.add_mul]; omega
      step as ⟨i3, e3⟩
      rw [hl] at e1
      rw [hl, e2, Nat.add_mul, Nat.one_mul] at e3
      step as ⟨y, y1, y2⟩
      have y2 : y.val.length = degreeOf k.terms * room := by have : y.val.length = _ := y2; omega
      step with gather_spec W hi M Wd run.slice y x.room count (by omega) h0 (wide ▸ hW) h64 (by omega) (by rw [hM, wide]; exact r1)
        (by rw [hM, wide, y2]) as ⟨z, z1, z2⟩
      have z1 : z.val.length = degreeOf k.terms * room := z1.trans r1
      step as ⟨ps, back, hps, hback⟩
      step as ⟨i4, e4⟩
      refine spec_bind (cell_spec next i4 (by omega)) fun nx hnx => ?_
      have sp := r5 t.val ht
      rw [if_neg (Nat.lt_irrefl _), ← e4, ← hnx, getElem!_pos rings.val _ (by omega), ← hps, ← hM] at sp
      refine spec_bind (spread_own W core.marker.CopyU64 ps.slice nx _ M x.room a count sp (by omega) (by omega)
        (by simp [z1, hM, wide]) (by simp only [deref_val, vec_mk_val, z1]; omega) (by omega) (by omega) fun c hc' o i hi' _ => ?_) ?_
      · have hc' : c < M.val := Nat.lt_of_le_of_ne hc' fun q => by simpa using o q
        have lt := blockAt_lt h0 hW (hM ▸ hc') (hi'.trans_le hc)
        have := h2 t.val ht c (hM ▸ hc') i hi'
        rw [deref_val, vec_mk_val, RingSum, z2 c hc' i hi', y1, hM, List.getElem!_slice _ _ _ _ (by omega), e1]
        refine ⟨this.trans ?_, fun _ => UScalar.hBounds _⟩
        simp only [pieceZ, if_neg down]
        rw [← sum_held]; rfl
      rintro ⟨nx', ps'⟩ sp'
      step as ⟨i6, e6⟩
      step as ⟨_, back1, _, hback1⟩
      refine ⟨_, rfl, z1, by simp [hback, r2], by simp [hback1, r3], ?_, fun s hs => ?_⟩ <;> dsimp only
      · rw [hback1, alloc.vec.Vec.set_val_eq, table_set _ _ _ _ (by omega), if_neg (by omega), r4]
      · rw [hback1, hback, alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, table_set _ _ _ _ (by omega), table_set _ _ _ _ (by omega)]
        by_cases q : s = t.val
        · subst q
          rw [if_pos (by omega), if_pos (by omega), if_pos rfl, ← hM]
          exact sp'
        · rw [if_neg (c := s + 1 = _) (by omega), if_neg q]
          convert r5 s hs using 1
          exact if_congr (by omega) rfl rfl
    · rintro it it' ⟨run, rings, next⟩ e ⟨r1, r2, r3, r4, r5⟩
      simp only [draw.numbers.Narrow.put_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, r1, r2, r3, r4, fun s hs => ?_⟩
      have := r5 s hs
      rwa [if_pos (by simpa [h3.lengths.1] using hs)] at this
  refine spec_bind key ?_
  rintro ⟨run, rings, next⟩ ⟨k1, k2, k3, k4, k5⟩
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  have k1' : run.slice.val.length = _ := k1
  refine spec_bind (join_up_spec x.halves.deref run.slice (room := if G.unit = .Up then room else 0)
    (by rw [deref_val, h.halves]; split <;> rfl) (by rw [k1']; split <;> omega)) fun s2 ⟨u1, u2⟩ => ?_
  have low : x.low.slice.val.length = _ := h.low
  refine spec_bind (join_small_spec x.both.deref s2 x.low.slice (count := count.val) (c := (heldOf k G).length)
    (T := fun i => ∑ g ∈ Finset.range (heldOf k G).length, weightP k (heldOf k G)[g]! * (pieceP aes k.terms.long G (keyOf k streams G g) (a.val + i) : ℕ))
    (T' := fun i => ∑ g ∈ Finset.range (heldOf k G).length,
      Draw.weightQ k 0 (heldOf k G)[g]! * (pieceP aes k.terms.long G (keyOf k streams G g) (a.val + i) : ℕ)) ?_ few
    (by rw [low, u1, k1']; split <;> omega)) ?_
  · rw [deref_val, low]
    split
    · exact h1.2 ‹_›
    · exact ⟨by rw [h.both, if_neg ‹_›], fun _ c => absurd c (by omega)⟩
  rintro ⟨s6, s7⟩ ⟨v1, v2, v3, v4⟩
  have v1 : s6.val.length = degreeOf k.terms * room := v1.trans (u1.trans k1')
  rw [low] at v2 v3 v4
  obtain ⟨nx, sq⟩ := h3.residues
  obtain rfl := next_zero sq hL.whole ha
  refine spec_bind (Pₘ := fun z : Usize × Slice (draw.Part U32) => Spread 1 false G.len.val (StringSum (inFamily k G) (Draw.weightQ k 0)
    (fun i => pieceP aes k.terms.long G (keyAt streams i)) 0) L.residues (a.val + count.val) z.1.val z.2.val) ?_ ?_
  · by_cases u : G.unit = .Small
    · rw [if_pos u] at v2 v4
      refine spread_own W core.marker.CopyU32 w.residues.slice 0#usize _ 1#usize x.room a count sq (by omega) (by omega)
        (by simp [v2, wide]) (by simp only [deref_val, vec_mk_val, v2]; omega) (by simp) (by omega) fun c hc' o i hi' _ => ?_
      obtain rfl : c = 0 := by have : c ≤ 1 := hc'; have : c ≠ 1 := fun q => by simpa using o q
                               omega
      have := (v4 i (by omega) hi').2
      simp only [deref_val, vec_mk_val, StringSum, if_true, Nat.zero_mul, Nat.zero_add]
      rwa [← sum_held]
    · rw [hL.small u] at sq ⊢
      exact spread_nil _ w.residues.slice 0#usize _ _ _ _ sq _
  rintro ⟨n1, res⟩ sq'
  refine spec_bind (cell_spec next 0#usize (by simp [k3])) fun nx hnx => ?_
  have sp := h3.primes
  rw [← k4, ← show nx = next.val[0]! from hnx] at sp
  refine spec_bind (Pₘ := fun z : Usize × Slice (draw.Part U64) => Spread 1 L.own G.len.val (PrimeSum (inFamily k G) (weightP k)
    fun i => pieceP aes k.terms.long G (keyAt streams i)) L.primes (a.val + count.val) z.1.val z.2.val) ?_ ?_
  · by_cases u : ∃ s, G.unit = .Number s
    · rw [hL.number u] at sp ⊢
      exact spread_nil _ w.primes.slice nx _ _ _ _ sp _
    refine spread_own W core.marker.CopyU64 w.primes.slice nx _ 1#usize x.room a count sp (by omega) (by omega)
      (by simp only [own, deref_val, vec_mk_val, v1, wide]; simpa using rm) (by simp only [deref_val, vec_mk_val, v1]; omega) (by simp) (by omega)
      fun c hc' o i hi' _ => ?_
    obtain rfl : c = 0 := by have : c ≤ 1 := hc'; have : c ≠ 1 := fun q => by simpa [own] using o q
                             omega
    simp only [deref_val, vec_mk_val, PrimeSum, if_true, Nat.zero_mul, Nat.zero_add]
    rw [← sum_held]
    rcases hu.resolve_left u with u | u
    · rw [v3 i (by rw [if_neg (by simp [u])]; omega)]
      have := isP_mod ((u2 i).trans (if_pos (by rw [if_pos u]; omega)))
      rw [if_pos u, deref_val, ((h1.1 u).2 i hi').2.2] at this
      exact this
    · exact (v4 i (by rw [if_pos u]; omega) hi').1
  rintro ⟨n2, ps⟩ sp'
  step as ⟨_, back, _, hback⟩
  refine ⟨{ h with low := v2, run := v1 }, ⟨k2, by simp [hback, k3]⟩, fun s hs => ?_, ?_, _, sq'⟩
  · rw [hback, alloc.vec.Vec.set_val_eq, table_set _ _ _ _ (by simp [k3]), if_neg (by simp)]
    exact k5 s hs
  · rw [hback, alloc.vec.Vec.set_val_eq, table_set _ _ _ _ (by simp [k3]), if_pos (by simp)]
    exact sp'

theorem narrow_spec (W : Words64) [X : Ext] {aes} (A : Aes X aes) {k : keys.Keys} {G : Region} {L : Layout} (streams : Slice (Array U8 64#usize)) (C : Scene k streams.val G)
    (hL : L.Ok k G) (M : Usize) (hM : M.val = degreeOf k.terms)
    {ty : UScalarTy} (inst : draw.kernels.Number (UScalar ty)) (hi : Numbers inst) (Wd : Usize) (hW : Wd.val ∣ 64) (_ : ty.numBits ≤ 32)
    (hu : (∃ s, G.unit = .Number s ∧ (s.val = 2 ∨ s.val = 4)) ∨ G.unit = .Up ∨ G.unit = .Small) (hs : 8 * unitSize G.unit ≤ ty.numBits)
    (t : draw.numbers.Task) (h1 : Tabled k G L t.seeds t.weights.val) (h2 : Filling aes k streams.val G L ty.numBits 0 t.wires)
    (reader : long.Reader) (hr : Reads reader k.terms.long) :
    draw.numbers.Task.narrow M Wd inst t k G streams reader ⦃ t' reader' => Reads reader' k.terms.long ∧
      ∃ upto, G.len.val ≤ upto ∧ Filling aes k streams.val G L ty.numBits upto t'.wires ⦄ := by
  have um := umax W
  have hu' : (∃ s, G.unit = .Number s) ∨ G.unit = .Up ∨ G.unit = .Small := hu.imp_left fun ⟨s, e, _⟩ => ⟨s, e⟩
  have size : unitSize G.unit = 2 ∨ unitSize G.unit = 4 := by rcases hu with ⟨s, e, h⟩ | e | e <;> simp [unitSize, *]
  have h0 : 0 < Wd.val := Nat.pos_of_dvd_of_pos hW (by norm_num)
  have h64 : Wd.val ≤ 64 := Nat.le_of_dvd (by norm_num) hW
  have b64 : draw.kernels.BLOCK.val = 64 := by unfold draw.kernels.BLOCK; rfl
  have m8 := (degree_of C.fit.valid).1.bounds.2.1
  have c1 := C.start
  have c2 := C.len
  unfold draw.numbers.Task.narrow
  step with bytes_one _ hu' as ⟨i, e0⟩
  have : i.val ≠ 0 := by omega
  step as ⟨each, he⟩
  have he : each.val = 16 / unitSize G.unit := by rw [he, e0]
  have he' : each.val = 8 ∨ each.val = 4 := by rcases size with e | e <;> simp [he, e]
  have : 0 < each.val := by omega
  step as ⟨blocks, hb⟩
  step with narrow_chunk_spec hr as ⟨chunk, k1, k2⟩
  step as ⟨i1, e1⟩
  have e1 : i1.val = min blocks.val chunk.val := by rw [e1]; simp
  have : each.val * i1.val ≤ 8 * 1088 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  rw [b64] at e3
  have : draw.kernels.BLOCK.val * i3.val ≤ Usize.max := by rw [b64]; omega
  step as ⟨room, e4⟩
  rw [b64] at e4
  have lw : t.weights.len.val = L.slots.length := by simpa using h1.weights.1
  step with new_spec (k := k) W hi hu' t.weights.len M room (lw ▸ hL.few) hM (by omega) (by omega) as ⟨x, hx⟩
  rw [lw] at hx
  have key : draw.numbers.Task.narrow_loop M Wd inst t.seeds t.weights t.wires k G.stream G.family G.unit G.slot G.also G.name G.copy G.apart
      G.len G.start streams reader each blocks chunk x 0#usize ⦃ _ _ w reader' => Reads reader' k.terms.long ∧
        ∃ upto, G.len.val ≤ upto ∧ Filling aes k streams.val G L ty.numBits upto w ⦄ := by
    unfold draw.numbers.Task.narrow_loop
    refine loop.spec_decr_nat (fun z => blocks.val - z.2.2.2.2.2.val) (fun z => Tabled k G L z.1 z.2.1.val ∧
      Filling aes k streams.val G L ty.numBits (each.val * z.2.2.2.2.2.val) z.2.2.1 ∧ Reads z.2.2.2.1 k.terms.long ∧
      Shape k G L.slots.length room.val z.2.2.2.2.1 ∧ z.2.2.2.2.2.val ≤ blocks.val) _ _ _ ?_ ⟨h1, by simpa using h2, hr, hx, by simp⟩
    rintro ⟨s, v, w, rd, y, b⟩ ⟨r1, r2, r3, r4, r5⟩
    dsimp only at r1 r2 r3 r4 r5
    simp only [draw.numbers.Task.narrow_loop.body]
    split
    · rename_i lt
      have lt : b.val < blocks.val := lt
      have few : blocks.val ≤ G.len.val ∧ each.val * b.val < G.len.val := by rcases he' with e | e <;> rw [e] at hb ⊢ <;> omega
      step with run_end_spec W chunk G b blocks k1 (by omega) (by omega) lt as ⟨c, b1, b2, b3⟩
      step as ⟨i4, f4⟩
      step as ⟨i5, f5⟩
      have fit : each.val * i5.val ≤ room.val := (Nat.mul_le_mul_left each.val (show i5.val ≤ i1.val by omega)).trans (by omega)
      refine spec_bind (run_spec (a := each.val * b.val) (cnt := each.val * i5.val) W A hi streams C hL M Wd hM h0
        (e4 ▸ Dvd.dvd.mul_right hW _) h64 size hs ⟨s, v, w⟩ r1 y k.sets.deref (deref_val _) rd r3 i4 i5 f4 (by rw [he]) (by rw [he])
        (by omega) fit r4) ?_
      rintro ⟨t', y1, rd1⟩ ⟨q1, q2, q3, q4, q5, q6⟩
      step as ⟨i6, f6⟩
      step as ⟨i7, f7⟩
      have f7 : i7.val = i5.val := by omega
      have : each.val * i7.val ≤ Usize.max := by rw [f7]; omega
      step as ⟨i8, f8⟩
      rw [f7] at f8
      rw [← f6, ← f8] at q5 q6
      refine spec_bind (put_spec W hi C hL M Wd hM h0 (e4 ▸ Dvd.dvd.mul_right hW _) h64 hu' y1 t'.wires i6 i8 (by omega) (by omega) (by omega)
        q4 q5 q6 (by rw [q3, f6]; exact r2)) ?_
      rintro ⟨y2, w'⟩ ⟨p1, p2⟩
      refine (spec_ok _).2 ⟨q2, ?_, q1, p1, b2, by dsimp only; omega⟩
      rwa [f6, f8, ← Nat.mul_add, show b.val + i5.val = c.val by omega] at p2
    · rename_i lt
      have lt : ¬ b.val < blocks.val := lt
      exact (spec_ok _).2 ⟨r3, _, by rcases he' with e | e <;> rw [e] at hb ⊢ <;> omega, r2⟩
  refine spec_bind key ?_
  rintro ⟨s, v, w, rd⟩ h
  exact (spec_ok _).2 h

end Refine.SeedEngine.Batch.Proof.Num
