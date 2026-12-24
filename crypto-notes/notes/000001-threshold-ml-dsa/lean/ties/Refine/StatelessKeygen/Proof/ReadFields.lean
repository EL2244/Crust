import Rust.NunatakStatelessKeygen.Funs.Engine
import Refine.StatelessKeygen.Proof.Read
import Rust.Std.SpecBits
/-! # Elements, windows and proofs, read from bytes -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result ControlFlow Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 Gives branch_ok branch_err try_err)
open Rust.Scalar
open Refine.Nunatak (slice_read)

theorem ring_Q : mldsa.ring.Q.val = q := by unfold mldsa.ring.Q; rfl

/-- The number in three bytes at place a. -/
theorem three_at (b : List U8) (a : ℕ) (h : a + 3 ≤ b.length) :
    number (((bytes b).drop a).take 3) = (b[a]!).val + 256 * (b[a + 1]!).val + 65536 * (b[a + 2]!).val := by
  rw [← bytes_drop, List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega), getElem!_pos b a (by omega), getElem!_pos b (a + 1) (by omega),
    getElem!_pos b (a + 2) (by omega)]
  simp only [bytes_cons, List.take_succ_cons, List.take_zero, number_cons, byte_val]
  simp [number]; ring
theorem or_three {x y z : U8} {s w : U32} (es : s.val = ((UScalar.cast .U32 y).val <<< 8) % U32.size)
    (ew : w.val = ((UScalar.cast .U32 z).val <<< 16) % U32.size) :
    ((UScalar.cast .U32 x ||| s) ||| w).val = x.val + 256 * y.val + 65536 * z.val := by
  have hx := x.hBounds; have hy := y.hBounds; have hz := z.hBounds
  simp only [UScalarTy.numBits] at hx hy hz
  have e1 : s.val = y.val * 2 ^ 8 := by
    rw [es, wide8, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)
  have e2 : w.val = z.val * 2 ^ 16 := by
    rw [ew, wide8, Nat.shiftLeft_eq]; exact Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)
  have e3 : (UScalar.cast .U32 x ||| s).val = x.val + y.val * 2 ^ 8 := by
    rw [or_high (k := 8) (by rw [wide8]; omega) e1, wide8]
  rw [or_high (k := 16) (by omega) e2, e3]; omega
/-- The numbers of three bytes each in x. -/
def triples (x : Bytes) (n : ℕ) : List ℕ := (List.range n).map fun i => number ((x.drop (3 * i)).take 3)
theorem triples_succ (x : Bytes) (n : ℕ) : triples x (n + 1) = triples x n ++ [number ((x.drop (3 * n)).take 3)] := by
  simp [triples, List.range_succ]
theorem residues_eq (n : ℕ) : residues n = take (3 * n) >>= fun x =>
    must (∀ a ∈ triples x n, a < q) >>= fun _ => pure ((triples x n).map (↑)) := rfl
theorem low_iff {l : List U32} {t : List ℕ} (e : nats l = t) : Low l ↔ ∀ a ∈ t, a < q := by
  subst e; simp [Low, nats]
theorem vals_eq {l : List U32} {t : List ℕ} (e : nats l = t) : vals l = t.map (↑) := by
  subst e; simp [vals, nats]

theorem fq16_read_took (r : bytes.Reader) (i : Inside r) :
    extension.Fq16.read r ⦃ y r' => Took r K.read (fun a b => elem a = b ∧ Low a.val) y r' ⦄ := by
  have d : extension.DEGREE = 16#usize := by unfold extension.DEGREE; rfl
  have e : extension.Fq16.BYTES = ok 48#usize := ok_of _ (by unfold extension.Fq16.BYTES; rw [d]; step; simp_all)
  unfold extension.Fq16.read K.read
  rw [e, residues_eq, reads_assoc, bind_tc_ok, d]
  refine took_try (take_took r 48#usize i) fun s x r₁ ⟨hx, hl⟩ i₁ => ?_
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  have hl : s.val.length = 48 := hl
  have key : extension.Fq16.read_loop ⟨0#usize, 16#usize⟩ r₁ s (.repeat 16#usize 0#u32) true ⦃ b a c f =>
      b = r₁.bytes ∧ a = r₁.at ∧ nats c.val = triples x 16 ∧ (f = true ↔ ∀ a ∈ triples x 16, a < q) ⦄ := by
    unfold extension.Fq16.read_loop
    refine index_loop _ (fun k z => nats (z.1.val.take k) = triples x k ∧ (z.2 = true ↔ ∀ a ∈ triples x k, a < q)) _ _ _ _
      (by simp) (by simp [triples, nats]) ?_ ?_
    · rintro j it it' ⟨c, f⟩ hj en ⟨h1, h2⟩
      have hj : j.val < 16 := hj
      simp only [extension.Fq16.read_loop.body, en, bind_tc_ok, uncurry_apply_pair, lift]
      step as ⟨i1, e1⟩
      step with slice_read as ⟨x0, ex0⟩
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      step with slice_read as ⟨x1, ex1⟩
      step as ⟨i8, e8⟩
      step as ⟨i10, e10⟩
      step as ⟨i11, e11⟩
      step with slice_read as ⟨x2, ex2⟩
      step as ⟨i14, e14⟩
      step as ⟨old, back, _, eb⟩
      have v : ((UScalar.cast .U32 x0 ||| i8) ||| i14).val = number ((x.drop (3 * j.val)).take 3) := by
        rw [or_three e8 e14, ← hx, three_at s.val _ (by omega), ex0, ex1, ex2, e1, e5, e4, e11, e10]
      generalize (UScalar.cast .U32 x0 ||| i8) ||| i14 = w at v
      have cl : c.val.length = 16 := c.property
      have t : nats ((c.set j w).val.take (j.val + 1)) = triples x (j.val + 1) := by
        rw [triples_succ, ← h1, ← v, Array.set_val_eq, List.take_add_one, List.take_set_of_le le_rfl]
        simp [nats, cl, hj]
      have Q := ring_Q
      subst eb
      dsimp only at h2
      cases f
      · refine (spec_ok _).2 ⟨_, rfl, t, ?_⟩
        simp only [triples_succ, List.forall_mem_append, ← h2]; simp
      · simp only [if_true]
        step as ⟨i16, e16⟩
        refine ⟨_, rfl, t, ?_⟩
        have : i16 = w := by rw [e16]; simp
        simp only [triples_succ, List.forall_mem_append, ← h2, List.forall_mem_singleton, ← v, this, decide_eq_true_eq,
          true_and, UScalar.lt_equiv, Q]
    · rintro it it' ⟨c, f⟩ en ⟨h1, h2⟩
      simp only [extension.Fq16.read_loop.body, en, bind_tc_ok, uncurry_apply_pair]
      refine (spec_ok _).2 ⟨_, rfl, rfl, rfl, ?_, h2⟩
      rwa [List.take_of_length_le (by simp)] at h1
  refine spec_bind key ?_
  rintro ⟨b, a, c, f⟩ ⟨rfl, rfl, h1, h2⟩
  simp only [uncurry_apply_pair, reads_assoc]
  cases f
  · rw [must_no (by simpa using h2)]; exact took_err i₁
  · rw [must_yes (h2.1 rfl), reads_pure]
    refine took_ok ⟨?_, (low_iff h1).2 (h2.1 rfl)⟩ i₁
    rw [← vals_eq h1, elem]
    unfold K.mk
    refine Finset.sum_congr rfl fun k _ => ?_
    have cl : c.val.length = 16 := c.property
    simp [vals, cl]

/-- The window in the first twelve bytes. -/
def windowAt (x : Bytes) : Window :=
  ⟨number (x.take 1), number ((x.drop 1).take 4), number ((x.drop 5).take 4),
    [number ((x.drop 9).take 1), number ((x.drop 10).take 1), number ((x.drop 11).take 1)]⟩
theorem take_some {n : ℕ} {x : Bytes} (h : n ≤ x.length) : take n x = some (x.take n, x.drop n) := if_pos h
theorem take_none {n : ℕ} {x : Bytes} (h : x.length < n) : take n x = none := if_neg (by omega)
theorem byte_some {x : Bytes} (h : 1 ≤ x.length) : byte x = some (number (x.take 1), x.drop 1) := by
  rw [byte, reads_map, bind_some (take_some h)]; rfl
theorem byte_none {x : Bytes} (h : x.length < 1) : byte x = none := by rw [byte, reads_map, bind_none (take_none h)]
theorem num_some {x : Bytes} (h : 4 ≤ x.length) : num x = some (number (x.take 4), x.drop 4) := by
  rw [num, reads_map, bind_some (take_some h)]; rfl
theorem num_none {x : Bytes} (h : x.length < 4) : num x = none := by rw [num, reads_map, bind_none (take_none h)]
theorem party_eq (x : Bytes) : party x = if 1 ≤ x.length ∧ number (x.take 1) < 4 then some (number (x.take 1), x.drop 1) else none := by
  unfold party
  by_cases h : 1 ≤ x.length
  · rw [bind_some (byte_some h)]
    by_cases c : number (x.take 1) < 4
    · rw [must_yes c, if_pos ⟨h, c⟩]; rfl
    · rw [must_no c, if_neg fun g => c g.2]; rfl
  · rw [bind_none (byte_none (by omega)), if_neg fun g => h g.1]
theorem parties_eq' (x : Bytes) : times party 3 x =
    if 3 ≤ x.length ∧ number (x.take 1) < 4 ∧ number ((x.drop 1).take 1) < 4 ∧ number ((x.drop 2).take 1) < 4 then
      some ([number (x.take 1), number ((x.drop 1).take 1), number ((x.drop 2).take 1)], x.drop 3) else none := by
  simp only [times]
  by_cases a : 1 ≤ x.length ∧ number (x.take 1) < 4
  swap; · rw [bind_none (by rw [party_eq, if_neg a]), if_neg fun g => a ⟨by omega, g.2.1⟩]
  rw [bind_some (by rw [party_eq, if_pos a]), reads_assoc]
  by_cases b : 1 ≤ (x.drop 1).length ∧ number ((x.drop 1).take 1) < 4
  swap; · rw [bind_none (by rw [party_eq, if_neg b]), if_neg fun g => b ⟨by simp; omega, g.2.2.1⟩]
  rw [bind_some (by rw [party_eq, if_pos b]), reads_assoc, reads_assoc, List.drop_drop]
  by_cases c : 1 ≤ (x.drop 2).length ∧ number ((x.drop 2).take 1) < 4
  swap; · rw [bind_none (by rw [party_eq, if_neg c]), if_neg fun g => c ⟨by simp; omega, g.2.2.2⟩]
  rw [bind_some (by rw [party_eq, if_pos c]), List.drop_drop, if_pos ⟨by have := c.1; simp at this; omega, a.2, b.2, c.2⟩]
  rfl
theorem window_read_eq (x : Bytes) :
    Window.read x = if 12 ≤ x.length ∧ (windowAt x).Sound then some (windowAt x, x.drop 12) else none := by
  unfold Window.read
  by_cases h1 : 1 ≤ x.length
  swap; · rw [bind_none (byte_none (by omega)), if_neg (by omega)]
  rw [bind_some (byte_some h1)]
  by_cases h2 : 5 ≤ x.length
  swap; · rw [bind_none (num_none (by simp; omega)), if_neg (by omega)]
  rw [bind_some (num_some (by simp; omega)), List.drop_drop]
  by_cases h3 : 9 ≤ x.length
  swap; · rw [bind_none (num_none (by simp; omega)), if_neg (by omega)]
  rw [bind_some (num_some (by simp; omega)), List.drop_drop]
  have e := parties_eq' (x.drop 9)
  simp only [List.drop_drop, List.length_drop, Nat.reduceAdd] at e
  split_ifs at e with c
  · rw [bind_some e]
    by_cases s : (windowAt x).Sound
    · rw [must_yes ⟨s.1, s.2.1⟩, if_pos ⟨by omega, s⟩]; rfl
    · rw [must_no fun g => s ⟨g.1, g.2, by simpa [windowAt] using c.2⟩, if_neg fun g => s g.2]; rfl
  · rw [bind_none e, if_neg fun g => c ⟨by omega, by simpa [windowAt] using g.2.2.2⟩]
theorem windows_short (n : ℕ) (x : Bytes) (h : x.length < 12 * n) : times Window.read n x = none := by
  induction n generalizing x with
  | zero => omega
  | succ n ih =>
    rw [times]
    have e := window_read_eq x
    split_ifs at e with c
    · rw [bind_some e, bind_none (ih _ (by simp; omega))]
    · rw [bind_none e]
theorem one_at (b : List U8) (a : ℕ) (h : a < b.length) : number (((bytes b).drop a).take 1) = (b[a]!).val := by
  rw [← bytes_drop, List.drop_eq_getElem_cons h, getElem!_pos b a h]
  simp only [bytes_cons, List.take_succ_cons, List.take_zero, number_cons, byte_val]
  simp [number]
theorem number_at_spec (b : Slice U8) (a : Usize) (h : a.val + 4 ≤ b.val.length) :
    engine.number_at b a ⦃ r => r.val = number (((bytes b.val).drop a.val).take 4) ⦄ := by
  have := b.property
  unfold engine.number_at
  step as ⟨x0, e0⟩
  step as ⟨i1, e1⟩
  step as ⟨x1, f1⟩
  step as ⟨i2, e2⟩
  step as ⟨x2, f2⟩
  step as ⟨i3, e3⟩
  step as ⟨x3, f3⟩
  simp only [lift, bind_tc_ok, spec_ok, size32, u32_from_le]
  rw [← bytes_drop, ← bytes_take, List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]
  simp only [e0, f1, f2, f3, e1, e2, e3]; rfl
theorem make_val {α : Type} (n : Usize) (l : List α) (h) : (Array.make n l h).val = l := by simp [Array.make]
theorem distinct_three (s lo hi a b c : Usize) : engine.Window.distinct ⟨s, lo, hi, .make 3#usize [a, b, c]⟩ =
    ok (decide ([a.val, b.val, c.val].Nodup ∧ ∀ i ∈ [a.val, b.val, c.val], i < 4)) := by
  unfold engine.Window.distinct
  rw [parties_eq]
  simp only [Array.index_usize, Array.make, Array.getElem?_Usize_eq]
  by_cases ha : a.val < 4 <;> by_cases hb : b.val < 4 <;> by_cases hc : c.val < 4 <;> by_cases h1 : a.val = b.val <;>
    by_cases h2 : a.val = c.val <;> by_cases h3 : b.val = c.val <;> simp [UScalar.eq_equiv, ha, hb, hc, h1, h2, h3]

theorem read_windows_took (r : bytes.Reader) (cap : Usize) (hc : cap.val = 64) (i : Inside r) :
    engine.read_windows r cap ⦃ y r' => Took r windows (fun a b => a.val.map toWindow = b ∧ GoodWindows a.val) y r' ⦄ := by
  have d : engine.WINDOW_BYTES = 12#usize := by unfold engine.WINDOW_BYTES; rfl
  have big := usize_big
  unfold engine.read_windows windows
  refine took_try (number_took r i) fun v n r₁ h i₁ => ?_
  subst h
  have hv := size32 v
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift, d]
  generalize UScalar.cast .Usize v = n at hv ⊢
  rw [← hv]
  split
  · rw [must_no (by scalar_tac)]; exact took_err i₁
  rw [must_yes (by scalar_tac)]
  have hn : n.val ≤ 64 := by scalar_tac
  step as ⟨m, em⟩
  rw [if_neg (by scalar_tac)]
  step as ⟨k, ek⟩
  refine spec_bind (take_took r₁ k i₁) ?_
  rintro ⟨y, r₂⟩ ⟨g1, g2, ⟨s, x, rfl, e, hx, hl⟩ | ⟨rfl, e⟩⟩
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, try_err]
    refine (spec_ok _).2 ⟨g1, g2, .inr ⟨rfl, windows_short _ _ ?_⟩⟩
    by_contra c
    rw [take_some (by omega)] at e; cases e
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  have len : 12 * n.val ≤ (rest r₁).length := by
    by_contra c
    rw [take_none (by omega)] at e; cases e
  rw [take_some (by omega), ek] at e
  simp only [Option.some.injEq, Prod.mk.injEq] at e
  obtain ⟨e1, e2⟩ := e
  have key : engine.read_windows_loop ⟨0#usize, n⟩ r₂ s (.with_capacity _ n) true ⦃ b a o f =>
      b = r₂.bytes ∧ a = r₂.at ∧ o.val.length = n.val ∧ (f = true → ∀ w ∈ o.val, (toWindow w).Fits) ∧
      (List.range n.val).mapM (fun _ => Window.read) (rest r₁) =
        if f then some (o.val.map toWindow, (rest r₁).drop (12 * n.val)) else none ⦄ := by
    unfold engine.read_windows_loop
    refine index_loop _ (fun j z => z.1.val.length = j ∧ (z.2 = true → ∀ w ∈ z.1.val, (toWindow w).Fits) ∧
      (List.range j).mapM (fun _ => Window.read) (rest r₁) =
        if z.2 then some (z.1.val.map toWindow, (rest r₁).drop (12 * j)) else none) _ _ _ _
      (by simp) (by simp [alloc.vec.Vec.with_capacity]; rfl) ?_ ?_
    · rintro j it it' ⟨o, f⟩ hj en ⟨h1, h2, h3⟩
      dsimp only at h1 h2 h3
      simp only [engine.read_windows_loop.body, en, bind_tc_ok, uncurry_apply_pair, lift, d]
      step as ⟨a, ea⟩
      step as ⟨a9, e9⟩
      step with slice_read as ⟨p0, ep0⟩
      step as ⟨a10, e10⟩
      step with slice_read as ⟨p1, ep1⟩
      step as ⟨a11, e11⟩
      step with slice_read as ⟨p2, ep2⟩
      step with slice_read as ⟨sg, esg⟩
      step as ⟨a1, ea1⟩
      step with number_at_spec as ⟨lo, elo⟩
      step as ⟨a5, ea5⟩
      step with number_at_spec as ⟨hi, ehi⟩
      have sub (u m : ℕ) (h : u + m ≤ 12) : (((rest r₁).drop (12 * j.val)).drop u).take m =
          ((bytes s.val).drop (12 * j.val + u)).take m := by
        rw [hx, ← e1, List.drop_drop, List.drop_take, List.take_take, min_eq_left (by omega)]
      have ew : toWindow ⟨UScalar.cast .Usize sg, lo, hi,
          .make 3#usize [UScalar.cast .Usize p0, UScalar.cast .Usize p1, UScalar.cast .Usize p2]⟩ =
          windowAt ((rest r₁).drop (12 * j.val)) := by
        have s0 := sub 0 1 (by omega)
        rw [List.drop_zero, Nat.add_zero] at s0
        rw [windowAt, s0, sub 1 4 (by omega), sub 5 4 (by omega), sub 9 1 (by omega), sub 10 1 (by omega),
          sub 11 1 (by omega), one_at _ _ (by omega), one_at _ _ (by omega), one_at _ _ (by omega), one_at _ _ (by omega)]
        simp only [toWindow, size8, nats, make_val, List.map_cons, List.map_nil, elo, ehi, esg, ep0, ep1, ep2, ea1, ea5, e9,
          e10, e11, ea]
      have hs : sg.val < 256 := by scalar_tac
      have hh : hi.val < 2 ^ 32 := by
        rw [ehi]; refine (number_lt _).trans_le ?_
        calc 256 ^ _ ≤ 256 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by simp)
          _ = _ := by norm_num
      have lj : 12 ≤ ((rest r₁).drop (12 * j.val)).length := by simp; omega
      have sound : (windowAt ((rest r₁).drop (12 * j.val))).Sound ↔ lo.val < hi.val ∧
          [p0.val, p1.val, p2.val].Nodup ∧ ∀ i ∈ [p0.val, p1.val, p2.val], i < 4 := by
        rw [← ew]; simp only [Window.Sound, toWindow, nats, make_val, List.map_cons, List.map_nil, size8]
      rw [distinct_three]
      simp only [size8]
      have fin (b : Bool) (hb : b = true ↔ f = true ∧ (windowAt ((rest r₁).drop (12 * j.val))).Sound) :
          (do let o' ← alloc.vec.Vec.push o (⟨UScalar.cast .Usize sg, lo, hi,
                .make 3#usize [UScalar.cast .Usize p0, UScalar.cast .Usize p1, UScalar.cast .Usize p2]⟩ : engine.Window)
              ok (cont (it', o', b)) : Result (ControlFlow _ (Slice U8 × Usize × alloc.vec.Vec engine.Window × Bool))) ⦃ c =>
            ∃ s', c = cont (it', s') ∧ s'.1.val.length = j.val + 1 ∧ (s'.2 = true → ∀ w ∈ s'.1.val, (toWindow w).Fits) ∧
              (List.range (j.val + 1)).mapM (fun _ => Window.read) (rest r₁) =
                if s'.2 then some (s'.1.val.map toWindow, (rest r₁).drop (12 * (j.val + 1))) else none ⦄ := by
        step as ⟨o', eo⟩
        refine ⟨_, rfl, by simp [eo, h1], fun c => ?_, ?_⟩
        · rw [eo, List.forall_mem_append, List.forall_mem_singleton]
          refine ⟨h2 (hb.1 c).1, ew ▸ (hb.1 c).2, ?_, hh⟩
          simpa [toWindow] using hs
        · rw [range_succ_mapM]
          cases f
          · rw [bind_none h3, if_neg (by simpa using hb)]
          · rw [bind_some h3]
            have e := window_read_eq ((rest r₁).drop (12 * j.val))
            split_ifs at e with c
            · rw [bind_some e, if_pos (hb.2 ⟨rfl, c.2⟩), eo, List.map_append, List.map_singleton, ew, List.drop_drop]; rfl
            · rw [bind_none e, if_neg fun g => c ⟨lj, (hb.1 g).2⟩]
      cases f
      · simp only [Bool.false_eq_true, if_false, bind_tc_ok, uncurry_apply_pair]
        exact fin false (by simp)
      · simp only [if_true, bind_tc_ok]
        split <;> rename_i c <;> simp only [bind_tc_ok, uncurry_apply_pair] <;> rw [decide_eq_true_eq] at c
        · exact fin _ (by rw [sound, decide_eq_true_eq]; exact ⟨fun g => ⟨rfl, g, c⟩, fun g => g.2.1⟩)
        · exact fin _ (by rw [sound]; exact ⟨nofun, fun g => absurd g.2.2 c⟩)
    · rintro it it' ⟨o, f⟩ en ⟨h1, h2, h3⟩
      simp only [engine.read_windows_loop.body, en, bind_tc_ok, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, rfl, rfl, h1, h2, h3⟩
  refine spec_bind key ?_
  rintro ⟨b, a, o, f⟩ ⟨rfl, rfl, h1, h2, h3⟩
  simp only [uncurry_apply_pair, times_eq]
  cases f
  · exact (spec_ok _).2 ⟨g1, g2, .inr ⟨rfl, h3⟩⟩
  · exact (spec_ok _).2 ⟨g1, g2, .inl ⟨o, _, rfl, e2 ▸ h3, rfl, by omega, h2 rfl⟩⟩

theorem proof_read_took (r : bytes.Reader) (cap : Usize) (hc : cap.val = 24) (i : Inside r) :
    engine.Proof.read r cap ⦃ y r' => Took r Proof.read (fun a b => toProof a = b ∧ GoodProof a) y r' ⦄ := by
  unfold engine.Proof.read Proof.read upTo
  refine took_try (fq16_read_took r i) fun nu _ r₁ ⟨h, lo⟩ i₁ => ?_
  subst h
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, reads_assoc]
  refine took_try (byte_took r₁ i₁) fun v n r₂ h i₂ => ?_
  subst h
  have hv := size8 v
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift]
  generalize UScalar.cast .Usize v = n at hv ⊢
  rw [← hv]
  have fin (h : n.val ≤ 50) {m : Result (Res engine.Proof × bytes.Reader)} (hm : m ⦃ y r' =>
      Took r₂ ((List.range n.val).mapM fun _ => K.read) (fun g l => ∃ v, g = (⟨nu, v⟩ : engine.Proof) ∧
        v.val.length = n.val ∧ List.Forall₂ (fun a b => elem a = b ∧ Low a.val) v.val l) y r' ⦄) :
      m ⦃ y r' => Took r₂ (must (n.val ≤ 50) >>= fun _ => times K.read n.val >>= fun l => pure (Proof.mk (elem nu) l))
        (fun a b => toProof a = b ∧ GoodProof a) y r' ⦄ := by
    rw [must_yes h, times_eq]
    refine spec_mono hm fun ⟨_, _⟩ g => g.map ?_
    rintro _ l ⟨v, rfl, h1, h2⟩
    obtain ⟨rfl, h3⟩ := forall₂_abs h2
    exact ⟨rfl, lo, h1.trans_le h, h3⟩
  split
  · step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    split
    · rw [must_no (by scalar_tac)]; exact took_err i₂
    · refine fin (by scalar_tac) (push_loop _ (fun _ => extension.Fq16.read) _ _ _ _ i₂ rfl
        (fun _ r _ => fq16_read_took r) ?_ ?_) <;> intros <;> (simp only [engine.Proof.read_loop0.body, pushing, *, bind_tc_ok, uncurry_apply_pair]; try (congr 1; funext ⟨y, _⟩; cases y <;> simp only [uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok]))
  · refine fin (by scalar_tac) (push_loop _ (fun _ => extension.Fq16.read) _ _ _ _ i₂ rfl
      (fun _ r _ => fq16_read_took r) ?_ ?_) <;> intros <;> (simp only [engine.Proof.read_loop1.body, pushing, *, bind_tc_ok, uncurry_apply_pair]; try (congr 1; funext ⟨y, _⟩; cases y <;> simp only [uncurry_apply_pair, branch_ok, branch_err, try_err, bind_tc_ok]))

end Refine.StatelessKeygen
