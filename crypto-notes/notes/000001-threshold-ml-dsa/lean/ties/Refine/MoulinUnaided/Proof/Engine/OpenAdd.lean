import Refine.MoulinUnaided.Proof.Engine.OpenTotals
/-! # src/engine/openings.rs: lanes, a pair's step and the empty sums -/
noncomputable section
namespace Refine.MoulinUnaided.Engine.Op
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset Common
open _root_.Moulin.Engine Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
open engine.openings
variable {G : Setup} {D : Scene G} {ph : Fin 176 → O}

theorem PairPart.skip {T S} (h : PairPart D ph T S) {p} (new : p ∉ S) (z : ∀ l < 3, weight D l p = 0) : PairPart D ph T (insert p S) := by
  obtain ⟨⟨w, d, m, acc, h1, h2, h3, h4, h5⟩, h6, h7⟩ := h
  have dz (l k : ℕ) (hl : l < 3 ∨ True) (hk : k < 8) : digit D l k p = 0 := digit_zero (by
    by_cases c : l < 3
    · exact z l c
    · rw [weight, nth, dif_neg c]; exact ext_co fun i hi => by
        rw [co_uncell _ hi, co_zero, sum_eq_zero fun x _ => mul_eq_zero_of_left rfl _]; rfl) hk
  refine ⟨⟨w, d, m, acc, h1, h2, h3, h4, fun n => ?_⟩, ⟨h6.1, fun j hj => ?_⟩, h7.1, fun j hj => ?_⟩ <;> (try dsimp only) <;> rw [sum_insert new]
  · rw [prods, nega_zero_left _ fun i _ => by rw [digs, dz _ _ (.inr trivial) (Nat.mod_lt _ (by decide)), co_zero], zero_add, h5]
  · rw [hid, dz _ _ (.inr trivial) (Nat.mod_lt _ (by decide)), nega_zero_left _ fun i _ => co_zero i, zero_add]; exact h6.2 j hj
  · rw [own, dz _ _ (.inr trivial) (Nat.mod_lt _ (by decide)), zero_mul, co_zero, zero_add]; exact h7.2 j hj
theorem if_step (a l : ℕ) (x : ℤ) : ((if a < l then x else 0) + if a = l then x else 0) = if a < l + 1 then x else 0 := by
  split_ifs <;> first | omega | simp
theorem if_skip {a l : ℕ} {x : ℤ} (h : a = l → x = 0) : (if a < l then x else 0) = if a < l + 1 then x else 0 := by
  split_ifs <;> first | rfl | omega | exact (h (by omega)).symm
theorem digs_le (p : Fin 192) (n : ℕ) : |digs D p n| ≤ 22 := by rw [digs, co_digit _ _ _ (Nat.mod_lt _ (by decide))]; exact dg_le _ _
theorem limb_bits : LIMB_SUM_BITS.val = 59 := by unfold LIMB_SUM_BITS; rfl

theorem ne_spec (a b : U64) : core.cmp.PartialEq.ne.trait_default moulin_core.field.Fp.Insts.CoreCmpPartialEqFp a b ⦃ z => z = true ↔ a ≠ b ⦄ :=
  spec_bind (of_eq (a := decide (a = b)) rfl) fun y hy => (spec_ok _).2 (by simp [hy])
theorem below_of {n : ℕ} {l : List U64} {v : Fin n → Fp} (hl : l.length = n) (h : ∀ i : Fin n, Word l[i.val]! (v i)) : Below Moulin.P l v :=
  List.ext_getElem (by simp [nats, hl]) fun i h1 h2 => by
    have hi : i < n := by simpa using h2
    have := h ⟨i, hi⟩
    rw [getElem!_pos l i (hl ▸ hi)] at this
    simpa [nats, Word] using this
variable [X : Ext]
theorem put_digits {v : alloc.vec.Vec I64} {l : Usize} (hl : l.val < 3) {p : Fin 192} {d : alloc.vec.Vec (Array I8 8#usize)}
    (hd : Digits d.val (co (weight D l p))) (h : Ints v.val (16384 * 24) fun n => if n / 16384 / 8 < l then digs D p n else 0) :
    Totals.add_pair_loop0_loop0 ⟨0#usize, ring.N⟩ v l d ⦃ r => Ints r.val (16384 * 24) fun n => if n / 16384 / 8 < l + 1 then digs D p n else 0 ⦄ := by
  unfold Totals.add_pair_loop0_loop0
  refine index_loop _ (fun i (r : alloc.vec.Vec I64) => Ints r.val (16384 * 24) fun n =>
    if n / 16384 / 8 < l ∨ n / 16384 / 8 = l ∧ n % 16384 < i then digs D p n else 0) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
  · intro i it it' r hi e h
    rw [n_val] at hi
    simp only [Totals.add_pair_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (Pₘ := fun r => Ints r.val (16384 * 24) fun n =>
      if n / 16384 / 8 < l ∨ n / 16384 / 8 = l ∧ n % 16384 < i + 1 then digs D p n else 0) ?_ fun r' h' => (spec_ok _).2 ⟨_, rfl, h'⟩
    unfold Totals.add_pair_loop0_loop0_loop0
    refine index_loop _ (fun k (r : alloc.vec.Vec I64) => Ints r.val (16384 * 24) fun n => if n / 16384 / 8 < l ∨ n / 16384 / 8 = l ∧
      (n % 16384 < i ∨ n % 16384 = i ∧ n / 16384 % 8 < k) then digs D p n else 0) _ _ _ _ (by simp) (by simpa using h) ?_ ?_
    · intro k it it' r hk e h
      rw [digits_val] at hk
      simp only [Totals.add_pair_loop0_loop0_loop0.body, e, bind_tc_ok, Std.lift]
      refine spec_bind (At.vec d (hd.1 ▸ hi)) fun a ha => spec_bind (At.arr a hk) fun b hb => ?_
      refine spec_bind (mul_is (n := 8 * l) (by rw [digits_val]) (by omega)) fun c hc => spec_bind (add_is (n := 8 * l + k) (by rw [hc]) (by omega))
        fun c1 h1 => spec_bind (mul_is (n := 16384 * (8 * l + k)) (by rw [n_val, h1]) (by omega)) fun c2 h2 => ?_
      refine spec_bind (add_is (n := 16384 * (8 * l + k) + i) (by rw [h2]) (by omega)) fun j hj => ?_
      have jl : j.val < r.val.length := by rw [h.1]; omega
      refine spec_bind (At.vec_cell r jl) fun ⟨_, back⟩ ⟨_, e⟩ => (spec_ok _).2 ⟨_, rfl, by rw [e, List.length_set, h.1], fun n hn => ?_⟩
      rw [e, set_get _ _ _ jl]
      by_cases q : n = j.val
      · refine (if_pos q ▸ ?_ : _ = _).trans (if_pos (by omega)).symm
        rw [widen, hb, ha, hd.2 i hi k hk, digs, co_digit _ _ _ (Nat.mod_lt _ (by decide)), show n / 16384 / 8 = l by omega,
          show n / 16384 % 8 = k by omega, show n % 16384 = i by omega]
      · rw [if_neg q, h.2 n hn]; exact if_congr (by omega) rfl rfl
    · intro it it' r e h
      simp only [Totals.add_pair_loop0_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h.1, fun n hn => (h.2 n hn).trans (if_congr (by rw [digits_val]; omega) rfl rfl)⟩
  · intro it it' r e h
    simp only [Totals.add_pair_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.1, fun n hn => (h.2 n hn).trans (if_congr (by rw [n_val]; omega) rfl rfl)⟩
theorem add_pair_spec {T : Totals} {S} (h : PairPart D ph T S) {L : Slice Lane} (hL : LanesAre D L.val) {p : Fin 192} (hp : p ∈ D.pairs)
    (new : p ∉ S) {n x y : Usize} (hn : n.val = p) (hx : x.val < T.sides.val.length) (hy : y.val < T.sides.val.length)
    (sx : SideIs D ph T.sides.val[x.val]! (D.pair p).1) (sy : SideIs D ph T.sides.val[y.val]! (D.pair p).2) :
    Totals.add_pair T L n x y ⦃ r => r = { T with digits := r.digits, limbs := r.limbs, maps := r.maps, paired := r.paired, own := r.own } ∧
      PairPart D ph r (insert p S) ⦄ := by
  obtain ⟨⟨w, d, m, acc, w8, h2, h3, h4, h5⟩, h6, h7⟩ := h
  unfold Totals.add_pair
  refine spec_bind (products_spec hx hy sx sy) fun ⟨mp, hd⟩ ⟨p1, p2⟩ => spec_bind openings_val fun a ha => ?_
  refine spec_bind (mul_is (n := 16384 * 24) (by rw [ha, n_val]) (by decide)) fun b hb => spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun rows hr => ?_
  refine spec_bind (At.vec _ hx) fun u hu => spec_bind (At.vec _ hy) fun v hv => ?_
  refine spec_bind (own_product_spec (hu ▸ sx.phase) (hv ▸ sy.phase) ⟨le_rfl, le_rfl⟩ ⟨sx.small, sy.small⟩) fun o ⟨o1, o2⟩ => ?_
  refine spec_bind (of_eq (secret_deref _ o)) fun o' eo => ?_
  refine spec_bind (thirds_spec (l := o'.deref) (by rw [eo, deref_val]; exact o1) fun i _ => by exact_mod_cast abs_co_le o2 i) fun th ht => ?_
  refine spec_bind (Pₘ := fun r => r.1 = { T with paired := r.1.paired, own := r.1.own } ∧ Ints r.2.val (16384 * 24) (digs D p) ∧
    Paired r.1.paired.val (fun j => ∑ p ∈ insert p S, hid D p j) ∧ Owned r.1.own.val fun c => ∑ p ∈ insert p S, own D ph p c) ?_ ?_
  · unfold Totals.add_pair_loop0
    refine index_loop _ (fun l (r : Totals × alloc.vec.Vec I64) => r.1 = { T with paired := r.1.paired, own := r.1.own } ∧
      Ints r.2.val (16384 * 24) (fun n => if n / 16384 / 8 < l then digs D p n else 0) ∧
      Paired r.1.paired.val (fun j => ∑ p ∈ S, hid D p j + if j / 48 < l then hid D p j else 0) ∧
      Owned r.1.own.val fun c => ∑ p ∈ S, own D ph p c + if c / 8 < l then own D ph p c else 0) _ _ _ _ (by simp)
      ⟨rfl, ⟨by rw [hr.1, List.length_replicate, hb], fun i hi => ?_⟩, by simpa using h6, by simpa using h7⟩ ?_ ?_
    · rw [hr.1, getElem!_pos _ i (by rw [List.length_replicate, hb]; exact hi), List.getElem_replicate]; rfl
    · rintro l it it' ⟨R, rw⟩ hl e ⟨a1, a2, a3, a4⟩
      rw [lanes_val] at hl
      simp only [Totals.add_pair_loop0.body, e, bind_tc_ok, secret_deref]
      refine spec_bind (At.slice L (hL.1 ▸ hl)) fun ln hln => ?_
      have lane := hln ▸ hL.2 l hl
      refine spec_bind (At.vec _ (by rw [lane.ld, hn]; simpa [Scene.pairs] using hp)) fun dd hdd => ?_
      have cut := lane.digits p hp
      rw [← hn, ← hdd] at cut
      refine ite_spec (fun c => ?_) fun c => (spec_ok _).2 ⟨_, rfl, a1, ?_⟩
      · have cut : Digits dd.val (co (weight D l p)) := cut.resolve_left fun q => by
          have := congrArg UScalar.val c; rw [n_val] at this; simp [q.1] at this
        refine spec_bind (put_digits hl cut a2) fun r' hr' => spec_bind (add_constants_spec (ph := ph) a3 a4 hl (d := dd.deref) (by simpa using cut)
          (by simpa using p2) (by rw [deref_val]; exact ht) o2) fun R' ⟨b1, b2, b3⟩ => (spec_ok _).2 ⟨_, rfl, by rw [b1, a1], hr',
            ⟨b2.1, fun j hj => (b2.2 j hj).trans ?_⟩, b3.1, fun j hj => (b3.2 j hj).trans ?_⟩ <;> dsimp only <;> rw [add_assoc, if_step]
      · have z : weight D l p = 0 := (cut.resolve_right fun q => c (UScalar.eq_of_val_eq (by rw [n_val]; simpa using q.1))).2
        have dz (k : ℕ) := digit_zero z (Nat.mod_lt k (show 0 < 8 by decide))
        refine ⟨⟨a2.1, fun n hn => (a2.2 n hn).trans (if_skip fun q => ?_)⟩, ⟨a3.1, fun j hj => (a3.2 j hj).trans ?_⟩,
          a4.1, fun j hj => (a4.2 j hj).trans ?_⟩
        · rw [digs, q, dz, co_zero]
        · dsimp only; rw [if_skip fun q => by rw [hid, q, dz, nega_zero_left _ fun i _ => co_zero i]]
        · dsimp only; rw [if_skip fun q => by rw [own, q, dz, zero_mul, co_zero]]
    · rintro it it' ⟨R, rw⟩ e ⟨a1, a2, a3, a4⟩
      simp only [Totals.add_pair_loop0.body, e, bind_tc_ok]
      rw [lanes_val] at a2 a3 a4
      refine (spec_ok _).2 ⟨_, rfl, a1, ⟨a2.1, fun n hn => (a2.2 n hn).trans (if_pos (by omega))⟩, ⟨a3.1, fun j hj => (a3.2 j hj).trans ?_⟩,
        a4.1, fun j hj => (a4.2 j hj).trans ?_⟩ <;> dsimp only <;> rw [if_pos (by omega), sum_insert new, add_comm]
  rintro ⟨R, rw⟩ ⟨a1, a2, a3, a4⟩
  dsimp only at a1 a2 a3 a4 p1
  have l1 : R.digits = T.digits := by rw [a1]
  have l2 : R.limbs = T.limbs := by rw [a1]
  refine spec_bind (evals_of (e := 14) (by decide) _ n_val _ (by rw [limb_bits]; decide) rw.deref (x := digs D p) (by rw [deref_val]; exact a2) (by decide)
    fun i _ => (digs_le p i).trans_lt (by norm_num)) fun e1 he1 => spec_bind (push_is _ e1 (by rw [l1, h2.1]; omega)) fun v1 hv1 => ?_
  refine spec_bind (evals_of (e := 14) (by decide) _ n_val _ (by rw [limb_bits]; decide) mp.deref (x := lims D p) (by rw [deref_val]; exact p1) (by decide)
    fun i _ => (limb_le _ _ _).trans_lt (by norm_num)) fun e2 he2 => spec_bind (push_is _ e2 (by rw [l2, h3.1]; omega)) fun v2 hv2 => ?_
  rw [limb_bits] at he1 he2
  have grow {l l' : List ring.evals.Evals} {r x e y} (h : Waiting l w r x) (he : EvalsAre e 14 1 1 0 (16384 * r) y) (e' : l' = l ++ [e]) :
      Waiting l' (w + 1) r (Function.update x w y) := ⟨by simp [e', h.1], fun t ht => by
    rw [e', bang_push, h.1, Function.update_apply]; split_ifs
    exacts [he, h.2 t (by omega)]⟩
  have w1 := grow h2 he1 (l1 ▸ hv1); have w2 := grow h3 he2 (l2 ▸ hv2)
  have sum (n : ℕ) : acc n + ∑ t ∈ range (w + 1), prods (Function.update d w (digs D p) t) (Function.update m w (lims D p) t) n =
      ∑ p ∈ insert p S, prods (digs D p) (lims D p) n := by
    rw [sum_range_succ, sum_insert new, ← h5, Function.update_self, Function.update_self, ← add_assoc, add_comm,
      sum_congr rfl fun t ht => by rw [Function.update_of_ne (mem_range.1 ht).ne, Function.update_of_ne (mem_range.1 ht).ne]]
  have hm : SumsAre R.maps 14 1 (16384 * 288) acc := by rw [a1]; exact h4
  refine ite_spec (fun c => ?_) fun c => (spec_ok _).2 ⟨by rw [a1], ⟨w + 1, _, _, acc, ?_, w1, w2, hm, sum⟩, a3, a4⟩
  · refine spec_mono (gather_spec (T := { R with digits := v1, limbs := v2 }) w8 w1 w2 hm) fun r ⟨b1, b2⟩ =>
      ⟨by rw [b1, a1], ⟨0, d, m, _, by decide, ?_, ?_, b2, fun n => by simpa using sum n⟩, by rw [b1]; exact a3, by rw [b1]; exact a4⟩ <;>
      rw [b1] <;> exact ⟨rfl, by simp⟩
  · exact lt_of_le_of_ne w8 fun e => c (UScalar.eq_of_val_eq (by rw [group_val, ← e, ← w1.1]; simp))
theorem totals_new {n : Usize} (hn : n.val = D.L.cts) :
    Totals.new n ⦃ T => SidePart D ph T [] 0 ∧ SinglePart D T ∅ ∧ PairPart D ph T ∅ ⦄ := by
  have rep {α : Type} [Inhabited α] {a : α} {k j : ℕ} (h : j < k) : (List.replicate k a)[j]! = a := by
    rw [getElem!_pos _ j (by simpa using h), List.getElem_replicate]
  unfold Totals.new
  refine spec_bind (mul_is (n := 12) (by rw [lanes_val]; rfl) (by decide)) fun a ha => ?_
  refine spec_bind (Pₘ := fun v => v.val.length = 12 ∧ ∀ j < 12, SumsAre v.val[j]! 14 2 16384 0) ?_ fun sg hsg => ?_
  · unfold Totals.new_loop
    refine index_loop _ (fun k (v : alloc.vec.Vec _) => v.val.length = k ∧ ∀ j < k, SumsAre v.val[j]! 14 2 16384 0) _ _ _ _ (by simp)
      ⟨rfl, by simp⟩ ?_ ?_
    · rintro k it it' v hk e ⟨h1, h2⟩
      simp only [Totals.new_loop.body, e, bind_tc_ok]
      refine spec_bind single_bits fun b hb => spec_bind (sums_zero (e := 14) (by decide) _ n_val b (by omega) _ (by rw [n_val]; decide)) fun s hs => ?_
      rw [hb, n_val] at hs
      refine spec_bind (push_is v s (by omega)) fun v' hv => (spec_ok _).2 ⟨_, rfl, by simp [hv, h1], fun j hj => ?_⟩
      rw [hv, bang_push, h1]; split_ifs
      exacts [hs, h2 j (by omega)]
    · intro it it' v e h
      simp only [Totals.new_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, ha ▸ h⟩
  refine spec_bind recent_new fun r hr => spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun ad had => spec_bind openings_val fun o ho => ?_
  refine spec_bind (mul_is (n := 48) (by rw [ho]; rfl) (by decide)) fun b1 e1 => spec_bind (mul_is (n := 288) (by rw [e1, limbs_val]) (by decide))
    fun b2 e2 => spec_bind (mul_is (n := 16384 * 288) (by rw [e2, n_val]) (by decide)) fun b3 e3 => ?_
  refine spec_bind (sums_zero (e := 14) (by decide) _ n_val _ (by rw [limb_bits]; decide) b3 (by rw [e3]; decide)) fun mp hmp => ?_
  rw [limb_bits, e3] at hmp
  refine spec_bind openings_val fun o' ho' => spec_bind (mul_is (n := 144) (by rw [ho', limbs_val]) (by decide)) fun b4 e4 => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun pr hpr => spec_bind (mul_is (n := 12) (by rw [lanes_val]; rfl) (by decide)) fun b5 e5 => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun sn hsn => spec_bind openings_val fun o'' ho'' => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun ow how => ?_
  refine spec_bind (of_eq (secret_new _ ow)) fun ow' eo => ?_
  subst eo
  refine (spec_ok _).2 ⟨⟨hr, rfl, by simp⟩, ⟨by rw [had.1, List.length_replicate, hn], fun k hk => ?_, empty_subset _, hsg.1,
    by rw [hsn.1, List.length_replicate, e5], fun j hj => ⟨⟨0, hsg.2 j hj, by simp⟩, ?_⟩⟩,
    ⟨0, 0, 0, 0, by decide, ⟨rfl, by simp⟩, ⟨rfl, by simp⟩, hmp, by simp⟩, ⟨by rw [hpr.1, List.length_replicate, e4], fun j hj => ?_⟩,
    by rw [how.1, List.length_replicate, ho''], fun j hj => ?_⟩ <;> dsimp only
  · rw [had.1, rep (hn ▸ mem_cts.1 hk)]; simp
  · rw [hsn.1, rep (e5 ▸ hj)]; rfl
  · rw [hpr.1, rep (e4 ▸ hj)]; rfl
  · rw [how.1, rep (ho'' ▸ hj), big_zero]; rfl
theorem lane_new {c : Usize} {w : Slice U64} {cts m : ℕ} (hc : c.val = cts) (small : cts + m ≤ 368) {W : ℕ → Cell → Fp}
    (hl : w.val.length = 16384 * (cts + m)) (hw : ∀ v < cts + m, ∀ i : Cell, Word w.val[16384 * v + i.val]! (W v i)) (t : U64) :
    Lane.new c w t ⦃ r => r.total = t ∧ r.singles.val.length = cts ∧ r.digits.val.length = m ∧
      (∀ k < cts, Block r.singles.val[k]!.val (uncell fun i => 16384 * W k i)) ∧
      ∀ p < m, Cut r.digits.val[p]!.val (uncell fun i => 16384 * W (cts + p) i) ⦄ := by
  unfold Lane.new
  refine spec_bind (div_is n_val (by decide)) fun n hn => ?_
  have hn : n.val = cts + m := by rw [hn, Slice.len_val, Slice.length, hl]; omega
  refine spec_bind (Pₘ := fun r => r.1.val.length = cts ∧ r.2.val.length = m ∧
    (∀ k < cts, Block r.1.val[k]!.val (uncell fun i => 16384 * W k i)) ∧ ∀ p < m, Cut r.2.val[p]!.val (uncell fun i => 16384 * W (cts + p) i))
    ?_ fun ⟨_, _⟩ h => (spec_ok _).2 ⟨rfl, h⟩
  unfold Lane.new_loop0
  refine index_loop _ (fun v (r : alloc.vec.Vec (alloc.vec.Vec I64) × alloc.vec.Vec (alloc.vec.Vec (Array I8 8#usize))) =>
    r.1.val.length = min v cts ∧ r.2.val.length = v - cts ∧ (∀ k < min v cts, Block r.1.val[k]!.val (uncell fun i => 16384 * W k i)) ∧
      ∀ p < v - cts, Cut r.2.val[p]!.val (uncell fun i => 16384 * W (cts + p) i)) _ _ _ _ (by simp) ⟨by simp, by simp, by simp, by simp⟩ ?_ ?_
  · rintro v it it' ⟨a, b⟩ hv e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [Lane.new_loop0.body, e, bind_tc_ok, secret_deref]
    refine spec_bind (mul_is (n := 16384 * v) (by rw [n_val]) (by omega)) fun i hi => spec_bind (add_is (n := v + 1) rfl (by omega)) fun j hj => ?_
    refine spec_bind (mul_is (n := 16384 * (v + 1)) (by rw [n_val, hj]) (by omega)) fun i' hi' => ?_
    refine spec_bind (At.part w (by omega) (by omega)) fun s hs => ?_
    have ws (i : Cell) : Word s.val[i.val]! (W v i) := by rw [hs.2.1 i (by omega), hi]; exact hw v (by omega) i
    refine spec_bind (Pₘ := fun y => y = true ∨ ∀ i : Cell, W v i = 0) ?_ fun y hy => ?_
    · unfold Lane.new_loop0_loop0
      refine index_loop _ (fun k (y : Bool) => y = true ∨ ∀ i : Cell, i.val < k → W v i = 0) _ _ _ _ (by simp) (by simp) ?_ ?_
      · intro k it it' y hk e h
        rw [n_val] at hk
        simp only [Lane.new_loop0_loop0.body, e, bind_tc_ok]
        refine spec_bind (At.slice s (by omega)) fun f hf => spec_bind (ne_spec f _) fun z hz =>
          (spec_ok _).2 ⟨_, rfl, ?_⟩
        by_cases q : f = moulin_core.field.Fp.ZERO
        · refine h.imp (by simp +contextual) fun h i hi => ?_
          by_cases c : i.val = k.val
          · have := ws i
            rw [c, ← hf, q] at this
            exact ZMod.val_injective _ (this.symm.trans fp_zero)
          · exact h i (by omega)
        · exact .inl (by simp [hz.2 q])
      · intro it it' y e h
        simp only [Lane.new_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, h.imp id fun h i => h i (by rw [n_val]; exact i.isLt)⟩
    refine spec_bind (Pₘ := fun x => Block x.val (uncell fun i => 16384 * W v i)) (ite_spec (fun q => ?_) fun q => (spec_ok _).2 (.inl ⟨rfl, ?_⟩))
      fun x hx => ite_spec (fun q => ?_) fun q => ?_
    · refine spec_bind (from_slots_spec s (v := W v) ?_) fun u hu => spec_mono (alloc.slice.Slice.to_vec_spec _ _ fun _ _ => rfl) fun u' e' => .inr ?_
      · exact below_of (by omega) ws
      · rw [show u'.val = u.val from by rw [← deref_val u, e']; rfl]
        exact ⟨hu.1, fun i hi => (hu.2 i hi).trans (co_uncell _ hi).symm⟩
    · exact ext_co fun i hi => by rw [co_uncell _ hi]; simp [hy.resolve_left q, co_zero]
    · have q : v.val < cts := hc ▸ q
      refine spec_bind (push_is a x (by omega)) fun a' ha' => (spec_ok _).2 ⟨_, rfl, by simp [ha']; omega, by dsimp only; omega, fun k hk => ?_,
        fun p hp => by omega⟩
      rw [ha', bang_push, h1]; split_ifs with z
      exacts [(show k = v.val by omega) ▸ hx, h3 k (by omega)]
    · have q : ¬ v.val < cts := hc ▸ q
      refine spec_bind (Pₘ := fun u => Cut u.val (uncell fun i => 16384 * W v i)) ?_ fun u hu => spec_bind (push_is b u (by omega)) fun b' hb' =>
        (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, by simp [hb']; omega, fun k hk => h3 k (by omega), fun p hp => ?_⟩
      · have len : x.val.length ≤ 16384 := hx.elim (fun h => by simp [h.1]) fun h => h.1.le
        unfold Lane.new_loop0_loop1
        refine index_loop _ (fun i (u : alloc.vec.Vec (Array I8 8#usize)) => u.val.length = i ∧
          ∀ j < i, ∀ k < 8, (u.val[j]!.val[k]!).val = dg k (x.val[j]!).val) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
        · rintro i it it' u hi e ⟨u1, u2⟩
          have hi : i.val < x.val.length := by simpa using hi
          have hx := hx.resolve_left fun h => by simp [h.1] at hi
          simp only [Lane.new_loop0_loop1.body, e, bind_tc_ok]
          refine spec_bind (At.vec x hi) fun z hz => spec_bind (digits_spec z ?_) fun g hg => spec_bind (push_is u g (by omega)) fun u' hu =>
            (spec_ok _).2 ⟨_, rfl, by simp [hu, u1], fun j hj k hk => ?_⟩
          · rw [hz, hx.2 i (by omega), co_uncell _ (by omega), Int.abs_eq_natAbs]
            exact_mod_cast (ZMod.natAbs_valMinAbs_le _).trans (by decide)
          · rw [hu, bang_push, u1]; split_ifs with c
            exacts [by rw [hg k hk, hz, c], u2 j (by omega) k hk]
        · rintro it it' u e ⟨u1, u2⟩
          simp only [Lane.new_loop0_loop1.body, e, bind_tc_ok]
          have u1 : u.val.length = x.val.length := by simpa using u1
          refine (spec_ok _).2 ⟨_, rfl, hx.imp (fun h => ⟨List.length_eq_zero_iff.1 (by simp [u1, h.1]), h.2⟩) fun h =>
            ⟨u1.trans h.1, fun j hj k hk => ?_⟩⟩
          rw [u2 j (by simpa [h.1] using hj) k hk, h.2 j hj]
      · rw [hb', bang_push, h2]; split_ifs with z
        exacts [(show cts + p = v.val by omega) ▸ hu, h4 p (by omega)]
  · rintro it it' ⟨a, b⟩ e h
    simp only [Lane.new_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [hn] using h⟩
end Refine.MoulinUnaided.Engine.Op
