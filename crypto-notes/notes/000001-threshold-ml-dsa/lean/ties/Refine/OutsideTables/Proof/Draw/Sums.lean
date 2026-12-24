import Refine.OutsideTables.Proof.Draw.Kernels
import Refine.OutsideTables.Proof.Calls.Values
/-! # Weights and sums of whole values -/
noncomputable section
namespace Refine.OutsideTables.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Classical
open outside_tables.profile (Profile)
open outside_tables.order (Order)
open outside_tables.forms (Both)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P Fp room IsP pointP)
open Refine.Mldsa (read)
open Refine.SeedEngine.Proof.Roots (sget vget vmut rewrite_loop)
open Refine.SeedEngine.Proof.Gr (nats_at aget each_loop mask_spec)
open Refine.Frazil (Source Seeded Serves IsModulus WeighsG residues planes inSlot deg ringBits)
open Refine.Frazil.Draw (nth Near WordsAt Ahead inP wadd64 wmul64 wadd128 wmul128 nats_ext map_at sset)
open Refine.Frazil.Draw.Add (nth_eq nth_get nth_lt nth_set nth_take nth_drop from_mut slice_to)
open Refine.Frazil.Sources (D whole)
open Refine.Frazil.Sources (Table bitsProd)

/-! ## Weights -/
/-- o gives φ_U of the holder of k in slot s, modulo P and in E. -/
def Weighs (k : seed_engine.keys.Keys) (s : ℕ) (o : draw.Over) : Prop := ∀ U : U32, U.val < 2 ^ k.terms.n.val →
  draw.Over.large o U ⦃ r => IsP r (phi pointP (-(s : Fp)) U.val k.me.val) ⦄ ∧
  draw.Over.of o U ⦃ a b => IsP a (phi pointP (-(s : Fp)) U.val k.me.val) ∧ b.val < 2 ^ degreeOf k.terms ∧
    inE (degreeOf k.terms) b.val = phi (pointE (degreeOf k.terms)) (slotE k.terms s) U.val k.me.val ⦄
theorem part_spec (W : Words64) {k : seed_engine.keys.Keys} (hk : Seeded k) (s a b : Usize) (hs : s.val ≤ 32) (hab : a.val ≤ b.val) (hb : b.val ≤ 31)
    (h : b.val - a.val ≤ 16) :
    draw.part k s a b ⦃ r => Table IsP (b.val - a.val) (fun i => phi pointP (-(s.val : Fp)) (2 ^ (a.val + i)) k.me.val) r.val ⦄ := by
  have hm : k.me.val < 32 := by have := hk.me; have := hk.valid.2.2.1; omega
  have := usize_big
  unfold draw.part draw.part_loop
  step as ⟨d, hd⟩
  refine spec_bind (Frazil.Sources.shl_one d (by omega)) fun c hc => ?_
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by simp; omega)) fun v hv => ?_
  rw [with_capacity_val, List.nil_append] at hv
  refine index_loop _ (fun j (x : alloc.vec.Vec U64) => a.val ≤ j ∧
      Table IsP (j - a.val) (fun i => phi pointP (-(s.val : Fp)) (2 ^ (a.val + i)) k.me.val) x.val)
    _ _ _ _ hab ⟨le_rfl, by rw [hv, Nat.sub_self]; exact Table.start IsP Large.isP_one _⟩ ?_ ?_
  · rintro u it it' x hu e ⟨l, q⟩
    simp only [draw.part_loop.body, e, bind_tc_ok]
    refine spec_bind (Frazil.Sources.one_shl u (by omega)) fun U hU => spec_bind (phi_spec W U k.me s hm hs) fun y hy => ?_
    refine spec_bind (Frazil.Sources.double_p_spec (by omega) x q y
      (by rwa [hU, show u.val = a.val + (u.val - a.val) by omega] at hy)) fun z hz => (spec_ok _).2 ?_
    exact ⟨_, rfl, by omega, by rwa [show u.val + 1 - a.val = u.val - a.val + 1 by omega]⟩
  · rintro it it' x e ⟨-, q⟩
    simp only [draw.part_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, q⟩
theorem over_new (W : Words64) {k : seed_engine.keys.Keys} (hk : Seeded k) (s : Usize) (hs : s.val < k.terms.slots.val) :
    draw.Over.new k s ⦃ Weighs k s.val ⦄ := by
  have hn := hk.valid.2.2.1
  have s16 : k.terms.slots.val ≤ 16 := by obtain ⟨_, _, _, _, _, _, _⟩ := hk.valid; omega
  unfold draw.Over.new
  step as ⟨half, hh⟩
  refine spec_bind (part_spec W hk s 0#usize half (by omega) (by simp) (by omega) (by simp; omega)) fun u hu => ?_
  refine spec_bind (part_spec W hk s half k.terms.n (by omega) (by omega) hn (by omega)) fun v hv => ?_
  refine spec_bind (Frazil.Sources.overE_spec hk s hs) fun oe he => (spec_ok _).2 fun U hU => ?_
  have large : draw.Over.large ⟨half, Array.make 2#usize [u, v], oe⟩ U ⦃ r => IsP r (phi pointP (-(s.val : Fp)) U.val k.me.val) ⦄ := by
    simp only [UScalar.ofNatCore_val_eq, Nat.sub_zero, Nat.zero_add] at hu
    have e : half.val + (k.terms.n.val - half.val) = k.terms.n.val := by omega
    obtain ⟨l1, l2, x, y, hx, hy, hxy⟩ := Frazil.Sources.halves IsP hu hv (U := U.val) (by rwa [e])
    unfold draw.Over.large
    step as ⟨a, ha⟩
    simp only [lift, bind_tc_ok]
    refine spec_bind (Frazil.Sources.shl_one half (by omega)) fun c hc => ?_
    have := Nat.two_pow_pos half.val
    step as ⟨m, hm⟩
    have lo := Frazil.Sources.low_place U (half := half) (m := m) (by omega)
    obtain rfl : a = u := by simpa using ha
    step as ⟨s, hs⟩
    step as ⟨b, hb⟩
    obtain rfl : b = v := by simpa using hb
    refine spec_bind (Frazil.Sources.high_place U half (by omega)) fun i hi => ?_
    step as ⟨t, ht⟩
    rw [Frazil.Sources.phi_bitsProd _ _ _ (by omega) hU, ← e, ← hxy]
    exact Large.mulP s t (by rwa [hs, ← getElem!_pos, lo]) (by rwa [ht, ← getElem!_pos, hi])
  refine ⟨large, ?_⟩
  unfold draw.Over.of
  refine spec_bind large fun a ha => spec_bind (he U hU) fun b hb => ?_
  simp only [lift, bind_tc_ok, spec_ok]
  exact ⟨ha, (Frazil.Sources.cast_up b).symm ▸ hb⟩
theorem overs_spec (W : Words64) {k : seed_engine.keys.Keys} (hk : Seeded k) (n : Usize) (hn : n.val ≤ k.terms.slots.val) :
    draw.overs k n ⦃ r => r.val.length = n.val ∧ ∀ s, ∀ o ∈ r.val[s]?, Weighs k s o ⦄ := by
  have s16 : k.terms.slots.val ≤ 16 := by obtain ⟨_, _, _, _, _, _, _⟩ := hk.valid; omega
  have := usize_big
  unfold draw.overs draw.overs_loop
  refine index_loop _ (fun j (r : alloc.vec.Vec draw.Over) => r.val.length = j ∧ ∀ s, ∀ o ∈ r.val[s]?, Weighs k s o) _ _ _ _ (by simp)
    (by simp [with_capacity_val]) ?_ ?_
  · rintro s it it' x hs e ⟨l, q⟩
    simp only [draw.overs_loop.body, e, bind_tc_ok]
    refine spec_bind (over_new W hk s (by omega)) fun o ho => spec_bind (alloc.vec.Vec.push_spec x o (by omega)) fun y hy =>
      (spec_ok _).2 ⟨_, rfl, by simp [hy, l], fun t z hz => ?_⟩
    rw [hy, Option.mem_def, List.getElem?_append] at hz
    split at hz
    · exact q t z hz
    · obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 hz
      obtain rfl : t = s.val := by simp at h1; omega
      simpa using ho
  · rintro it it' x e q
    simp only [draw.overs_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, q⟩

/-! ## Sums -/
/-- The weight of row a, and element i of the rows weighed by the elements of E under 2^m. -/
def rowWeight (a : ℕ) : ℕ := if a < 16 then a else (a - 16) * 16
def rowTerm (m a : ℕ) : K := if rowWeight a < 2 ^ m then inE m (rowWeight a) else 0
def weighed (m n : ℕ) (l : List U64) (c i : ℕ) : K := ∑ a ∈ Finset.range c, whole (fun t => D (nth l (4 * n * a + (4 * i + t)))) * rowTerm m a
/-- x holds the values v, with c terms since the last fold. -/
structure Summing (m : ℕ) (l : Lens) (x : draw.Sums) (v : Vals) (c : ℕ) : Prop where
  p : x.p.val.length = l.1 ∧ ∀ i < l.1, Near (nth x.p.val i) (v.1 i) (P + c * 2 ^ 113)
  k : x.k.val.length = 128 * l.2 ∧ ∀ i < l.2, weighed m l.2 x.k.val 32 i = v.2 i
theorem Summing.congr {m l x v v' c} (h : Summing m l x v c) (e₁ : ∀ i < l.1, v.1 i = v'.1 i) (e₂ : ∀ i < l.2, v.2 i = v'.2 i) :
    Summing m l x v' c := ⟨⟨h.p.1, fun i hi => e₁ i hi ▸ h.p.2 i hi⟩, h.k.1, fun i hi => e₂ i hi ▸ h.k.2 i hi⟩
theorem whole_add (f g : ℕ → K) : whole (fun t => f t + g t) = whole f + whole g := by simp only [whole]; ring
theorem whole_congr {f g : ℕ → K} (h : ∀ t < 4, f t = g t) : whole f = whole g := by
  simp only [whole, h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)]
theorem D_zero : D 0 = 0 := by simp [D, digits]

theorem sums_new (W : Words64) (m : ℕ) {l : Lens} (a : Array Usize 2#usize) (ha : IsLens a l) (h : l.2 < 2 ^ 32) :
    draw.Sums.new a ⦃ x => Summing m l x 0 0 ⦄ := by
  have := umax W
  have a0 : (a.val[0]!).val = l.1 := by rw [← nats_at, ha]; rfl
  have a1 : (a.val[1]!).val = l.2 := by rw [← nats_at, ha]; rfl
  unfold draw.Sums.new
  rw [aget a 0#usize (by simp), bind_tc_ok]
  refine spec_bind (Frazil.Draw.fromElem_spec _ _ rfl _) fun v hv => ?_
  rw [aget a 1#usize (by simp), bind_tc_ok]
  refine spec_bind (Usize.mul_spec (x := 128#usize) (y := a.val[1]!) (by simp only [UScalar.ofNatCore_val_eq, a1]; omega)) fun n hn => ?_
  refine spec_bind (Frazil.Draw.fromElem_spec _ _ rfl _) fun w hw => (spec_ok _).2 ⟨⟨?_, fun i _ => ?_⟩, ?_, fun i _ => ?_⟩
  · exact (by simpa using congrArg List.length hv : _ = _).trans a0
  · rw [hv, Frazil.Draw.nth_zeros rfl]; exact Frazil.Draw.near_zero _
  · rw [hw, List.length_replicate, hn, ← a1]; rfl
  · simp [weighed, hw, Frazil.Draw.nth_zeros (show (0#u64).val = 0 from rfl), whole]

/-- A row gains the words x. -/
theorem weighed_row {m n r i : ℕ} {l l' x : List U64} (hr : r < 32) (hi : i < n)
    (h : ∀ j, D (nth l' j) = D (nth l j) + if 4 * n * r ≤ j ∧ j < 4 * n * r + 4 * n then D (nth x (j - 4 * n * r)) else 0) :
    weighed m n l' 32 i = weighed m n l 32 i + whole (fun t => D (nth x (4 * i + t))) * rowTerm m r := by
  have e (a : ℕ) : whole (fun t => D (nth l' (4 * n * a + (4 * i + t)))) = whole (fun t => D (nth l (4 * n * a + (4 * i + t)))) +
      if a = r then whole (fun t => D (nth x (4 * i + t))) else 0 := by
    have c (t : ℕ) (ht : t < 4) := Frazil.Sources.cell_iff (row := 4 * n) (r := a) (r' := r) (j := 4 * i + t) (a := 0) (n := 4 * n)
      (by omega) (by omega)
    split
    · subst a
      rw [← whole_add]
      exact whole_congr fun t ht => by rw [h, if_pos (by omega), Nat.add_sub_cancel_left]
    · rw [add_zero]
      exact whole_congr fun t ht => by rw [h, if_neg fun d => ‹¬ _› ((c t ht).1 (by omega)).1, add_zero]
  simp only [weighed, e, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_range, hr, if_true]
theorem rowTerms {m w : ℕ} (hw : w < 2 ^ m) (h : w < 256) : rowTerm m (w % 16) + rowTerm m (16 + w / 16) = inE m w := by
  have a : rowWeight (w % 16) = w % 16 := if_pos (by omega)
  have b : rowWeight (16 + w / 16) = 0 + 2 ^ 4 * (w / 16) := by rw [rowWeight, if_neg (by omega)]; omega
  rw [rowTerm, rowTerm, a, b, if_pos (by omega), if_pos (by omega), inE, inE, inE, Proof.digits_add _ (by norm_num)]
  conv_rhs => rw [show w = w % 16 + 2 ^ 4 * (w / 16) by omega, Proof.digits_add _ (by omega)]
  simp [digits]

theorem sums_add (W : Words64) {m : ℕ} (hm : m ≤ 8) {l : Lens} {v : Vals} {c : ℕ} (x : draw.Sums) (hx : Summing m l x v c) (hc : c < 2 ^ 14)
    (p k : Slice U64) (hp : p.val.length = l.1) (hk : k.val.length = 4 * l.2) (a : U64) (b : Usize) {y} (ha : IsP a y) (hb : b.val < 2 ^ m)
    (folds : Bool) : draw.Sums.add x (p, k) (a, b) folds ⦃ r => Summing m l r
      (v + (fun i => nth p.val i * y, fun i => whole (fun t => D (nth k.val (4 * i + t))) * inE m b.val)) (if folds then 0 else c + 1) ⦄ := by
  have b256 : b.val < 256 := hb.trans_le (Nat.pow_le_pow_right two_pos hm)
  have big : P < 2 ^ 49 := by norm_num [P, q]
  have := umax W
  have prod (i : ℕ) : nth p.val i * a.val ≤ 2 ^ 113 := (Nat.mul_le_mul (nth_lt p.val i).le (ha.1.trans big).le).trans (by norm_num [UScalarTy.numBits])
  unfold draw.Sums.add
  simp only [lend, bind_tc_ok, Std.uncurry_apply_pair]
  simp only [lift, bind_tc_ok]
  refine spec_bind (Frazil.Draw.add_strings_spec x.p.slice p a (hp.trans hx.p.1.symm).le fun i hi => ?_) fun s1 ⟨l1, e1⟩ => ?_
  · have := (hx.p.2 i (hp ▸ hi)).2
    have := prod i
    show nth x.p.val i + _ < _
    omega
  have low : (b &&& 15#usize).val = b.val % 16 := by rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 4
  have kl : x.k.slice.val.length = 128 * l.2 := hx.k.1
  refine spec_bind (add_row_spec x.k.slice k _ (by rw [kl, hk, low]; nlinarith [Nat.mod_lt b.val (show 0 < 16 by norm_num)])) fun s3 ⟨l3, e3⟩ => ?_
  refine spec_bind (Frazil.Sources.shr_four b) fun i3 h3 => ?_
  step as ⟨i4, h4⟩
  refine spec_bind (add_row_spec s3 k i4 (by rw [l3, kl, hk, h4, h3]; nlinarith [show b.val / 16 < 16 by omega])) fun s5 ⟨l5, e5⟩ => ?_
  rw [hk] at e3 e5
  have rows : s5.val.length = 128 * l.2 ∧ ∀ i < l.2, weighed m l.2 s5.val 32 i = v.2 i + whole (fun t => D (nth k.val (4 * i + t))) * inE m b.val :=
    ⟨l5.trans (l3.trans kl), fun i hi => by
      rw [weighed_row (by omega) hi e5, weighed_row (by omega) hi e3, add_assoc, ← mul_add, low, h4, h3, rowTerms hb b256, ← hx.k.2 i hi]; rfl⟩
  have near (i : ℕ) (hi : i < l.1) : Near (nth s1.val i) (v.1 i + (nth p.val i : Fp) * y) (P + (c + 1) * 2 ^ 113) := by
    obtain ⟨q1, q2⟩ := hx.p.2 i hi
    have := prod i
    rw [e1, if_pos (hp ▸ hi)]
    exact ⟨by rw [Nat.cast_add, Nat.cast_mul, ← q1, ← ha.2]; rfl, by show nth x.p.val i + _ ≤ _; omega⟩
  have l1 : s1.val.length = l.1 := l1.trans hx.p.1
  cases folds
  · exact (spec_ok _).2 ⟨⟨l1, near⟩, rows⟩
  · simp only [if_true]
    unfold draw.fold draw.fold_loop
    refine spec_bind (Proof.Gaps.slice_loop _ (fun j (u : U128) => u.val = nth s1.val j % P) s1 ?_ ?_) fun r ⟨lr, q⟩ =>
      (spec_ok _).2 ⟨⟨lr.trans l1, fun i hi => ?_⟩, rows⟩
    · intro i it it' y hi nx ly e
      simp only [draw.fold_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget y i (by omega), e]
      refine spec_bind (inP.2.2.1 _).1 fun u hu => ?_
      simp only [lift, bind_tc_ok, sset y i _ (by omega)]
      exact (spec_ok _).2 ⟨_, by rw [U64.cast_U128_val_eq, hu, nth_eq], rfl⟩
    · intro it it' y nx
      simp only [draw.fold_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    · show Near (nth r.val i) _ _
      rw [nth_eq, q i (l1 ▸ hi)]
      exact (near i hi).fold (by norm_num [P]) _

theorem sums_finish (W : Words64) {m : ℕ} {l : Lens} (hl : l.2 < 2 ^ 32) {v : Vals} {c : ℕ} (x : draw.Sums) (hx : Summing m l x v c)
    (e : seed_engine.small.Small) (he : IsSmall e m) : draw.Sums.finish x e ⦃ r => Has l r v ⦄ := by
  have := umax W
  have hb : System.Platform.numBits = 64 := W
  have m8 := he.1.bounds.2.1
  unfold draw.Sums.finish draw.Sums.finish_loop
  step as ⟨n, hn⟩
  have hn : n.val = l.2 := by rw [hn]; simp [hx.k.1]
  refine spec_bind (Frazil.Draw.reduce_large_spec _) fun p hp => ?_
  refine spec_bind (Frazil.Draw.fromElem_spec _ _ (by rfl) n) fun z hz => ?_
  refine spec_bind (index_loop _ (fun a (r : alloc.vec.Vec seed_engine.k.K) => r.val.length = l.2 ∧ ∀ i < l.2, elK r.val[i]! = weighed m l.2 x.k.val a i)
    (fun r => r.val.length = l.2 ∧ ∀ i < l.2, elK r.val[i]! = weighed m l.2 x.k.val 32 i) _ _ _ (by simp)
    ⟨by simp [hz, hn], fun i hi => by simp [hz, hn, hi, weighed]⟩ ?_ ?_) fun r ⟨lr, q⟩ => (spec_ok _).2 ⟨?_, ?_⟩
  · rintro a it it' y ha nx ⟨ly, q⟩
    have ha : a.val < 32 := ha
    simp only [draw.Sums.finish_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (Pₘ := fun w : Usize => w.val = rowWeight a.val) ?_ fun w hw => ?_
    · unfold rowWeight
      split
      · exact (spec_ok _).2 (by rw [if_pos (by scalar_tac)])
      · step as ⟨i, hi⟩
        step as ⟨j, hj⟩
        rw [if_neg (by scalar_tac), hj, hi, Nat.shiftLeft_eq]
        exact Nat.mod_eq_of_lt (by simp only [Usize.size, Usize.numBits, UScalarTy.numBits, hb]; omega)
    have w256 : w.val < 256 := by rw [hw, rowWeight]; split <;> omega
    have em := he.2.1
    step as ⟨i, hi⟩
    rw [Nat.shiftRight_eq_div_pow, em] at hi
    split
    · have lt : w.val < 2 ^ m := by
        have : i.val = 0 := by scalar_tac
        exact (Nat.div_eq_zero_iff_lt (Nat.two_pow_pos m)).1 (hi ▸ this)
      step as ⟨i1, h1⟩
      have : i1.val * a.val ≤ 128 * l.2 := by rw [h1, hn]; nlinarith
      step as ⟨i2, h2⟩
      refine spec_bind (vec_from x.k i2 (by rw [hx.k.1]; omega)) fun s hs => ?_
      simp only [lend, bind_tc_ok, Std.uncurry_apply_pair]
      simp only [lift, bind_tc_ok]
      have c8 := Frazil.Sources.cast_byte w w256
      refine spec_bind (Proof.embedK_spec e _ he ⟨c8 ▸ lt, rfl⟩) fun t ht => ?_
      refine spec_bind (weigh_row_spec s t y.slice (by
        show 4 * y.val.length ≤ _; rw [ly, hs, List.length_drop, hx.k.1, h2, h1, hn]; have : 4 * l.2 * a.val + 4 * l.2 ≤ 128 * l.2 := by nlinarith
        omega)) fun r ⟨lr, qr⟩ => (spec_ok _).2 ⟨_, rfl, lr.trans ly, fun j hj => ?_⟩
      have := qr j (by show j < y.val.length; omega)
      show elK r.val[j]! = _
      rw [this, ht, c8, weighed, Finset.sum_range_succ, ← weighed, ← q j hj, rowTerm, ← hw, if_pos lt, hs, h2, h1, hn]
      simp only [nth_drop]
      rfl
    · refine (spec_ok _).2 ⟨_, rfl, ly, fun j hj => ?_⟩
      have : ¬ w.val < 2 ^ m := fun lt => ‹¬ _› (UScalar.eq_of_val_eq (by rw [hi, Nat.div_eq_of_lt lt]; rfl))
      rw [weighed, Finset.sum_range_succ, ← weighed, rowTerm, ← hw, if_neg this, mul_zero, add_zero, q j hj]
  · rintro it it' y nx q
    simp only [draw.Sums.finish_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, q⟩
  · rw [deref_val] at hp
    exact hp.trans (Frazil.Draw.mod_residues hx.p.1 fun i hi => (hx.p.2 i hi).1)
  · refine List.ext_getElem (by simp [elsK, lr]) fun i h1 h2 => ?_
    have hi : i < l.2 := by simpa using h2
    simp only [elsK, List.getElem_map, List.getElem_range]
    rw [← hx.k.2 i hi, ← q i hi, getElem!_pos]

end Refine.OutsideTables.Proof.Draw
