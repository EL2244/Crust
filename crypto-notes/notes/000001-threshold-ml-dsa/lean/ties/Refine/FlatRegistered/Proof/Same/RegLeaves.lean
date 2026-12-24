-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.RegTree
import Refine.FlatRegistered.Proof.Same.RegPowers
import Refine.FlatRegistered.Proof.Same.RegisteredPlanes
import Refine.FlatRegistered.Proof.Same.Run
import Refine.Flat203.Proof.Math.Sides
/-! # The test on the leaves of the registered form -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Rust Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Aggregate.Registered (Pub Mid)
open Aggregate.Flat (cat eqR)
open Aggregate.Registered (record)
open Refine.Flat203.Reg (remAt quoAt modAt recordLeaf inUse)
variable {P : Pub} {n : ℕ} {p η : ℕ → L}

theorem put_squares_spec (v : Slice e.E) (f : registered.records.Field) (x : e.E) (hv : Pt IsL v.val n p)
    (hf : f.at.val + f.bits.val ≤ n) : registered.link.put_squares v f x ⦃ r => Pt IsL r.val n
      fun k => if f.at.val ≤ k ∧ k < f.at.val + f.bits.val then toL x ^ 2 ^ (k - f.at.val) else p k ⦄ := by
  have hl := hv.1
  unfold registered.link.put_squares registered.link.put_squares_loop
  refine range_loop _ f.bits.val (fun i (s : Slice e.E × e.E) => toL s.2 = toL x ^ 2 ^ i ∧ Pt IsL s.1.val n
    fun k => if f.at.val ≤ k ∧ k < f.at.val + i then toL x ^ 2 ^ (k - f.at.val) else p k) _ _ _ rfl (by simp)
    ⟨by simp, hv.congr fun k _ => (if_neg (by simp)).symm⟩ ?_ ?_
  · rintro i it it' ⟨s, y⟩ hi e ⟨h1, h2⟩
    have hs := h2.1
    simp only [registered.link.put_squares_loop.body, e, bind_tc_ok]
    dsimp only at h1 h2 hs
    step as ⟨j, hj⟩
    step as ⟨s', hs'⟩
    step as ⟨z, hz⟩
    refine ⟨(s', z), rfl, by rw [hz, h1, ← pow_mul, pow_succ], ?_⟩
    rw [hs', Slice.set_val_eq]
    refine (h2.set (y := toL x ^ 2 ^ i.val) h1).congr fun k _ => ?_
    by_cases c : k = j.val
    · rw [c, Function.update_self, if_pos (by omega), hj, Nat.add_sub_cancel_left]
    · rw [Function.update_of_ne c]; exact if_congr (by omega) rfl rfl
  · rintro it ⟨s, y⟩ e ⟨-, h2⟩
    simp only [registered.link.put_squares_loop.body, e, bind_tc_ok, WP.spec_ok]
    exact ⟨s, rfl, h2⟩

theorem nine_val : fq.DEGREE.val = 9 := by simp [fq.DEGREE]
theorem remainder_spec (t : Usize) (ht : t.val < 14) : registered.records.remainder t ⦃ f => (f.at.val, f.bits.val) = remAt t.val ⦄ := by
  have := nine_val
  have h23 : registered.RING_BITS.val = 23 := by simp [registered.RING_BITS]
  have h41 : registered.DIGEST_BITS ⦃ r => r.val = 41 ⦄ := by simp [registered.DIGEST_BITS, fp.BITS]
  unfold registered.records.remainder remAt
  split
  · step as ⟨i, hi⟩
    rw [if_pos (by scalar_tac), hi, h23]
  · step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step with h41 as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step with h41 as ⟨i5, h5⟩
    rw [if_neg (by scalar_tac), h4, h3, h2, h1, hi, h5, h23, this]
theorem quotient_spec (t : Usize) (ht : t.val < 14) : registered.records.quotient t ⦃ f => (f.at.val, f.bits.val) = quoAt t.val ⦄ := by
  have := nine_val
  have h448 : registered.records.QUOTIENTS_AT.val = 448 := by simp [registered.records.QUOTIENTS_AT]
  unfold registered.records.quotient quoAt
  step with array_get registered.records.QUOTIENT_BITS 0#usize (by simp) as ⟨a, ha⟩
  step with array_get registered.records.QUOTIENT_BITS 1#usize (by simp) as ⟨b, hb⟩
  have h35 : a.val = 35 := by rw [ha]; simp [registered.records.QUOTIENT_BITS]
  have h26 : b.val = 26 := by rw [hb]; simp [registered.records.QUOTIENT_BITS]
  split
  · step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    rw [if_pos (by scalar_tac), h1, hi, h448, h35]
  · step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    rw [if_neg (by scalar_tac), h4, h3, h2, h1, hi, h448, h35, h26, this]
theorem modulus_spec (t : Usize) : registered.records.modulus t ⦃ r => r.val = modAt t.val ⦄ := by
  have := nine_val
  unfold registered.records.modulus modAt
  split
  · rw [if_pos (by scalar_tac), WP.spec_ok]; simp [fq.Q]
  · rw [if_neg (by scalar_tac)]; exact P_spec

theorem record_leaves_spec (g : link.plain.Generators) (hg : Pt IsL g.eta.val 14 η) :
    registered.link.record_leaves g ⦃ r => Pt IsL r.val 1024 (recordLeaf η) ⦄ := by
  have h16 : registered.records.WORDS.val = 16 := by simp [registered.records.WORDS]
  unfold registered.link.record_leaves registered.link.record_leaves_loop
  step as ⟨i, hi⟩
  step as ⟨one, h1⟩
  step with alloc.vec.from_elem_spec e.E.Insts.CoreCloneClone one i rfl as ⟨v, hv, _⟩
  step with row_words_spec as ⟨w, hw⟩
  refine range_loop _ 14 (fun t (v : alloc.vec.Vec e.E) => Pt IsL v.val 1024 fun k => ∏ u ∈ range t, η u ^ record k u) _ _ _
    hw (by simp) ⟨by rw [hv, List.length_replicate]; omega, fun k hk => ?_⟩ ?_ ?_
  · rw [hv, getElem!_pos _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]; simpa using h1
  · intro t it it' v ht e hv
    simp only [registered.link.record_leaves_loop.body, e, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    step with array_get g.eta t (by simpa using ht) as ⟨x, hx⟩
    have hx' : toL x = η t.val := hx ▸ hg.2 _ ht
    obtain ⟨f1, f2, f3⟩ := Flat203.Reg.fields_fit ht
    step with remainder_spec t ht as ⟨f, hf⟩
    rw [← hf] at f1
    step with put_squares_spec v.slice f x hv (by dsimp only at f1; omega) as ⟨s, hs⟩
    step with quotient_spec t ht as ⟨f', hf'⟩
    rw [← hf'] at f2 f3
    step with modulus_spec t as ⟨md, hm⟩
    step as ⟨y, hy⟩
    step with put_squares_spec s f' y hs f3 as ⟨s', hs'⟩
    refine ⟨⟨s'⟩, rfl, hs'.congr fun k _ => ?_⟩
    have apart (h) : ∏ u ∈ range t.val, η u ^ record k u = 1 :=
      prod_eq_one fun u hu => by rw [Flat203.Reg.record_apart ht (mem_range.1 hu) h, pow_zero]
    rw [prod_range_succ, Flat203.Reg.record_eq]
    rw [← hf, ← hf'] at apart ⊢
    dsimp only at apart f1 f2 ⊢
    split_ifs with c1 c2 c2
    · omega
    · rw [apart (.inr c1), one_mul, hy, hx', hm, pow_mul]
    · rw [apart (.inl c2), one_mul, hx']
    · rw [pow_zero, mul_one]
  · intro it v e hv
    simp only [registered.link.record_leaves_loop.body, e, bind_tc_ok, WP.spec_ok]
    exact ⟨v, rfl, hv⟩

/-- The block holds the points and weights of the slots. -/
def BlockIs (b : registered.link.Block) (P : Pub) (o : Mid Fq Fp) : Prop :=
  Pt IsF b.ring.slot.val P.n o.xs ∧ Pt IsF b.ring.coefficient.val 8 o.xu ∧ Pt IsF b.ring_weights.val 13 o.weight ∧
    Pt IsG b.digest.slot.val P.n o.ys ∧ Pt IsG b.digest.coefficient.val 8 o.yu ∧
    Pt IsG b.digit_weights.val (2 ^ (4 + P.cut.lc)) (Aggregate.Flat.eqR (4 + P.cut.lc) o.yg) ∧ b.digit_bits.val = P.cut.bd
theorem cut_cases (P : Pub) : P.cut.lc = 0 ∧ P.cut.bd = 7 ∨ P.cut.lc = 1 ∧ P.cut.bd = 4 := by
  unfold Pub.cut Aggregate.Registered.cutOf
  split_ifs <;> simp

variable {R : Type} (rn : run.Runner R) (u : R) {o : Mid Fq Fp} {l : Tape.Linked L}
theorem alike_spec {t c b} (ht : TreeIs t P) (hc : LeafIs c 14 (P.e + 12) true l) (he : Pt IsL c.generators.eta.val 14 l.eta)
    (hb : BlockIs b P o) : registered.link.alike rn u t c b ⦃ r => ∃ a, r = .Ok a ∧
      toL a.val[0]! = 1 + ext 14 (fun j => Aggregate.Registered.Rows.raise l.eta 0 9 (P.onSlots A B o j)) l.point ∧
      toL a.val[1]! = 1 + ext 14 (fun j => Aggregate.Registered.Rows.raise l.eta 9 5 (P.onSlots A B o j)) l.point ∧
      toL a.val[2]! = 1 + ext 10 (recordLeaf l.eta) l.point ⦄ := by
  have hz := sizes_of ht.2.2.2.2
  have two := two_L'
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := hb
  have hcut := cut_cases P
  have hle := Flat203.Reg.inUse_le P (by omega) hz.2.2.2.2.2.2.2.2.2
  have h14 : 2 ^ P.n ≤ 2 ^ 14 := pow_le (by omega)
  have c4 : registered.link.LOG_NODE_ENTRIES.val = 4 := by simp [registered.link.LOG_NODE_ENTRIES]
  unfold registered.link.alike registered.link.Block.shares
  step with registered_over_f_spec as ⟨v, hv⟩
  step with planes_digits_spec .Whole b.digit_bits (by omega) (by omega) as ⟨d, hd⟩
  step with block_spec ht as ⟨sh, e1, e2, e3⟩
  step with of_planes_spec fq.F.Insts.CoreMarkerCopy fq_copy v b.ring b.ring_weights (sh := sh) (by omega) (by omega) (by omega)
    b3 (e1 ▸ b1) b2 as ⟨ring, hring⟩
  step with block_spec ht as ⟨sh', e1', e2', e3'⟩
  step with of_planes_spec fp.Fp.Insts.CoreMarkerCopy fp_copy d b.digest b.digit_weights (sh := sh') (by omega) (by omega)
    (by omega) b6 (e1' ▸ b4) b5 as ⟨digest, hdigest⟩
  rw [hv, Flat203.Reg.listed_ring, e1, e2, show P.n + 4 - (P.n + 2) + 4 = 6 by omega, show P.n + 2 - 4 = P.n - 2 by omega] at hring
  rw [hd, b7, e1', e2', show P.n + 4 - (P.n + 2) + 4 = 6 by omega, show P.n + 2 - 4 = P.n - 2 by omega] at hdigest
  step with block_spec ht as ⟨sh, e1, e2, e3⟩
  step with of_block_spec (sh := sh) _ ring digest (by omega) (by omega) (by omega) (by omega) (Flat.Pt.deref hc.2.1) (by omega)
    as ⟨side, s1, s2, s3, s4, s5⟩
  rw [e1, e2, show P.n + 4 - (P.n + 2) = 2 by omega] at s1 s2
  step with record_leaves_spec c.generators he as ⟨lv, hlv⟩
  step as ⟨i, hi⟩
  refine WP.spec_bind (hc.2.1.vec_upTo i (by omega)) fun s hs => ?_
  rw [hi, c4] at hs
  step with mle_spec _ s (Flat.Pt.deref hlv) hs le_rfl (by omega) as ⟨y, hy⟩
  step as ⟨z, hz'⟩
  have hG : ∀ q ∈ placed (places .Whole) P.cut.bd, q.1 < 2 ^ 8 ∧ q.2.1 < 2 ^ (4 + P.cut.lc) := by
    rcases hcut with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exacts [places_whole, places_four]
  refine WP.spec_bind (side_sums_spec (count := inUse P) rn u side hc.1 s1 s2 ⟨by omega, by omega⟩
    (by rw [s3, e2, e3, inUse, show P.n + 2 - 4 = P.n - 2 by omega]; omega) hle (s4 ▸ hring) (s5 ▸ hdigest) ⟨by omega, by omega⟩
    (.inr ⟨by decide, hle⟩) (.inr ⟨by decide, hle⟩) Flat203.Reg.parts_ring hG) ?_
  rintro _ ⟨a, rfl, ha, hb'⟩
  simp only [branch_ok, bind_tc_ok]
  step with array_get a 0#usize (by simp) as ⟨a0, h0⟩
  step with array_get a 1#usize (by simp) as ⟨a1, h1⟩
  refine ⟨_, rfl, ?_, ?_, ?_⟩
  · show toL a0 = _
    rw [h0, Flat203.Reg.raise_ring l.eta A B P o rfl, show (14 : ℕ) = 2 + 6 + 6 from rfl, ext_leafTable 2 hle]
    exact ha.trans (by linear_combination -two)
  · show toL a1 = _
    rw [h1, Flat203.Reg.raise_digest l.eta A B P o rfl, show (14 : ℕ) = 2 + 6 + 6 from rfl, ext_leafTable 2 hle]
    have : (placed (places .Whole) P.cut.bd).Perm (listed (digitPart 108 P.cut.bd) 256) := by
      rcases hcut with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h2]
      exacts [placed_whole, placed_four]
    exact (hb'.trans (sideSum_perm this _ _ _ _)).trans (by linear_combination -two)
  · show toL z = _
    rw [hz', hy]; rfl

theorem leaf_values_spec (point : Slice e.E) (a : Array e.E 3#usize) (y : e.E) {hx : ℕ} (hp : Pt IsL point.val (hx + 16) p) :
    registered.link.leaf_values point a y ⦃ r =>
      toL r.1 = 1 + (sideAt hx (drop 6 p) 0 * toL a.val[0]! + sideAt hx (drop 6 p) 1 * toL y + sideAt hx (drop 6 p) 2 * toL a.val[2]!) ∧
      toL r.2 = 1 + sideAt hx (drop 6 p) 0 * toL a.val[1]! ⦄ := by
  unfold registered.link.leaf_values
  refine WP.spec_bind (hp.from 6#usize (by simp)) fun s hs => ?_
  step with side_weights_spec s (hx := hx) (q := drop 6 p) hs as ⟨w, hw⟩
  simp only [lift, bind_tc_ok]
  step with array_get a 0#usize (by simp) as ⟨a0, h0⟩
  step with array_get a 2#usize (by simp) as ⟨a2, h2⟩
  have h3 : Pt IsL (Array.make 3#usize [a0, y, a2]).to_slice.val 3 fun i => toL [a0, y, a2][i]! := by
    rw [to_slice_val]; exact ⟨rfl, fun _ _ => rfl⟩
  step with dot_spec w.to_slice _ (by rw [to_slice_val]; exact hw) h3 as ⟨d, hd⟩
  step as ⟨r1, e1⟩
  step with array_get w 0#usize (by simp) as ⟨w0, g0⟩
  step with array_get a 1#usize (by simp) as ⟨a1, h1⟩
  step as ⟨z, hz⟩
  step as ⟨r2, e2⟩
  refine ⟨?_, by rw [e2, hz, g0, h1]; exact congrArg (1 + · * _) (hw.2 0 (by omega))⟩
  rw [e1, hd, h0, h2]
  simp [sum_range_succ]

variable [X : Ext] {f : Flat203.Reg.Folds Fq Fp} {l : Flat203.Reg.Grown L}
theorem reg_leaves_spec [Fintype L] {t x b} (ring : Slice fq.F) (digest : Slice fp.Fp) {ws} (ht : TreeIs t P)
    (hx : RegLinkIs x P f l) (hb : BlockIs b P o) (hr : Pt IsF ring.val (P.n + 6) f.xz) (hd : Pt IsG digest.val (P.n + 6) f.yz)
    (hs : WeightsIs ws (Flat203.Reg.out P o f l.V)) :
    registered.link.check_leaves rn u t x.leaves b x.powers ring digest ws ⦃ r =>
      Decides r (l.Powered (P.rows A B (Flat203.Reg.out P o f l.V)) ∧ l.Leaved (P.rows A B (Flat203.Reg.out P o f l.V))) ⦄ := by
  have hz := sizes_of ht.2.2.2.2
  unfold registered.link.check_leaves
  refine WP.spec_bind (alike_spec rn u ht hx.leaves hx.eta hb) ?_
  rintro _ ⟨a, rfl, a0, a1, a2⟩
  step with side_one_spec rn u _ _ ring digest ht hx.powers (Flat.Pt.deref hx.leaves.2.1) hx.eta hr hd hs as ⟨r1, h1, h2⟩
  rw [paired_eq]
  cases r1 with
  | Err k =>
    simp only [bind_tc_ok, branch_err, residual_err, WP.spec_ok]
    exact fun h => h1 h.1
  | Ok y =>
    simp only [bind_tc_ok, branch_ok]
    step with leaf_values_spec _ a y (hx := P.e - 4) (p := l.point)
      (by rw [show P.e - 4 + 16 = P.e + 12 by omega]; exact Flat.Pt.deref hx.leaves.2.1) as ⟨v, w, hv, hw⟩
    step as ⟨z, hz'⟩
    refine WP.spec_mono (need_equal_spec _ _ _) fun r e => ?_
    have key : toL z = toL x.leaves.value ↔ l.Leaved (P.rows A B (Flat203.Reg.out P o f l.V)) := by
      have d1 : drop (P.e - 4 + 8) (drop 6 l.point) = drop (P.e - 4 + 14) l.point := funext fun k => congrArg l.point (by omega)
      have d2 : drop 4 (drop 6 l.point) = drop 10 l.point := funext fun k => congrArg l.point (by omega)
      rw [hz', hv, hw, a0, a1, a2, h2 y rfl, hx.leaves.2.2.1, Flat203.Reg.Grown.Leaved, Flat203.Reg.ext_first,
        Flat203.Reg.ext_second, eq_comm]
      simp only [sideAt, if_true, reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, d1, d2]
      refine Eq.congr_right ?_
      show _ = (1 + eqv 2 (drop (P.e - 4 + 14) l.point) 0 * (1 + ext 14 (fun j => Aggregate.Registered.Rows.raise l.eta 0 9
        (P.onSlots A B o j)) l.point) + eqv 2 (drop (P.e - 4 + 14) l.point) 2 * _ + eqv 2 (drop (P.e - 4 + 14) l.point) 1 * _ * _) *
        (1 + eqv 2 (drop (P.e - 4 + 14) l.point) 0 * (1 + ext 14 (fun j => Aggregate.Registered.Rows.raise l.eta 9 5
        (P.onSlots A B o j)) l.point))
      simp only [drop]
      ring
    rw [e]
    split
    · exact ⟨h1, key.1 ‹_›⟩
    · exact fun h => ‹¬ _› (key.2 h.2)

end Refine.FlatRegistered.Code
