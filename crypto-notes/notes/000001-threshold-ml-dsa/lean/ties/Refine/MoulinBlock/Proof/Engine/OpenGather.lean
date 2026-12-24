import Refine.MoulinBlock.Proof.Engine.OpenOn
/-! # src/engine/openings.rs in long sessions: digits times limbs, block of points by block -/
noncomputable section
namespace Refine.MoulinBlock.Engine.Op
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset Common
open _root_.MoulinBlock.Engine Refine.MoulinBlock.Facts Refine.MoulinUnaided Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
open engine.long.openings

/-- The products of the digits and limbs of one pair, by claim, map and limb. -/
def prods (d m : ℕ → ℤ) (n : ℕ) : ℤ :=
  nega 16384 (fun i => d (16384 * (n / 16384 / 16) + i)) (fun i => m (16384 * (n / 16384 % 16) + i)) (n % 16384)
theorem transform_prods (acc : ℕ → ℤ) (w : ℕ) (d m : ℕ → ℕ → ℤ) (e : ℕ) {j : ℕ} (hj : j < 16384) :
    transform 0 14 1 (fun n => acc n + ∑ t ∈ range w, prods (d t) (m t) n) (16384 * e + j) = transform 0 14 1 acc (16384 * e + j) +
      ∑ t ∈ range w, transform 0 14 1 (d t) (16384 * (e / 16) + j) * transform 0 14 1 (m t) (16384 * (e % 16) + j) := by
  have one (x : ℕ → ℤ) (r : ℕ) := transform_one (c := 0) (e := 14) (r := r) (j := j) hj x
  simp only [show 2 ^ 14 = 16384 from rfl] at one
  simp only [one, Int.cast_add, Int.cast_sum]
  rw [at'_add, at'_sum]
  refine congrArg _ (sum_congr rfl fun t _ => ?_)
  rw [show (16384 : ℕ) = 2 ^ 14 from rfl, at'_mul le_rfl]
  refine at'_congr (fun i hi => ?_) _
  show ((prods (d t) (m t) (16384 * e + i) : ℤ) : ZMod (aux 0)) = _
  rw [prods, (at_row (n := 16384) hi).1, (at_row (n := 16384) hi).2]; rfl
variable [X : Ext]
theorem load_spec {into : Slice (Array U64 8#usize)} {l : Slice ring.evals.Evals} {w r b' : ℕ} {x} (hl : Waiting l.val w r x) (hw : w ≤ 8)
    (hr : r ≤ 24) (h : Loaded into.val w r b' x fun _ _ => False) {b : Usize} (hb : b.val < 512) :
    load into l b ⦃ s => Loaded s.val w r b x fun _ _ => True ⦄ :=
  load_same ▸ MoulinUnaided.Engine.Op.load_spec hl hw hr h hb
theorem open_sum {x y : Slice (Array U64 8#usize)} {i : Usize} (hx : i.val < x.val.length) (hy : i.val < y.val.length)
    (lo : ∀ t < 8, (x.val[i.val]!.val[t]!).val < aux 0 ∧ (y.val[i.val]!.val[t]!).val < aux 0) :
    Totals.gather_loop0_loop0_loop0_loop0 ⟨0#usize, GROUP⟩ x y i 0#u128 ⦃ s => s.val < 2 ^ 65 * aux 0 ∧
      s.val = ∑ t ∈ range 8, (x.val[i.val]!.val[t]!).val * (y.val[i.val]!.val[t]!).val ⦄ := by
  rw [show Totals.gather_loop0_loop0_loop0_loop0 ⟨0#usize, GROUP⟩ = engine.openings.Totals.gather_loop0_loop0_loop0_loop0
    ⟨0#usize, engine.openings.GROUP⟩ by with_unfolding_all rfl]
  exact MoulinUnaided.Engine.Op.open_sum hx hy lo
/-- The words of the sums hold new at the places that meet q, and old at the others. -/
def Midway (s : ring.evals.Sums) (old new : ℕ → ℤ) (q : ℕ → Prop) : Prop :=
  s.degree.val = 2 ^ 14 ∧ s.len.val = 16384 * 384 ∧ s.primes.val = 1 ∧ s.values.val.length = 16384 * 384 ∧ ∀ n < 16384 * 384,
    (s.values.val[n]!).val < aux 0 ∧ ((s.values.val[n]!).val : ZMod (aux 0)) * 2 ^ 64 = transform 0 14 1 (if q n then new else old) n
omit X in
theorem Midway.congr {s old new} {q q' : ℕ → Prop} (h : Midway s old new q) (e : ∀ n < 16384 * 384, q n ↔ q' n) : Midway s old new q' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, fun n hn => by rw [← if_congr (e n hn) rfl rfl]; exact h.2.2.2.2 n hn⟩
theorem maps_row (s : ring.evals.Sums) (hl : s.len.val = 16384 * 384) (hv : s.values.val.length = 16384 * 384) :
    ring.evals.Sums.row_mut s 0#usize ⦃ r => r.1.val = s.values.val ∧ ∀ l : Slice U64, l.val.length = 16384 * 384 →
      (r.2 l).values.val = l.val ∧ (r.2 l).degree = s.degree ∧ (r.2 l).len = s.len ∧ (r.2 l).primes = s.primes ⦄ := by
  unfold ring.evals.Sums.row_mut
  simp only [bind_tc_ok, deref_mut_eq]
  refine spec_bind (mul_is (n := 0) rfl (by decide)) fun a ha => spec_bind (add_is (n := 1) rfl (by decide)) fun c hc => ?_
  refine spec_bind (mul_is (n := 16384 * 384) (by rw [hc, hl]) (by decide)) fun b hb => ?_
  refine spec_bind (Pₘ := fun r => r.1.val = s.values.val ∧ ∀ l : Slice U64, l.val.length = 16384 * 384 → (r.2 l).val = l.val) ?_
    fun ⟨_, _⟩ h => (spec_ok _).2 ⟨h.1, fun l e => ⟨h.2 l e, rfl, rfl, rfl⟩⟩
  refine spec_bind (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a, b⟩ s.values.slice (by scalar_tac) (hb.trans hv.symm).le)
    fun ⟨u, back⟩ ⟨h1, _, h3⟩ => (spec_ok _).2 ⟨?_, fun l e => ?_⟩
  · rw [show u.val = _ from h1, List.slice, ha, hb, List.drop_zero]; exact List.take_of_length_le hv.le
  · show (back l).val = _
    rw [h3, Slice.setSlice!_val, List.setSlice!, ha, show s.values.slice.val = s.values.val from rfl, e, hv, List.take_zero, List.nil_append,
      Nat.sub_zero, min_self, List.take_of_length_le e.le, zero_add, List.drop_of_length_le hv.le, List.append_nil]
theorem gather_block {s old} {w b : ℕ} {d m : ℕ → ℕ → ℤ} {di li : alloc.vec.Vec (Array U64 8#usize)} (hw : w ≤ 8)
    (hd : Loaded di.val w 24 b d fun _ _ => True) (hm : Loaded li.val w 16 b m fun _ _ => True) {bl n : Usize} (hb : bl.val = b) (b5 : b < 512)
    (hn : n.val = 384) (h : Midway s old (fun n => old n + ∑ t ∈ range w, prods (d t) (m t) n) fun n => n % 16384 < 32 * b) :
    Totals.gather_loop0_loop0 ⟨0#usize, n⟩ s di li bl ⦃ s =>
      Midway s old (fun n => old n + ∑ t ∈ range w, prods (d t) (m t) n) fun n => n % 16384 < 32 * (b + 1) ⦄ := by
  unfold Totals.gather_loop0_loop0
  refine index_loop _ (fun e s => Midway s old (fun n => old n + ∑ t ∈ range w, prods (d t) (m t) n)
    fun n => n % 16384 < 32 * b ∨ n % 16384 < 32 * (b + 1) ∧ n / 16384 < e) _ _ _ _ (by simp) (h.congr (by simp)) ?_ ?_
  · intro e it it' s he ex h
    simp only [Totals.gather_loop0_loop0.body, ex, bind_tc_ok]
    refine spec_bind (mul_is (n := 16) (by rw [limbs_val]; rfl) (by decide)) fun a ha => spec_bind (div_is ha (by decide)) fun c hc => ?_
    refine spec_bind (mul_is (n := 16) (by rw [limbs_val]; rfl) (by decide)) fun a' ha' => spec_bind (rem_is ha' (by decide)) fun k hk => ?_
    refine spec_bind (mul_is (n := 16384 * e) (by rw [n_val]) (by omega)) fun o1 h1 => ?_
    refine spec_bind (mul_is (n := 32 * b) (by rw [points_val, hb]) (by omega)) fun o2 h2 => ?_
    refine spec_bind (add_is (n := 16384 * e + 32 * b) (by rw [h1, h2]) (by omega)) fun o ho => ?_
    refine spec_bind (mul_is (n := 32 * c) (by rw [points_val]) (by omega)) fun x1 e1 => spec_bind (add_is (n := c + 1) rfl (by omega)) fun x2 e2 => ?_
    refine spec_bind (mul_is (n := 32 * (c + 1)) (by rw [points_val, e2]) (by omega)) fun x3 e3 => ?_
    refine spec_bind (At.part di.slice (by omega) (by have := hd.1; change _ ≤ di.val.length; omega)) fun x hx => ?_
    refine spec_bind (mul_is (n := 32 * k) (by rw [points_val]) (by omega)) fun y1 f1 => spec_bind (add_is (n := k + 1) rfl (by omega)) fun y2 f2 => ?_
    refine spec_bind (mul_is (n := 32 * (k + 1)) (by rw [points_val, f2]) (by omega)) fun y3 f3 => ?_
    refine spec_bind (At.part li.slice (by omega) (by have := hm.1; change _ ≤ li.val.length; omega)) fun y hy => ?_
    refine spec_bind (maps_row s h.2.1 h.2.2.2.1) fun ⟨row, back⟩ ⟨r1, r2⟩ => ?_
    dsimp only at r1 r2
    refine spec_bind (add_is (n := o + 32) (by rw [points_val]) (by omega)) fun o' ho' => ?_
    refine spec_bind (part_mut row ho' (by rw [r1, h.2.2.2.1]; omega)) fun ⟨out, back'⟩ ⟨p1, p2, p3⟩ => ?_
    dsimp only at p1 p2 p3
    let P (n : ℕ) (v : U64) : Prop := v.val < aux 0 ∧ (v.val : ZMod (aux 0)) * 2 ^ 64 =
      transform 0 14 1 (fun n => old n + ∑ t ∈ range w, prods (d t) (m t) n) n
    refine spec_bind (Pₘ := fun r => r.val.length = 32 ∧ ∀ i < 32, P (o + i) r.val[i]!) ?_ fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    · unfold Totals.gather_loop0_loop0_loop0
      refine cells (fun s : Slice U64 => s.val) (fun _ => True) (fun i => P (o + i)) _ _ _ _ trivial
        (fun i it it' u hi ex _ hl hu => ?_) (by rw [points_val, p1]) fun it it' u ex _ hp => ?_
      · rw [points_val] at hi
        have xi (t : ℕ) (ht : t < 8) := hd.2 (x1 + i) (by omega) t ht
        have yi (t : ℕ) (ht : t < 8) := hm.2 (y1 + i) (by omega) t ht
        have a0 := aux_range 0
        simp only [Totals.gather_loop0_loop0_loop0.body, ex, bind_tc_ok]
        refine spec_bind (open_sum (by omega) (by omega) fun t ht => ?_) fun z hz => aux_bind (c := 0#usize) (by decide) fun T hT => ?_
        · rw [hx.2.1 i (by omega), hy.2.1 i (by omega)]
          by_cases c : t < w
          · exact ⟨((xi t ht).2 c trivial).1, ((yi t ht).2 c trivial).1⟩
          · exact ⟨((xi t ht).1 (by omega)).trans_lt (by omega), ((yi t ht).1 (by omega)).trans_lt (by omega)⟩
        refine spec_bind (At.slice u (by omega)) fun v hv => aux_bind (c := 0#usize) (by decide) fun T' hT' => ?_
        have hT : NttIs T (aux 0) (auxRoot 0) := hT
        have hT' : NttIs T' (aux 0) (auxRoot 0) := hT'
        have was := h.2.2.2.2 (o + i) (by omega)
        rw [if_neg (by omega), ← r1, ← p2 i hi, ← hu, ← hv] at was
        refine spec_bind (reduce_spec hT' z hz.1) fun r hr => spec_bind (ntt_add hT v r was.1 hr.1) fun v' hv' => ?_
        refine spec_bind (At.slice_set u (by omega) v') fun u' hu' => (spec_ok _).2 ⟨_, v', rfl, trivial, hu', hv'.1, ?_⟩
        rw [hv'.2, add_mul, was.2, hr.2, hz.2, ho, add_assoc,
          transform_prods _ _ _ _ _ (by omega), hx.2.1 i (by omega), hy.2.1 i (by omega), Nat.cast_sum,
          ← sum_subset (range_subset_range.2 hw) fun t ht c => by
            rw [show di.slice.val = di.val from rfl, (xi t (mem_range.1 ht)).1 (by simpa using c)]; simp]
        refine congrArg _ (sum_congr rfl fun t ht => ?_)
        have ht := mem_range.1 ht
        rw [Nat.cast_mul, show di.slice.val = di.val from rfl, show li.slice.val = li.val from rfl, ((xi t (by omega)).2 ht trivial).2,
          ((yi t (by omega)).2 ht trivial).2, show (x1.val + i.val) / 32 = e.val / 16 by omega, show (y1.val + i.val) / 32 = e.val % 16 by omega,
          show (x1.val + i.val) % 32 = i by omega, show (y1.val + i.val) % 32 = i by omega]
      · simp only [Totals.gather_loop0_loop0_loop0.body, ex, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, hp.1.trans p1, fun i hi => hp.2.1 i (Nat.zero_le _) (by rw [points_val]; omega)⟩
    · have p := p3 r P hr.1 hr.2
      have len := p.1.trans (r1 ▸ h.2.2.2.1)
      obtain ⟨q1, q2, q3, q4⟩ := r2 _ len
      refine ⟨q2 ▸ h.1, q3 ▸ h.2.1, q4 ▸ h.2.2.1, q1 ▸ len, fun n hn => ?_⟩
      rw [q1]
      by_cases c : o.val ≤ n ∧ n < o.val + 32
      · rw [if_pos (by omega)]; exact p.2.1 n c.1 c.2
      · have was := h.2.2.2.2 n hn
        rw [p.2.2 n (by omega), r1]
        by_cases q : n % 16384 < 32 * b ∨ n % 16384 < 32 * (b + 1) ∧ n / 16384 < e
        · rw [if_pos q] at was; rwa [if_pos (by omega)]
        · rw [if_neg q] at was; rwa [if_neg (by omega)]
  · intro it it' s e h
    simp only [Totals.gather_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h.congr fun n _ => by omega⟩
theorem gather_spec {T : Totals} {w : ℕ} {d m : ℕ → ℕ → ℤ} {acc} (hw : w ≤ 8) (hd : Waiting T.digits.val w 24 d)
    (hm : Waiting T.limbs.val w 16 m) (hs : SumsAre T.maps 14 1 (16384 * 384) acc) : Totals.gather T ⦃ r =>
      r = { T with digits := alloc.vec.Vec.new _, limbs := alloc.vec.Vec.new _, maps := r.maps } ∧
      SumsAre r.maps 14 1 (16384 * 384) fun n => acc n + ∑ t ∈ range w, prods (d t) (m t) n ⦄ := by
  have zeros (r : ℕ) (x) {n : Usize} (hn : n.val = 32 * r) : alloc.vec.from_elem (core.clone.CloneArray 8#usize core.clone.CloneU64)
      (Array.repeat 8#usize 0#u64) n ⦃ v => Loaded v.val w r 0 x fun _ _ => False ⦄ := by
    refine spec_mono (alloc.vec.from_elem_spec _ _ _ ?_) fun v hv => ⟨by rw [hv.1, List.length_replicate, hn], fun j hj t ht => ⟨fun _ => ?_, by simp⟩⟩
    · obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU64 (Array.repeat 8#usize 0#u64) fun _ _ => rfl)
      exact e
    · rw [hv.1, getElem!_pos _ j (by simpa [hn] using hj), List.getElem_replicate]
      interval_cases t <;> rfl
  unfold Totals.gather
  refine spec_bind openings_val fun a ha => spec_bind (mul_is (n := 32 * 24) (by rw [ha, points_val]) (by decide)) fun a' ha' => ?_
  refine spec_bind (zeros 24 d ha') fun di hdi => spec_bind (mul_is (n := 16) (by rw [limbs_val]; rfl) (by decide)) fun b hb => ?_
  refine spec_bind (mul_is (n := 32 * 16) (by rw [hb, points_val]) (by decide)) fun b' hb' => spec_bind (zeros 16 m hb') fun li hli => ?_
  refine spec_bind (div_is points_val (by decide)) fun c hc => ?_
  replace hc : c.val = 512 := by rw [hc, n_val]
  refine spec_bind (Pₘ := fun r => r = { T with maps := r.maps } ∧
    Midway r.maps acc (fun n => acc n + ∑ t ∈ range w, prods (d t) (m t) n) fun n => n % 16384 < 32 * 512) ?_ ?_
  · unfold Totals.gather_loop0
    refine index_loop _ (fun b (x : Totals × alloc.vec.Vec _ × alloc.vec.Vec _) => x.1 = { T with maps := x.1.maps } ∧
      Midway x.1.maps acc (fun n => acc n + ∑ t ∈ range w, prods (d t) (m t) n) (fun n => n % 16384 < 32 * b) ∧
      Loaded x.2.1.val w 24 0 d (fun _ _ => False) ∧ Loaded x.2.2.val w 16 0 m fun _ _ => False) _ _ _ _ (by simp)
      ⟨rfl, ⟨hs.degree, hs.len, hs.primes, hs.length.trans (one_mul _), fun n hn => by simpa using hs.holds 0 (by decide) n hn⟩, hdi, hli⟩ ?_ ?_
    · rintro b it it' ⟨S, di, li⟩ hb e ⟨h1, h2, h3, h4⟩
      dsimp only at h1 h2 h3 h4
      have b5 : b.val < 512 := hc ▸ hb
      simp only [Totals.gather_loop0.body, e, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut]
      refine spec_bind (load_spec (l := S.digits.deref) (by rw [h1]; simpa using hd) hw le_rfl h3 b5) fun u hu => ?_
      refine spec_bind (load_spec (l := S.limbs.deref) (by rw [h1]; simpa using hm) hw (by decide) h4 b5) fun v hv => ?_
      refine spec_bind openings_val fun a ha => spec_bind (mul_is (n := 48) (by rw [ha]; rfl) (by decide)) fun a1 h1' => ?_
      refine spec_bind (mul_is (n := 384) (by rw [h1', limbs_val]) (by decide)) fun a2 h2' => ?_
      refine spec_bind (gather_block (di := ⟨u⟩) (li := ⟨v⟩) hw hu hv rfl b5 h2' h2) fun s hs' =>
        (spec_ok _).2 ⟨_, rfl, by rw [h1], hs', hu.mono (by simp), hv.mono (by simp)⟩
    · rintro it it' ⟨S, di, li⟩ e ⟨h1, h2, -⟩
      simp only [Totals.gather_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h1, hc ▸ h2⟩
  · rintro r ⟨h1, h2, h3, h4, h5, h6⟩
    refine (spec_ok _).2 ⟨by rw [h1], h2, h3, h4, hs.shape, h5.trans (one_mul _).symm, fun c hc n hn => ?_⟩
    obtain rfl : c = 0 := by omega
    simpa [if_pos (show n % 16384 < 32 * 512 by omega)] using h6 n hn
end Refine.MoulinBlock.Engine.Op
