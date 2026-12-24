import Refine.SeedEngine.Proof.Numbers.WideRead
/-! # All seeds on one run of blocks, with sums of eight bytes -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Num
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Draw
open seed_engine.program hiding Ring Unit Numbers
open Common (Bytes)
open Refine.Mldsa (read)

variable {u : program.Unit} {own : Bool} {n m room : ℕ} {Z : ℕ → ℕ → ℕ} {x : draw.numbers.Wide} {k : keys.Keys} {G : Region} {L : Layout}

theorem group_sum {first len : ℕ} {cell wt z y : ℕ → ℕ} (hw : ∀ h < 8, wt h = if first + h < len then y (first + h) else 0)
    (hz : ∀ h < min 8 (len - first), cell h = z (first + h)) :
    ∑ h ∈ Finset.range 8, cell h * wt h = ∑ h ∈ Finset.range (min 8 (len - first)), z (first + h) * y (first + h) := by
  rw [← Finset.sum_subset (Finset.range_subset_range.2 (min_le_left 8 (len - first))) fun h h8 hn => by
    rw [hw h (Finset.mem_range.1 h8), if_neg (by simp only [Finset.mem_range] at h8 hn; omega), Nat.mul_zero]]
  exact Finset.sum_congr rfl fun h hh => by
    have := Finset.mem_range.1 hh
    rw [hw h (by omega), if_pos (by omega), hz h this]
theorem set_plane' {α : Type} [Inhabited α] {l r : List α} {w d : ℕ} (hl : d * w + w ≤ l.length) (hr : r.length = w) (e t : ℕ) (ht : t < w) :
    (l.setSlice! (d * w) r)[e * w + t]! = if e = d then r[t]! else l[e * w + t]! := by
  split
  · subst e
    rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), Nat.add_sub_cancel_left]
  · rcases Nat.lt_or_gt_of_ne ‹_› with c | c
    · have := plane_le (n := w) c
      rw [List.getElem!_setSlice!_prefix _ _ _ _ (by omega)]
    · have := plane_le (n := w) c
      rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega)]
/-- The coordinates of the weight of the held set number j in slot number s. -/
def yOf (k : keys.Keys) (G : Region) (L : Layout) (s j c : ℕ) : ℕ := wordG k L.slots[s]! (heldOf k G)[j]! c
def Weighed (k : keys.Keys) (L : Layout) (w : List draw.numbers.Weights) : Prop := w.length = L.slots.length ∧ ∀ i < w.length, WeighsG k L.slots[i]! w[i]!

theorem wide_weigh (W : Words64) (hk : Keyed k) (hL : L.Ok k G) (M : Usize) (hM : M.val ≤ 8) (h : WideShape u own L.slots.length M.val room x) (h32 : 32 ∣ room)
    (hr : room < 2 ^ 20) (weights : Slice draw.numbers.Weights) (hw : Weighed k L weights.val) (s : draw.numbers.Seeds)
    (hh : nats s.held.val = heldOf k G) (hf : s.first.val ≤ (heldOf k G).length) (sets : Slice U32) (e : sets.val = k.sets.val) (cnt : Usize)
    (hc : cnt.val ≤ room) (c1 : Celled cnt.val s.first.val (min 8 ((heldOf k G).length - s.first.val)) Z x.split.val)
    (hp : Ringed L.slots.length M.val room cnt.val s.first.val (yOf k G L) Z x.sums.val) :
    draw.numbers.Wide.weigh M x weights s sets cnt ⦃ x' weights' => WideShape u own L.slots.length M.val room x' ∧ Weighed k L weights'.val ∧
      Ringed L.slots.length M.val room cnt.val (s.first.val + min 8 ((heldOf k G).length - s.first.val)) (yOf k G L) Z x'.sums.val ∧
      x'.totals = x.totals ∧ x'.ups = x.ups ⦄ := by
  have um := umax W
  have side := side_val
  have few := hL.few
  have lh : s.held.val.length = (heldOf k G).length := by rw [← hh, nats_length]
  unfold draw.numbers.Wide.weigh
  step as ⟨cells, hcells⟩
  rw [side, h.lanes] at hcells
  have : M.val * cells.val ≤ 8 * cells.val := Nat.mul_le_mul_right _ hM
  step as ⟨len, hlen⟩
  rw [hcells] at hlen
  refine spec_bind (Pₘ := fun z : alloc.vec.Vec draw.kernels.Total × Slice draw.numbers.Weights => z.1.val.length = x.sums.val.length ∧
    Weighed k L z.2.val ∧ Ringed L.slots.length M.val room cnt.val (s.first.val + min 8 ((heldOf k G).length - s.first.val)) (yOf k G L) Z z.1.val) ?_
    fun ⟨v, ws⟩ ⟨l, a, b⟩ => (spec_ok _).2 ⟨{ h with sums := l.trans h.sums }, a, b, rfl, rfl⟩
  unfold draw.numbers.Wide.weigh_loop
  refine index_loop _ (fun j (z : alloc.vec.Vec draw.kernels.Total × Slice draw.numbers.Weights) => z.1.val.length = x.sums.val.length ∧
    Weighed k L z.2.val ∧ ∀ s' < L.slots.length, ∀ c < M.val, ∀ i < cnt.val,
      totalAt z.1.val[s' * (M.val * (room / 16)) + (M.val * (i / 16) + c)]! (i % 16) ≡ ∑ j ∈ Finset.range (s.first.val +
        if s' < j then min 8 ((heldOf k G).length - s.first.val) else 0), Z j i * yOf k G L s' j c [MOD 2 ^ 48]) _ _ _ _ (by simp)
    ⟨rfl, hw, fun s' hs' c hc' i hi => by rw [if_neg (by simp), Nat.add_zero]; exact hp s' hs' c hc' i hi⟩ ?_ ?_
  · rintro j it it' ⟨v, ws⟩ hj ee ⟨l, a, p⟩
    dsimp only at l a p
    have hj : j.val < L.slots.length := by rw [← hw.1]; simpa using hj
    have lw := a.1
    have ls := h.sums
    rw [← hlen] at ls p ⊢
    have le := plane_le (n := len.val) hj
    have big := v.property
    simp only [draw.numbers.Wide.weigh_loop.body, ee, bind_tc_ok]
    step as ⟨wt, back, hwt, hback⟩
    rw [← getElem!_pos ws.val j.val (by omega)] at hwt
    refine spec_bind (group_spec W hk (hL.slots L.slots[j.val]! (by rw [getElem!_pos L.slots _ hj]; exact List.getElem_mem hj)) wt
      (hwt ▸ a.2 _ (by omega)) sets e s.held.deref (fun i hi => ?_) s.first (by rw [deref_val]; omega)) ?_
    · rw [deref_val, hh] at hi
      exact List.mem_range.1 (List.mem_filter.1 hi).1
    rintro ⟨out, wt'⟩ ⟨g1, g2⟩
    simp only [uncurry_apply_pair]
    rw [deref_val, hh, lh] at g2
    step as ⟨i0, h0⟩
    step as ⟨i1, h1⟩
    have : i1.val * len.val = j.val * len.val + len.val := by rw [h1, Nat.succ_mul]
    step as ⟨i2, h2⟩
    step with alloc.vec.Vec.index_mut_Range_spec v ⟨i0, i2⟩ (show i0.val ≤ i2.val by omega) (show i2.val ≤ v.val.length by omega) as ⟨y, back1, y1, y2, y3⟩
    have y2 : y.val.length = len.val := by have : y.val.length = i2.val - i0.val := y2; omega
    have lc := h.split.1
    rw [if_neg (by omega)] at lc
    have bl : 2 * ((cnt.val + 31) / 32) ≤ room / 16 := by omega
    refine spec_bind ((wideSums_holds.2.2.2 x.split.deref cnt).2 M y out hM (by rw [deref_val]; omega)
      (by rw [y2, hlen]; exact Nat.mul_le_mul_left _ bl) fun b hb g hg => by rw [deref_val]; exact h.split.2 b (by omega) g hg) fun r ⟨r1, r2, _⟩ => ?_
    have e1 : (back1 r).val = v.val.setSlice! (j.val * len.val) r.val := by rw [y3, ← h0]; exact Slice.setSlice!_val _ _ _
    refine (spec_ok _).2 ⟨_, rfl, by rw [e1, List.length_setSlice!, l], ⟨by simp [hback, lw], fun i hi => ?_⟩, fun s' hs' c hc' i hi => ?_⟩
    · dsimp only at hi ⊢
      rw [hback, Slice.set_val_eq, table_set _ _ _ _ (by omega)]
      split
      · subst i; exact g1
      · exact a.2 i (by simpa [hback] using hi)
    · have bk := block_lt (m := M.val) (show 16 ∣ room by omega) hc' (hi.trans_le hc)
      rw [← hlen] at bk
      dsimp only
      rw [e1, set_plane' (by omega) (by omega) s' _ bk]
      by_cases q : s' = j.val
      · subst q
        have old := p _ hj c hc' i hi
        rw [if_neg (by omega), Nat.add_zero] at old
        have new := r2 (i / 16) (by omega) c hc' (i % 16) (by omega)
        rw [y1, List.getElem!_slice _ _ _ _ (by omega), h0, deref_val, group_sum (y := fun j' => yOf k G L j.val j' c) (z := fun j' => Z j' i)
          (fun g hg => g2 g hg c (by omega)) fun g hg => c1 (List.ne_nil_of_length_pos (by omega)) g hg i hi] at new
        rw [if_pos rfl, if_pos (by omega), Finset.sum_range_add]
        exact new.trans (old.add_right _)
      · rw [if_neg q, show (if s' < j.val + 1 then _ else 0) = _ from if_congr (show _ ↔ s' < j.val by omega) rfl rfl]
        exact p s' hs' c hc' i hi
  · rintro it it' ⟨v, ws⟩ ee ⟨l, a, p⟩
    simp only [draw.numbers.Wide.weigh_loop.body, ee, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, l, a, fun s' hs' c hc' i hi => ?_⟩
    have := p s' hs' c hc' i hi
    rwa [if_pos (by rw [← hw.1] at hs'; simpa using hs')] at this

theorem wide_run (W : Words64) [X : Ext] {aes} (A : Aes X aes) (streams : Slice (Array U8 64#usize)) (C : Scene k streams.val G) (hL : L.Ok k G)
    (hu : WideUnit G.unit) (M : Usize) (hM : M.val ≤ 8) (h : WideShape G.unit own L.slots.length M.val room x) (h32 : 32 ∣ room) (hr' : room < 2 ^ 20)
    (t : draw.numbers.Task) (h1 : Tabled k G L t.seeds t.weights.val) (reader : long.Reader) (hr : Reads reader k.terms.long) (a nb : Usize) {b : ℕ}
    (ha : a.val = G.start.val + b) (hb : b + nb.val < 2 ^ 40) (hc : 16 / unitSize G.unit * nb.val ≤ room) :
    draw.numbers.Task.wide_run M t x k streams reader (a, nb) ⦃ t' x' reader' => Reads reader' k.terms.long ∧
      Tabled k G L t'.seeds t'.weights.val ∧ t'.wires = t.wires ∧ WideShape G.unit own L.slots.length M.val room x' ∧
      (∃ c, Primed G.unit own room (16 / unitSize G.unit * nb.val) (heldOf k G).length c (wOf k G)
        (pOf aes k streams.val G (16 / unitSize G.unit * b)) x'.totals.val x'.ups.val) ∧
      Ringed L.slots.length M.val room (16 / unitSize G.unit * nb.val) (heldOf k G).length (yOf k G L)
        (zOf aes k streams.val G (16 / unitSize G.unit * b)) x'.sums.val ⦄ := by
  have um := umax W
  have size := hu.size
  have hsz := h.size
  have group := group_eight
  have most := (held_le k G).trans (sets_most C.fit)
  have lh : t.seeds.held.val.length = (heldOf k G).length := by rw [← h1.held, nats_length]
  unfold draw.numbers.Task.wide_run
  have : x.x.size.val ≠ 0 := by omega
  step as ⟨each, he⟩
  have he : each.val = 16 / unitSize G.unit := by rw [he, hsz]
  rw [← he] at hc
  step as ⟨cnt, hcnt⟩
  rw [he] at hc hcnt
  refine spec_bind (wide_clear (w := wOf k G) (Y := pOf aes k streams.val G (16 / unitSize G.unit * b))
    (Z := zOf aes k streams.val G (16 / unitSize G.unit * b)) h (by omega) hc (yOf k G L)) fun x0 ⟨s0, p0, q0⟩ => ?_
  step as ⟨groups, hg⟩
  have hg : groups.val = ((heldOf k G).length + 7) / 8 := by rw [hg, group]; simp [lh]
  refine spec_bind (Pₘ := fun z : Usize × alloc.vec.Vec draw.numbers.Weights × draw.numbers.Wide × long.Reader => Reads z.2.2.2 k.terms.long ∧
      Weighed k L z.2.1.val ∧ WideShape G.unit own L.slots.length M.val room z.2.2.1 ∧
      (∃ c, Primed G.unit own room (16 / unitSize G.unit * nb.val) (heldOf k G).length c (wOf k G)
        (pOf aes k streams.val G (16 / unitSize G.unit * b)) z.2.2.1.totals.val z.2.2.1.ups.val) ∧
      Ringed L.slots.length M.val room (16 / unitSize G.unit * nb.val) (heldOf k G).length (yOf k G L)
        (zOf aes k streams.val G (16 / unitSize G.unit * b)) z.2.2.1.sums.val) ?_
    fun ⟨i, ws, y, rd⟩ ⟨r1, w1, s1, p1, q1⟩ => (spec_ok _).2 ⟨r1, ⟨h1.held, h1.primes, w1⟩, rfl, s1, p1, q1⟩
  unfold draw.numbers.Task.wide_run_loop
  refine index_loop _ (fun j (z : Usize × alloc.vec.Vec draw.numbers.Weights × draw.numbers.Wide × long.Reader) => Reads z.2.2.2 k.terms.long ∧
      Weighed k L z.2.1.val ∧ WideShape G.unit own L.slots.length M.val room z.2.2.1 ∧
      Primed G.unit own room (16 / unitSize G.unit * nb.val) (min (8 * j) (heldOf k G).length) (8 * j % 2 ^ 14) (wOf k G)
        (pOf aes k streams.val G (16 / unitSize G.unit * b)) z.2.2.1.totals.val z.2.2.1.ups.val ∧
      Ringed L.slots.length M.val room (16 / unitSize G.unit * nb.val) (min (8 * j) (heldOf k G).length) (yOf k G L)
        (zOf aes k streams.val G (16 / unitSize G.unit * b)) z.2.2.1.sums.val) _ _ _ _ (by simp)
    ⟨hr, h1.weights, s0, by simpa using p0, by simpa using q0⟩ ?_ ?_
  · rintro j it it' ⟨i, ws, y, rd⟩ hj e ⟨r1, w1, s1, p1, q1⟩
    dsimp only at r1 w1 s1 p1 q1
    simp only [draw.numbers.Task.wide_run_loop.body, e, bind_tc_ok]
    have : draw.kernels.GROUP.val * j.val ≤ Usize.max := by rw [group]; omega
    step as ⟨first, hf⟩
    rw [group] at hf
    rw [min_eq_left (by omega), ← hf] at p1 q1
    refine spec_bind (wide_read W A streams C hu (fun z => by rw [hL.prime z]; rfl) s1 (by omega) hr' ⟨t.seeds.held, t.seeds.primes, first⟩
      h1.held h1.primes (show first.val ≤ _ by omega) rd r1 a nb ha hb hc (by omega) p1) ?_
    rintro ⟨y1, rd1⟩ ⟨r2, s2, e2, p2, c2⟩
    simp only [uncurry_apply_pair]
    step as ⟨first', hf'⟩
    rw [group, ← hf] at hf'
    dsimp only at p2 c2
    rw [← hcnt, ← hf'] at p2
    refine spec_bind (wide_lower W s2 first' cnt (by omega) (by omega) (by omega) p2) fun y2 ⟨s3, p3, e3, e4⟩ => ?_
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (wide_weigh W C.fit hL M hM s3 h32 hr' ws.slice w1 ⟨t.seeds.held, t.seeds.primes, first⟩ h1.held (show first.val ≤ _ by omega)
      k.sets.deref (deref_val _) cnt (by omega) (by rw [hcnt, e4]; exact c2) (by rw [hcnt, e3, e2]; exact q1)) ?_
    rintro ⟨y3, ws'⟩ ⟨s4, w2, q2, e5, e6⟩
    have nx : first.val + min 8 ((heldOf k G).length - first.val) = min (8 * (j.val + 1)) (heldOf k G).length := by omega
    refine (spec_ok _).2 ⟨_, rfl, r2, w2, s4, ?_, ?_⟩
    · dsimp only at p3 ⊢
      rw [e5, e6, ← nx, ← hcnt, show 8 * (j.val + 1) = first'.val + 8 by omega, ← hf']; exact p3
    · dsimp only at q2 ⊢
      rw [← nx, ← hcnt]; exact q2
  · rintro it it' ⟨i, ws, y, rd⟩ e ⟨r1, w1, s1, p1, q1⟩
    simp only [draw.numbers.Task.wide_run_loop.body, e, bind_tc_ok]
    rw [min_eq_right (by omega)] at p1 q1
    exact (spec_ok _).2 ⟨_, rfl, r1, w1, s1, ⟨_, p1⟩, q1⟩

end Refine.SeedEngine.Batch.Proof.Num
