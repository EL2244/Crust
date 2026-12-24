import Refine.SeedEngineFirm.Proof.Vectors.TermLay
import Refine.SeedEngineFirm.Proof.Vectors.Factors
/-! # Terms on bits -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Vectors
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset (range Ico)
open Refine.SeedEngine.Batch.Check (upto)
variable {P : Plan} {s : store.Store} {x : Mem} {l : Load} {most : ℕ}

/-- The lanes of slot a, where place p has the lanes f p. -/
def slotOf {R : Type} (f : ℕ → List R) (S : List (ℕ × ℕ × ℕ)) (a : ℕ) : List R := (S.filter (·.2.1 = a)).flatMap fun e => f e.1
/-- A loop that takes the places of slot a in turn. -/
theorem slot_loop {σ R : Type} (f : ℕ → List R) (steps : Slice (Usize × Usize × Usize)) (hB : IsBundle P l (triples steps.val) most) (a : ℕ)
    (body : Span × σ → Result (ControlFlow (Span × σ) σ)) (I : List R → σ → Prop) (s0 : σ) (h0 : I [] s0)
    (hs : ∀ (i p t o : Usize) it it' st L, nextOf it = ok (some i, it') → steps.index_usize i = ok (p, t, o) → I L st →
      (p.val, t.val, o.val) ∈ triples steps.val → (t.val = a → L.length = o.val) → body (it, st) ⦃ r => ∃ st', r = .cont (it', st') ∧
        (t.val = a → I (L ++ f p.val) st' ∧ (f p.val).length = (step P p.val).count.val) ∧ (t.val ≠ a → I L st') ⦄)
    (hd : ∀ it it' st, nextOf it = ok (none, it') → body (it, st) ⦃ r => r = .done st ⦄) :
    loop body (⟨0#usize, steps.len⟩, s0) ⦃ r => I (slotOf f (triples steps.val) a) r ⦄ := by
  refine index_loop _ (fun k st => I (slotOf f ((triples steps.val).take k) a) st ∧
    (slotOf f ((triples steps.val).take k) a).length = lanesOf P ((triples steps.val).take k) a) _ _ _ _ (by simp) ⟨h0, rfl⟩ ?_ ?_
  · rintro i it it' st hi e ⟨g1, g2⟩
    have hi : i.val < steps.val.length := by simpa using hi
    have hi' : i.val < (triples steps.val).length := by simpa using hi
    have eg := triples_get steps.val hi
    obtain ⟨_, ei, rfl⟩ := spec_imp_exists (Slice.index_usize_spec steps i hi)
    refine spec_mono (hs i _ _ _ it it' st _ e ei g1 (eg ▸ List.getElem_mem hi') fun c => ?_) ?_
    · have := hB.lanes _ hi'
      rw [eg] at this
      rw [g2, ← c]; exact this.symm
    · rintro _ ⟨st', rfl, h1, h2⟩
      refine ⟨_, rfl, ?_⟩
      rw [List.take_succ_eq_append_getElem hi', eg, slotOf, lanesOf, List.filter_append, List.filter_singleton]
      unfold slotOf lanesOf at *
      by_cases c : steps.val[i.val].2.1.val = a
      · rw [decide_eq_true c, List.flatMap_append, List.map_append, List.length_append, List.sum_append, g2]
        exact ⟨by simpa using (h1 c).1, by simpa using (h1 c).2⟩
      · rw [decide_eq_false c, cond_false, List.append_nil]
        exact ⟨h2 c, g2⟩
  · rintro it it' st e ⟨g, -⟩
    exact spec_mono (hd it it' st e) fun r h => ⟨_, h, by rwa [List.take_of_length_le (by simp)] at g⟩

theorem upto_room {a m : ℕ} (h : 0 < m) : a ≤ m * upto a m ∧ upto a m ≤ a := by
  have := Nat.lt_mul_div_succ (a + m - 1) h
  rw [Nat.mul_succ] at this
  refine ⟨by unfold upto; omega, Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul h).2 ?_)⟩
  have := Nat.le_mul_of_pos_right a h
  rw [Nat.succ_mul]
  omega
/-- part gives the points of the form of place p less its mask. -/
def Parted (P : Plan) (s : store.Store) (x : Mem) (ring : Batch.Ring) (p : ℕ) : Prop := bundle.firm.part P s (step P p) ⦃ r =>
  IsPoints (deg P) ring (step P p).count.val r (narrowed ring (masked x.points (step P p) .none)) ⦄
theorem Parted.bits {p} (h : Parted P s x .Bit p) : bundle.firm.part P s (step P p) ⦃ r =>
    Planes (deg P) (deg P) (step P p).count.val (wordsOf r) (masked x.points (step P p) .none).ks ⦄ := spec_mono h fun _ c => c.1.wordsOf c.2
theorem isE_cast {m : ℕ} {a : U32} {w : Weights} (h8 : m ≤ 8) (h : IsFactor m .Bits a w) : IsE m (UScalar.cast .U8 a) w.k := by
  have : a.val < 2 ^ 8 := h.1.trans_le (Nat.pow_le_pow_right (by norm_num) h8)
  have e : (UScalar.cast .U8 a).val = a.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt this
  exact ⟨e ▸ h.1, e ▸ h.2⟩

theorem lay_slot_spec (W : Words64) (ht : Valid P.terms) (steps : Slice (Usize × Usize × Usize)) (hB : IsBundle P l (triples steps.val) most)
    (hp : ∀ e ∈ triples steps.val, Parted P s x .Bit e.1) (a points : Usize) (room : most ≤ deg P * points.val) (small : points.val < 2 ^ 40)
    (blocks : Slice U64) (hb : Blocks (deg P) points.val blocks.val []) : bundle.firm.lay_slot P s steps (a, points) blocks ⦃ r =>
      Blocks (deg P) points.val r.val (slotOf (fun p => (masked x.points (step P p) .none).ks) (triples steps.val) a.val) ⦄ := by
  unfold bundle.firm.lay_slot bundle.firm.lay_slot_loop
  refine slot_loop _ steps hB a.val _ (fun L (b : Slice U64) => Blocks (deg P) points.val b.val L) _ hb ?_ ?_
  · intro i p t o it it' b L e ei g mem hl
    obtain ⟨p1, -, -, -, -, p2⟩ := hB.places _ mem
    have hp := (hp _ mem).bits
    dsimp only at p1 p2 hp
    simp only [bundle.firm.lay_slot_loop.body, e, ei, bind_tc_ok, uncurry_apply_pair]
    split <;> rename_i c
    · replace c : t.val = a.val := by rw [c]
      step with step_at p p1 as ⟨st, es⟩
      subst es
      step with hp as ⟨d, hd⟩
      step as ⟨e', he⟩
      step as ⟨w, hw⟩
      exact spec_bind (lay_spec (m := deg P) W e' b w o _ points he g (hl c) (hw ▸ hd) (by omega) small) fun b' hb' =>
        (spec_ok _).2 ⟨_, rfl, fun _ => ⟨hb', hd.length⟩, fun d => (d c).elim⟩
    · exact (spec_ok _).2 ⟨_, rfl, fun d => (c (UScalar.eq_of_val_eq d)).elim, fun _ => g⟩
  · intro it it' b e
    simp only [bundle.firm.lay_slot_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 rfl

/-- Room for a sum and for its blocks. -/
theorem room_spec (W : Words64) {β : Type} {m : ℕ} (e : small.Small) (he : IsSmall e m) (points w : Usize) (hw : w.val = (points.val + 63) / 64)
    (small : points.val < 2 ^ 40) (k : alloc.vec.Vec U64 → alloc.vec.Vec U64 → Result β) (post : β → Prop)
    (h : ∀ sum blocks, Planes m m points.val sum.val ((List.range points.val).map fun _ => 0) → Blocks m points.val blocks.val [] →
      k sum blocks ⦃ post ⦄) :
    (do let i ← e.m * w
        let sum ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i
        let i1 ← e.m * w
        let i2 ← e.m * i1
        let blocks ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
        k sum blocks) ⦃ post ⦄ := by
  have M := umax W
  have h8 := he.1.bounds.2.1
  have hm := he.2.1
  have b1 : m * w.val ≤ 8 * w.val := Nat.mul_le_mul_right _ h8
  have b2 : m * (m * w.val) ≤ 8 * (8 * w.val) := Nat.mul_le_mul h8 b1
  refine spec_bind (Usize.mul_spec (x := e.m) (y := w) (by rw [hm]; omega)) fun i hi => spec_bind (fromElem_spec _ _ rfl i) fun sum hs => ?_
  refine spec_bind (Usize.mul_spec (x := e.m) (y := w) (by rw [hm]; omega)) fun i1 h1 => ?_
  refine spec_bind (Usize.mul_spec (x := e.m) (y := i1) (by rw [h1, hm]; omega)) fun i2 h2 => spec_bind (fromElem_spec _ _ rfl i2) fun b hb => ?_
  refine h sum b ?_ (laid_zero (by rw [hb, List.length_replicate, h2, h1, hm, hw, Nat.mul_assoc]) fun u hu => List.eq_of_mem_replicate (hb ▸ hu))
  rw [hs, hi, hm, hw, List.map_const', List.length_range]
  exact Planes.zero ..

theorem bit_term_spec (W : Words64) (ht : Valid P.terms) (steps : Slice (Usize × Usize × Usize)) (hB : IsBundle P l (triples steps.val) most)
    (hr : l.ring = .Bit) (hp : ∀ e ∈ triples steps.val, Parted P s x .Bit e.1) (ask : firm.words.Ask) (hc : ask.count.val = l.count)
    (hs : (ask.slots.1.val, ask.slots.2.val) = l.slots) (j : Usize) (hj : j.val < P.terms.n.val) :
    bundle.firm.bit_term P s steps ask j ⦃ r => Planes (deg P) (deg P) l.count r.val ((List.range l.count).map fun i =>
      ∑ a ∈ Ico l.slots.1 (l.slots.1 + l.slots.2), (indicatorAt P.terms l.slots j.val a).k * folded (deg P) (zeta (deg P)) l.count
        (slotOf (fun p => (masked x.points (step P p) .none).ks) (triples steps.val) a) i) ⦄ := by
  obtain ⟨h2, h8, -⟩ := (degree_of ht).1.bounds
  obtain ⟨r1, r2⟩ := upto_room (a := most) (m := deg P) (by unfold deg; omega)
  have cnt : l.count = upto most (deg P) := by rw [hB.count, hr]; rfl
  have full := hB.full.2
  have sl := hB.slots
  rw [cap_eq] at full
  rw [← cnt, ← hc] at r1 r2
  rw [← hs] at sl ⊢
  rw [← hc]
  obtain ⟨c, n, a, b⟩ := ask
  dsimp only at *
  have := P.terms.slots.hBounds
  unfold bundle.firm.bit_term
  step as ⟨t, et⟩
  subst et
  step as ⟨w, hw⟩
  step as ⟨e, he⟩
  replace he : IsSmall e (deg P) := he
  refine room_spec W e he n w hw (by omega) _ _ fun sum blocks h1 h2 => ?_
  refine spec_bind (Usize.add_spec (x := a) (y := b) (by scalar_tac)) fun z hz => ?_
  unfold bundle.firm.bit_term_loop
  refine index_loop _ (fun k (y : alloc.vec.Vec U64 × alloc.vec.Vec U64) => a.val ≤ k ∧ Blocks (deg P) n.val y.2.val [] ∧
    Planes (deg P) (deg P) n.val y.1.val ((List.range n.val).map fun i => ∑ u ∈ Ico a.val k, (indicatorAt P.terms (a.val, b.val) j.val u).k *
      folded (deg P) (zeta (deg P)) n.val (slotOf (fun p => (masked x.points (step P p) .none).ks) (triples steps.val) u) i))
    _ _ _ _ (by omega) ⟨le_rfl, h2, by simpa using h1⟩ ?_ ?_
  · rintro u it it' ⟨o, bl⟩ hu nx ⟨g0, g1, g2⟩
    simp only [bundle.firm.bit_term_loop.body, nx, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    refine spec_bind (((factors P.terms j a b 0#u32 ht hj sl (by simp)).2.2 u (by omega)).1 .Bits) fun f hf => ?_
    refine spec_bind (lay_slot_spec W ht steps hB hp u n r1 (by omega) bl.slice g1) fun b' hb' => ?_
    refine spec_bind (gather_spec e o.slice b' _ he hb' g2 (isE_cast h8 hf)) ?_
    rintro ⟨o', b''⟩ ⟨p1, p2⟩
    refine (spec_ok _).2 ⟨_, rfl, by omega, p2, ?_⟩
    simp only [Finset.sum_Ico_succ_top g0]
    exact p1
  · rintro it it' ⟨o, bl⟩ nx ⟨-, -, g⟩
    simp only [bundle.firm.bit_term_loop.body, nx, bind_tc_ok]
    rw [hz] at g
    exact (spec_ok _).2 ⟨_, rfl, g⟩

/-- The lanes v as points, times w. -/
theorem weighed_eq (m n : ℕ) (v : Vec) (w : Weights) :
    (laid m .Bit n v).scale w = .k ((List.range n).map fun i => w.k * folded m (zeta m) n v.ks i) := by
  simp only [laid, Vec.scale, List.map_map]; rfl

theorem plain_term_spec (W : Words64) (ht : Valid P.terms) (hs : Stands P s x) {p : ℕ} (hp : Parted P s x .Bit p) (points j : Usize)
    (hn : points.val = upto (step P p).count.val (deg P)) (small : (step P p).count.val < cap) (hj : j.val < P.terms.n.val)
    (hU : (step P p).senders.val < 2 ^ P.terms.n.val) (slot : (step P p).slot.val < P.terms.slots.val)
    (more : ∀ a ∈ (step P p).parts.val, IsWire P a.val .Bit (step P p).count.val ∧ (node P a.val).slot.val < P.terms.slots.val ∧
      (x.points a.val).There) :
    bundle.firm.plain_term P s (step P p) points j ⦃ r => ∃ y, Planes (deg P) (deg P) points.val r.val y ∧ .k y =
      (step P p).parts.val.foldl (fun v a => v.add ((laid (deg P) .Bit points.val (x.points a.val)).scale
        (weightsAt P.terms (step P p).senders.val j.val (node P a.val).slot.val)))
        ((laid (deg P) .Bit points.val (masked x.points (step P p) .none)).scale
          (weightsAt P.terms (step P p).senders.val j.val (step P p).slot.val)) ⦄ := by
  obtain ⟨h2, h8, -⟩ := (degree_of ht).1.bounds
  obtain ⟨r1, r2⟩ := upto_room (a := (step P p).count.val) (m := deg P) (by unfold deg; omega)
  rw [← hn] at r1 r2
  rw [cap_eq] at small
  have weight := fun (a : Usize) (ha : a.val < P.terms.slots.val) =>
    ((factors P.terms j 0#usize 0#usize (step P p).senders ht hj (by simp) hU).2.2 a ha).2.2 .Bits (by decide)
  unfold bundle.firm.plain_term
  step as ⟨t, et⟩
  subst et
  step as ⟨w, hw⟩
  step as ⟨e, he⟩
  replace he : IsSmall e (deg P) := he
  refine room_spec W e he points w hw (by omega) _ _ fun sum blocks h1 h2 => ?_
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind hp.bits fun d hd => spec_bind (words_spec d) fun u hu => ?_
  refine spec_bind (lay_spec W e blocks.slice u 0#usize _ points he h2 rfl (hu ▸ hd) (by simpa using r1) (by omega)) fun b hb => ?_
  refine spec_bind (weight _ slot) fun f hf => spec_bind (gather_spec e sum.slice b _ he hb h1 (isE_cast h8 hf)) ?_
  rintro ⟨o, b'⟩ ⟨p1, p2⟩
  unfold bundle.firm.plain_term_loop
  refine index_loop _ (fun k (y : alloc.vec.Vec U64 × alloc.vec.Vec U64) => Blocks (deg P) points.val y.2.val [] ∧ ∃ g : ℕ → K,
    Planes (deg P) (deg P) points.val y.1.val ((List.range points.val).map g) ∧ .k ((List.range points.val).map g) =
      ((step P p).parts.val.take k).foldl (fun v a => v.add ((laid (deg P) .Bit points.val (x.points a.val)).scale
        (weightsAt P.terms (step P p).senders.val j.val (node P a.val).slot.val)))
        ((laid (deg P) .Bit points.val (masked x.points (step P p) .none)).scale
          (weightsAt P.terms (step P p).senders.val j.val (step P p).slot.val))) _ _ _ _ (by simp)
    ⟨p2, _, p1, by simp [weighed_eq]⟩ ?_ ?_
  · rintro k it it' ⟨o, bl⟩ hk nx ⟨g1, g, g2, g3⟩
    have hk : k.val < (step P p).parts.val.length := by simpa using hk
    obtain ⟨m1, m2, m3⟩ := more _ (List.getElem_mem hk)
    simp only [bundle.firm.plain_term_loop.body, nx, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    step as ⟨a, ea⟩
    rw [← ea] at m1 m2 m3
    step with node_at (P := P) a m1.1 as ⟨nd, en⟩
    subst en
    refine spec_bind (weight _ m2) fun f hf => ?_
    step as ⟨a', ea'⟩
    obtain rfl : a' = a := ea'.trans ea.symm
    refine spec_bind (point_is hs a' m1.1) fun d hd => spec_bind (words_spec d) fun u hu => ?_
    rw [m1.2.1, m1.2.2] at hd
    refine spec_bind (lay_spec W e bl.slice u 0#usize _ points he g1 rfl (hu ▸ hd.wordsOf m3) (by simpa using r1) (by omega)) fun b hb => ?_
    refine spec_bind (gather_spec e o.slice b _ he hb g2 (isE_cast h8 hf)) ?_
    rintro ⟨o', b''⟩ ⟨q1, q2⟩
    refine (spec_ok _).2 ⟨_, rfl, q2, _, q1, ?_⟩
    rw [List.take_succ_eq_append_getElem hk, List.foldl_append, ← g3, ← ea, List.foldl_cons, List.foldl_nil, weighed_eq]
    simp [Vec.add, List.zipWith_map, List.zipWith_self]
  · rintro it it' ⟨o, bl⟩ nx ⟨-, g, g2, g3⟩
    simp only [bundle.firm.plain_term_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, _, g2, by rwa [List.take_of_length_le (by simp)] at g3⟩

end Refine.SeedEngineFirm.Proof.Vectors
