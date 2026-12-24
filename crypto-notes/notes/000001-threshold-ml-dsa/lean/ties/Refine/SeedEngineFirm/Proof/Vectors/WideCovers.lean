import Refine.SeedEngineFirm.Proof.Vectors.Wide
/-! # All covers modulo 2^n of a round -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Vectors
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset (range Ico)
open seed_engine.firm.pads (Label)
open seed_engine.firm.crew (Crew)
variable {P : Plan} {r : ℕ} {all : List Load} {c : Crew} {L : Label}

theorem is_wide {a : program.firm.Load} {l : Load} (h : IsLoad a l) :
    (l.Packed ↔ ∃ s, a.carry = .Packed s) ∧ ((∃ n, l.ring = .Z n) ↔ ∃ n, a.ring = .Z n) := by
  obtain ⟨e1, -, -, -, e2⟩ := load_fields h
  refine ⟨?_, by rw [e1]⟩
  rw [Load.Packed, e2]
  cases a.carry <;> simp [carryOf]
theorem wide_room_spec (W : Words64) (m : Usize) (hm : m.val = deg P) (a : Slice program.firm.Load) (hl : List.Forall₂ IsLoad a.val all)
    (hs : ∀ l ∈ all, Wide l → deg P * l.count < 2 ^ 40 ∧ l.slots.1 + l.slots.2 ≤ P.terms.slots.val) :
    bundle.firm.wide_room m a ⦃ out most σ => (out.val.length = all.length ∧ ∀ i < all.length, ∀ w x, Has P all w x 0 i out.val[i]!) ∧
      (∀ l ∈ all, Wide l → deg P * l.count ≤ most.val) ∧ σ.1.val + σ.2.val ≤ P.terms.slots.val ∧
      ((∃ l ∈ all, Wide l) → ∃ l ∈ all, Wide l ∧ l.slots = (σ.1.val, σ.2.val)) ⦄ := by
  have M := umax W
  have la := hl.length_eq
  have big := a.property
  unfold bundle.firm.wide_room bundle.firm.wide_room_loop
  refine index_loop _ (fun k (z : alloc.vec.Vec store.Data × Usize × Usize × Usize) => (z.1.val.length = k ∧ ∀ i < k, ∀ w x, Has P all w x 0 i z.1.val[i]!) ∧
    (∀ i < k, Wide all[i]! → deg P * all[i]!.count ≤ z.2.1.val) ∧ z.2.2.1.val + z.2.2.2.val ≤ P.terms.slots.val ∧
    ((∃ i < k, Wide all[i]!) → ∃ l ∈ all, Wide l ∧ l.slots = (z.2.2.1.val, z.2.2.2.val))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨o, most, σ⟩ hi en ⟨⟨g1, g2⟩, g3, g4, g5⟩
    have hi : i.val < a.val.length := by simpa using hi
    dsimp only at g1 g2 g3 g4 g5
    have rel := rel_at hl hi
    have mem := mem_at (la ▸ hi)
    have more (d) (hd : ∀ w x, Has P all w x 0 i.val d) {o' : alloc.vec.Vec store.Data} (e : o'.val = o.val ++ [d]) :
        o'.val.length = i.val + 1 ∧ ∀ j < i.val + 1, ∀ w x, Has P all w x 0 j o'.val[j]! := by
      refine ⟨by simp [e, g1], fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with q | rfl
      · rw [e, List.getElem!_append_left _ _ _ (by omega)]; exact g2 j q
      · rw [e, List.getElem!_append_right _ _ _ (by omega), g1, Nat.sub_self]; exact hd
    have skip (q : ¬ Wide all[i.val]!) : (do let out1 ← o.push .None; ok (ControlFlow.cont (it', out1, most, σ))) ⦃ (r : ControlFlow _
        (alloc.vec.Vec store.Data × Usize × Usize × Usize)) => ∃ z, r = .cont (it', z) ∧
        (z.1.val.length = i.val + 1 ∧ ∀ j < i.val + 1, ∀ w x, Has P all w x 0 j z.1.val[j]!) ∧
        (∀ j < i.val + 1, Wide all[j]! → deg P * all[j]!.count ≤ z.2.1.val) ∧ z.2.2.1.val + z.2.2.2.val ≤ P.terms.slots.val ∧
        ((∃ j < i.val + 1, Wide all[j]!) → ∃ l ∈ all, Wide l ∧ l.slots = (z.2.2.1.val, z.2.2.2.val)) ⦄ := by
      have lt : ∀ j < i.val + 1, Wide all[j]! → j < i.val := fun j hj z => by
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
        exacts [c, (q z).elim]
      refine spec_bind (alloc.vec.Vec.push_spec o _ (by omega)) fun o' e => (spec_ok _).2
        ⟨_, rfl, more _ (fun _ _ => by rw [Has, if_neg q]) e, fun j hj z => g3 j (lt j hj z) z, g4, fun ⟨j, hj, z⟩ => g5 ⟨j, lt j hj z, z⟩⟩
    have idx : a.index_usize i = ok a.val[i.val] := by
      obtain ⟨y, e, rfl⟩ := spec_imp_exists (Slice.index_usize_spec a i hi); exact e
    simp only [bundle.firm.wide_room_loop.body, en, bind_tc_ok, uncurry_apply_pair, idx]
    apply spec_bind (Pₘ := fun b : Bool => b = true ↔ all[i.val]!.Packed)
    · rw [(is_wide rel).1]; split <;> simp [*]
    intro b hb
    split
    · apply spec_bind (Pₘ := fun b : Bool => b = true ↔ ∃ n, all[i.val]!.ring = .Z n)
      · rw [(is_wide rel).2]; split <;> simp [*]
      intro b' hb'
      split
      · have q : Wide all[i.val]! := ⟨hb.1 ‹_›, hb'.1 ‹_›⟩
        obtain ⟨-, e2, e3, -⟩ := load_fields rel
        obtain ⟨s1, s2⟩ := hs _ mem q
        step with Usize.mul_spec (x := m) (y := a.val[i.val].ask.count) (by rw [hm, ← e2]; omega) as ⟨len, hlen⟩
        rw [hm, ← e2] at hlen
        step with fromElem_spec core.clone.CloneU64 0#u64 rfl as ⟨v, hv⟩
        refine spec_bind (alloc.vec.Vec.push_spec o _ (by omega)) fun o' e => ?_
        refine spec_bind (show _ ⦃ (z : Usize) => len.val ≤ z.val ∧ most.val ≤ z.val ⦄ by split <;> exact (spec_ok _).2 (by scalar_tac)) ?_
        rintro z ⟨z1, z2⟩
        obtain ⟨n, en⟩ := q.2
        have zero := more _ (fun _ _ => (has_iff q.1 en).2 ⟨v, rfl, by simp [hv, hlen], fun j _ => by
          rw [Finset.sum_range_zero]
          exact Finset.sum_eq_zero fun _ _ => by rw [hv, Residue.replicate_zero rfl]; simp⟩) e
        rw [e3] at s2
        refine (spec_ok _).2 ⟨_, rfl, zero.1, zero.2, fun j hj y => ?_, s2, fun _ _ _ => ⟨_, mem, q, e3⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
        exacts [(g3 j c y).trans z2, hlen ▸ z1]
      · exact skip fun q => ‹¬ b' = true› (hb'.2 q.2)
    · exact skip fun q => ‹¬ b = true› (hb.2 q.1)
  · rintro it it' ⟨o, most, σ⟩ en ⟨g1, g3, g4, g5⟩
    simp only [bundle.firm.wide_room_loop.body, en, bind_tc_ok]
    have at' : ∀ l ∈ all, ∃ i < a.len.val, all[i]! = l := fun l hl => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
      exact ⟨i, by simpa [la] using hi, getElem!_pos all i hi⟩
    refine (spec_ok _).2 ⟨_, rfl, by simpa [la] using g1, fun l hl q => ?_, g4, fun ⟨l, hl, q⟩ => ?_⟩ <;> obtain ⟨i, hi, rfl⟩ := at' l hl
    exacts [g3 i hi q, g5 ⟨i, hi, q⟩]

theorem keys_spec (W : Words64) (U : PadUnits) (ht : Valid P.terms) (hc : Manned P.terms c) (hL : L.«class» = .Wide) {e} (he : IsSmall e (deg P))
    (j : Usize) (hj : j.val < P.terms.n.val) (a : Slice program.firm.Load) (σ : Usize × Usize) (R : Round P a.val all (σ.1.val, σ.2.val))
    (hσ : σ.1.val + σ.2.val ≤ P.terms.slots.val) (here : Usize) {first : ℕ} (sets : Array U32 4#usize) (h4 : here.val ≤ 4)
    (hs : ∀ k < here.val, sets.val[k]! = c.sets.val[first + k]!) (v : alloc.vec.Vec (alloc.vec.Vec U32)) (lv : v.val.length = here.val)
    (hv : ∀ k < here.val, nats (v.val[k]!).val = (List.range (coverAt (deg P) all all.length)).map (keyValue c L (first + k)))
    (out : alloc.vec.Vec store.Data) (pad : alloc.vec.Vec U64) (hp : ∀ l ∈ all, Wide l → deg P * l.count ≤ pad.val.length)
    (ho : out.val.length = all.length ∧ ∀ i < all.length,
      Has P all (keyWeight P.terms c (σ.1.val, σ.2.val) j.val) (keyValue c L) first i out.val[i]!) :
    bundle.firm.wide_covers_loop0_loop0 ⟨0#usize, here⟩ c.preparers j a P.terms e.m e.low out σ sets pad v ⦃ o p =>
      p.val.length = pad.val.length ∧ o.val.length = all.length ∧ ∀ i < all.length,
        Has P all (keyWeight P.terms c (σ.1.val, σ.2.val) j.val) (keyValue c L) (first + here.val) i o.val[i]! ⦄ := by
  have n31 : P.terms.n.val ≤ 31 := ht.2.2.1
  have s16 : P.terms.slots.val ≤ 16 := by obtain ⟨_, _, _, _, _, _, _⟩ := ht; omega
  unfold bundle.firm.wide_covers_loop0_loop0
  refine index_loop _ (fun k (z : alloc.vec.Vec store.Data × alloc.vec.Vec U64) => z.2.val.length = pad.val.length ∧ z.1.val.length = all.length ∧
    ∀ i < all.length, Has P all (keyWeight P.terms c (σ.1.val, σ.2.val) j.val) (keyValue c L) (first + k) i z.1.val[i]!) _ _ _ _ (by simp)
    ⟨rfl, ho⟩ ?_ ?_
  · rintro k it it' ⟨o, p⟩ hk en ⟨g1, g2⟩
    dsimp only at g1 g2
    simp only [bundle.firm.wide_covers_loop0_loop0.body, en, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    have ej : (UScalar.cast .U8 j).val = j.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
    step as ⟨x, hx⟩
    step with Residue.at_spec sets k (by show _ < 4; omega) as ⟨B, hB⟩
    obtain ⟨o1, o2⟩ := outside hc B
    refine spec_bind ((factors P.terms j σ.1 σ.2 _ ht hj hσ o2).2.1 x core.num.Usize.MAX (by omega)) fun z hz => ?_
    rw [zeros_none W P.terms (by dsimp only; omega), o1, hB, hs _ hk, ← Residue.nats_get] at hz
    step with cell_spec v k (by omega) as ⟨y, hy⟩
    step with cover_all_spec W U he a R y.deref z p.slice o.slice (w := keyWeight P.terms c (σ.1.val, σ.2.val) j.val) (u := first + k.val) hz (by rw [deref_val, hy, hv _ hk])
      (fun i => (padValue_lt _ _ _ i).2.2 hL) (g1 ▸ hp) g2 as ⟨p', o', f1, f2, f3⟩
    exact ⟨_, rfl, f1.trans g1, f2, f3⟩
  · rintro it it' ⟨o, p⟩ en g
    simp only [bundle.firm.wide_covers_loop0_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩

/-- The first n entries of an array take n entries of a vector from place i on. -/
theorem copy_in {T β : Type} [Inhabited T] (inst : core.marker.Copy T) (u : Array T 4#usize) (v : alloc.vec.Vec T) (n i : Usize) (h4 : n.val ≤ 4)
    (h : i.val + n.val ≤ v.val.length) (f : (Slice T → Array T 4#usize) → Slice T → Result β) (post : β → Prop)
    (hf : ∀ back s, (∀ k < n.val, (back s).val[k]! = v.val[i.val + k]!) → f back s ⦃ post ⦄) :
    (do let (s, back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice T)) u ⟨n⟩
        let s1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeFromUsizeSlice T) v ⟨i⟩
        let s2 ← core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice T) s1 ⟨n⟩
        let s3 ← core.slice.Slice.copy_from_slice inst s s2
        f back s3) ⦃ post ⦄ := by
  have lu : u.val.length = 4 := u.property
  simp only [core.array.Array.index_mut, bind_assoc]
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec _ _ (by simp; omega)) ?_
  rintro ⟨s, back⟩ ⟨-, ls, hb⟩
  simp only [bind_tc_ok, uncurry_apply_pair]
  step as ⟨s1, e1, l1⟩
  have l1 : s1.val.length = v.val.length - i.val := by simp [e1]
  step as ⟨s2, e2, l2⟩
  · show n.val ≤ s1.val.length
    omega
  have l2 : s2.val.length = n.val := l2
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ s s2 (ls.trans l2.symm)) ?_
  intro s3 e3
  obtain rfl : s2 = s3 := by simp [e3]
  refine hf _ _ fun k hk => ?_
  have : (u.from_slice (back s2)).val = u.val.setSlice! 0 s2.val := by simp [hb, Array.from_slice]
  rw [this, List.getElem!_setSlice!_middle _ _ _ _ (by omega), e2, e1]
  simp [List.slice, List.getElem!_eq_getElem?_getD, hk]

theorem cover_at_spec (W : Words64) (U : PadUnits) (ht : Valid P.terms) (a : Slice program.firm.Load) (ha : List.Forall₂ IsLoad a.val all)
    (tot : coverAt (deg P) all all.length < 2 ^ 40) (n : Usize) (hn : n.val ≤ a.val.length) :
    program.firm.Plan.cover_at P a n ⦃ x => x.val = coverAt (deg P) all n.val ⦄ := by
  have M := umax W
  have la := ha.length_eq
  have m8 := (degree_of ht).1.bounds.2.1
  unfold program.firm.Plan.cover_at program.firm.Plan.cover_at_loop
  refine index_loop _ (fun k (x : Usize) => x.val = coverAt (deg P) all k) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' x hi en g
    have hi : i.val < a.val.length := by omega
    have rel := rel_at ha hi
    obtain ⟨e1, e2, -⟩ := load_fields rel
    have next := coverAt_succ (m := deg P) (la ▸ hi)
    have le := coverAt_le (m := deg P) all (i.val + 1)
    have idx : a.index_usize i = ok a.val[i.val] := by
      obtain ⟨y, e, rfl⟩ := spec_imp_exists (Slice.index_usize_spec a i hi); exact e
    have skip (q : ¬ Wide all[i.val]!) : x.val = coverAt (deg P) all (i.val + 1) := by rw [next, unitsOf_narrow q, g]; rfl
    simp only [program.firm.Plan.cover_at_loop.body, en, bind_tc_ok, uncurry_apply_pair, idx]
    split <;> rename_i q
    · split <;> rename_i z <;> try exact (spec_ok _).2 ⟨_, rfl, skip fun ⟨_, _, y⟩ => by rw [e1, z] at y; cases y⟩
      rename_i k
      rw [unitsOf_wide ((is_wide rel).1.2 ⟨_, q⟩) (e1.trans z), ← Nat.mul_assoc, e2] at next
      step with U.1 k as ⟨i1, h1⟩
      have h1 : i1.val = units k.val := h1
      step with small_spec P.terms ht as ⟨e, he⟩
      have em : e.m.val = deg P := he.2.1
      have : i1.val * e.m.val ≤ i1.val * 8 := Nat.mul_le_mul_left _ (he.2.1 ▸ m8)
      step with Usize.mul_spec (x := i1) (y := e.m) (by have := k.hBounds; unfold units Check.upto at h1; scalar_tac) as ⟨i2, h2⟩
      rw [h1, em] at h2
      step with Usize.mul_spec (x := i2) (y := a.val[i.val].ask.count) (by rw [h2]; omega) as ⟨i3, h3⟩
      rw [h2] at h3
      step as ⟨y, hy⟩
      exact ⟨_, rfl, by omega⟩
    all_goals exact (spec_ok _).2 ⟨_, rfl, skip fun y => by obtain ⟨s, e⟩ := (is_wide rel).1.1 y.1; rw [q] at e; cases e⟩
  · intro it it' x en g
    simp only [program.firm.Plan.cover_at_loop.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩

/-- **wide_covers** gives the covers of all bundles modulo 2^n of a round. -/
theorem wide_covers_spec (W : Words64) (S : PadStreams) (U : PadUnits) (h : Spaced P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) (c : Crew) (j : Usize)
    (L : Label) (a : Slice program.firm.Load)
    (hc : Manned P.terms c) (hj : j.val < P.terms.n.val) (hL : L.«class» = .Wide) (ha : List.Forall₂ IsLoad a.val (loads P r))
    (same : ∀ l ∈ loads P r, ∀ l' ∈ loads P r, Wide l → Wide l' → l.slots = l'.slots) (low : ∀ l ∈ loads P r, ∀ n, l.ring = .Z n → n.val ≤ 32) :
    bundle.firm.wide_covers P c j L a ⦃ o => o.val.length = (loads P r).length ∧ ∀ i (h : i < o.val.length), if Wide (loads P r)[i]! then
      IsPoints (deg P) (loads P r)[i]!.ring (loads P r)[i]!.count o.val[i] (coverOf P c (bytes L.setup.val) L.round.val (bytes L.view.val)
        (loads P r)[i]! (coverAt (deg P) (loads P r) i) j.val) else o.val[i] = .None ⦄ := by
  have M := umax W
  have ht := h.terms.1
  have tot := cover_lt h h1 h2
  have m28 := (degree_of ht).1.bounds
  have facts : ∀ l ∈ loads P r, Wide l → (deg P * l.count < 2 ^ 40 ∧ l.slots.1 + l.slots.2 ≤ P.terms.slots.val) ∧ 0 < l.count ∧
      ∀ n, l.ring = .Z n → 1 ≤ n.val ∧ n.val ≤ 32 := fun l hl ⟨p, n, e⟩ => by
    obtain ⟨s, most, B⟩ := packed_is h h1 h2 hl p
    have up := (upto_lt B.full.2 m28.1 B.full.1).2
    have lt := B.full.2
    have : l.count = Check.upto most (deg P) := by rw [B.count, e]; rfl
    rw [cap_eq] at lt
    refine ⟨⟨by rw [this]; have := m28.2.1; unfold deg; omega, B.slots⟩, ?_, fun k ek => ⟨?_, low l hl k ek⟩⟩
    · rw [this]; exact Nat.div_pos (by have := B.full.1; omega) (by have := m28.1; unfold deg; omega)
    · rcases B.ring with (q | q | q) | ⟨k', q, z, -⟩ <;> rw [ek] at q <;> cases q
      exact z
  generalize loads P r = all at *
  have la : a.len.val = all.length := by simpa using ha.length_eq
  have N := hc.covers
  rw [cap_eq] at N
  have L4 := lanes4
  unfold bundle.firm.wide_covers
  simp only [Plan.impl.terms, bind_tc_ok]
  step with cover_at_spec W U ht a ha tot a.len (by simp) as ⟨count, hcount⟩
  rw [la] at hcount
  step with small_spec P.terms ht as ⟨e, he⟩
  refine spec_bind (wide_room_spec W e.m he.2.1 a ha fun l hl q => (facts l hl q).1) ?_
  rintro ⟨out, most, σ⟩ ⟨r1, r2, r3, r4⟩
  have R : Round P a.val all (σ.1.val, σ.2.val) := ⟨ha, fun l hl q => ⟨by
    obtain ⟨l', hl', q', e⟩ := r4 ⟨l, hl, q⟩
    exact (same l hl l' hl' q q').trans e, (facts l hl q).2⟩, tot⟩
  simp only [uncurry_apply_pair]
  step with fromElem_spec core.clone.CloneU64 0#u64 rfl as ⟨pad, hpad⟩
  refine spec_bind (show _ ⦃ (z : Crew × Usize) => z.1 = c ∧ 4 * z.2.val < c.sets.val.length + 4 ∧
    (0 < count.val → c.sets.val.length ≤ 4 * z.2.val) ⦄ from ?_) ?_
  · split
    · step as ⟨i3, e3⟩
      rw [L4] at e3
      have : c.sets.len.val = c.sets.val.length := by simp
      exact ⟨by omega, fun _ => by omega⟩
    · exact (spec_ok _).2 ⟨rfl, by simp, fun q => by scalar_tac⟩
  rintro ⟨c', n⟩ ⟨ec, n1, n2⟩
  obtain rfl : c = c' := ec.symm
  dsimp only at n1 n2
  simp only [uncurry_apply_pair]
  refine spec_bind (show _ ⦃ (z : alloc.vec.Vec store.Data × Array (Array U8 32#usize) 4#usize × alloc.vec.Vec U64) =>
    z.1.val.length = all.length ∧ ∀ i < all.length, Has P all (keyWeight P.terms c (σ.1.val, σ.2.val) j.val) (keyValue c L)
      (min (4 * n.val) c.sets.val.length) i z.1.val[i]! ⦄ from ?_) ?_
  · unfold bundle.firm.wide_covers_loop0
    refine index_loop _ (fun f (z : alloc.vec.Vec store.Data × Array (Array U8 32#usize) 4#usize × Array U32 4#usize × alloc.vec.Vec U64) =>
      z.2.2.2.val.length = most.val ∧ z.1.val.length = all.length ∧ ∀ i < all.length, Has P all
        (keyWeight P.terms c (σ.1.val, σ.2.val) j.val) (keyValue c L) (min (4 * f) c.sets.val.length) i z.1.val[i]!) _ _ _ _ (by simp)
      ⟨by simp [hpad], r1.1, fun i hi => by simpa using r1.2 i hi _ _⟩ ?_ ?_
    · rintro f it it' ⟨o, x, y, p⟩ hf en ⟨g1, g2⟩
      dsimp only at g1 g2
      rw [min_eq_left (by omega)] at g2
      have ln : c.sets.len.val = c.sets.val.length := by simp
      simp only [bundle.firm.wide_covers_loop0.body, en, bind_tc_ok]
      step as ⟨i3, e3⟩
      rw [L4] at e3
      step as ⟨i4, e4⟩
      refine spec_bind (show _ ⦃ (z : Usize) => z.val = min 4 i4.val ⦄ by
        simp [core.cmp.Ord.min.trait_default, core.cmp.Ord.min.default, core.cmp.Ord.min_body, core.cmp.impls.PartialOrdUsize.lt]
        split_ifs <;> exact (spec_ok _).2 (by scalar_tac)) fun here hh => ?_
      have mul : lanes.LANES * f = ok i3 := by
        obtain ⟨z, q, e⟩ := spec_imp_exists (Usize.mul_spec (x := lanes.LANES) (y := f) (by rw [L4]; omega))
        rw [q, UScalar.eq_of_val_eq (show z.val = i3.val by rw [e, L4, e3])]
      simp only [mul, bind_tc_ok]
      refine copy_in _ x c.covers here i3 (by omega) (by omega) _ _ fun back s3 hx => ?_
      refine copy_in _ y c.sets here i3 (by omega) (by omega) _ _ fun back1 s7 hy => ?_
      have lx : (back s3).val.length = 4 := (back s3).property
      have ly : (back1 s7).val.length = 4 := (back1 s7).property
      step as ⟨s8, a1, a2⟩
      step as ⟨s9, b1, b2⟩
      step with streams_spec (c := c) (key := fun k => 4 * f.val + k) W S (by rw [hL]; nofun) s8 s9 count (by omega) (by omega) a2 b2
        (fun k hk => by
          rw [← e3, ← hx k hk, ← hy k hk, a1, b1]
          refine ⟨by omega, ?_, ?_⟩ <;> simp [List.slice, List.getElem!_eq_getElem?_getD, hk]) as ⟨b, v, hr⟩
      obtain ⟨lv, rows⟩ := hr.at.2 (by rw [hL]; nofun)
      step with keys_spec W U ht hc hL he j hj a σ R r3 here (back1 s7) (by omega) (e3 ▸ hy) v lv (hcount ▸ rows) o p (g1 ▸ r2) g2
        as ⟨o', p', f1, f2, f3⟩
      refine spec_bind (wipe_rows _ ⟨_, rfl⟩ v) fun _ _ => (spec_ok _).2 ⟨_, rfl, f1.trans g1, f2, ?_⟩
      rwa [show min (4 * (f.val + 1)) c.sets.val.length = 4 * f.val + here.val by omega]
    · rintro it it' ⟨o, x, y, p⟩ en ⟨-, g⟩
      simp only [bundle.firm.wide_covers_loop0.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, g⟩
  rintro ⟨o, x, p⟩ ⟨g1, g2⟩
  refine spec_bind (wipe_keys x) fun _ _ => spec_bind (Cover.wipe_words p) fun _ _ => (spec_ok _).2 ⟨g1, fun i hi => ?_⟩
  have hi' : i < all.length := g1 ▸ hi
  have has := g2 i hi'
  rw [getElem!_pos _ i hi, Has] at has
  split <;> rename_i q
  · obtain ⟨p, k, ek⟩ := q
    obtain ⟨e1, pos, nb⟩ := R.wide _ (mem_at hi') ⟨p, k, ek⟩
    have : 0 < count.val := by
      have := coverAt_le (m := deg P) all (i + 1)
      rw [coverAt_succ hi', unitsOf_wide p ek] at this
      have : 0 < units k.val * (deg P * all[i]!.count) := Nat.mul_pos (by have := nb k ek; unfold units Check.upto; omega)
        (Nat.mul_pos (by have := m28.1; unfold deg; omega) pos)
      omega
    rw [if_pos ⟨p, k, ek⟩, min_eq_right (n2 this)] at has
    rw [coverOf, e1, show classAt all[i]!.ring = L.«class» by rw [ek, hL]; rfl]
    exact has
  · rwa [if_neg q] at has

end Refine.SeedEngineFirm.Proof.Vectors
