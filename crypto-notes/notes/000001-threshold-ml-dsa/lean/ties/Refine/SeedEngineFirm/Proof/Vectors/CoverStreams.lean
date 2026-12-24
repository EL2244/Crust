import Refine.SeedEngineFirm.Proof.Vectors.CoverBase
/-! # The streams of a cover, four keys at a time -/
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
variable {t : keys.Terms} {c : Crew} {L : Label}

/-- The rows of count values for the keys key 0, key 1, ..., as bytes for bits and as words else. -/
def RowsOf (c : Crew) (L : Label) (key : ℕ → ℕ) (here count : ℕ) (b : List (alloc.vec.Vec U8)) (v : List (alloc.vec.Vec U32)) : Prop :=
  let rows := (List.range here).map fun k => (List.range count).map (keyValue c L (key k))
  if L.«class» = .Bits then b.map (nats ·.val) = rows ∧ v = [] else b = [] ∧ v.map (nats ·.val) = rows
theorem streams_spec (W : Words64) (S : PadStreams) (hL : L.«class» ≠ .Large) (keys : Slice (Array U8 32#usize)) (sets : Slice U32)
    (count : Usize) {key : ℕ → ℕ} {here : ℕ} (hc : count.val < 2 ^ 40) (h4 : here ≤ 4) (l1 : keys.val.length = here) (l2 : sets.val.length = here)
    (h : ∀ k < here, key k < c.covers.val.length ∧ keys.val[k]! = c.covers.val[key k]! ∧ sets.val[k]! = c.sets.val[key k]!) :
    firm.pads.streams L keys sets count ⦃ b v => RowsOf c L key here count.val b.val v.val ⦄ := by
  have e : padRows L keys.val sets.val count.val = (List.range here).map fun k => (List.range count.val).map (keyValue c L (key k)) := by
    refine List.ext_getElem (by simp [padRows, l1, l2]) fun k h1 h2 => ?_
    have hk : k < here := by simpa using h2
    obtain ⟨a, b, d⟩ := h k hk
    rw [getElem!_pos keys.val k (by omega)] at b
    rw [getElem!_pos sets.val k (by omega)] at d
    simp only [padRows, List.getElem_zipWith, List.getElem_map, List.getElem_range, keyValue, nats, b, d]
    rw [keyList, getElem!_pos (List.map _ c.covers.val) _ (by simpa using a), List.getElem_map, getElem!_pos c.covers.val _ a]
    congr 3
    exact (Residue.nats_get ..).symm
  exact spec_mono (S W L keys sets count hL (by omega) (by omega) hc) fun ⟨b, v⟩ r => by simpa only [RowsOf, ← e] using r
theorem RowsOf.at {key here count b v} (h : RowsOf c L key here count b v) :
    (L.«class» = .Bits → b.length = here ∧ ∀ k < here, nats (b[k]!).val = (List.range count).map (keyValue c L (key k))) ∧
    (L.«class» ≠ .Bits → v.length = here ∧ ∀ k < here, nats (v[k]!).val = (List.range count).map (keyValue c L (key k))) := by
  have get {ty} (x : List (alloc.vec.Vec (UScalar ty))) (e : x.map (nats ·.val) =
      (List.range here).map fun k => (List.range count).map (keyValue c L (key k))) :
      x.length = here ∧ ∀ k < here, nats (x[k]!).val = (List.range count).map (keyValue c L (key k)) := by
    have l : x.length = here := by simpa using congrArg List.length e
    refine ⟨l, fun k hk => ?_⟩
    have := congrArg (·[k]?) e
    simpa [hk, l] using this
  unfold RowsOf at h
  exact ⟨fun e => get b (by rw [if_pos e] at h; exact h.1), fun e => get v (by rw [if_neg e] at h; exact h.2)⟩
theorem wipe_rows {ty} (d : zeroize.DefaultIsZeroes (UScalar ty)) (h : ∃ z, d.coredefaultDefaultInst.default = ok z)
    (v : alloc.vec.Vec (alloc.vec.Vec (UScalar ty))) : alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize
      (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket d)) v ⦃ _ => True ⦄ := by
  obtain ⟨z, e⟩ := h
  exact spec_bind (Cover.wipe_each _ (fun a => spec_bind (Cover.wipe_each _ (fun _ => show d.coredefaultDefaultInst.default ⦃ _ ⦄ by
    rw [e]; exact (spec_ok _).2 trivial) _) fun _ _ => (spec_ok _).2 trivial) _) fun _ _ => (spec_ok _).2 trivial
theorem wipe_keys (a : Array (Array U8 32#usize) 4#usize) : Array.Insts.ZeroizeZeroize.zeroize (Array.Insts.ZeroizeZeroize 32#usize
    (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes)) a ⦃ _ => True ⦄ :=
  spec_bind (Cover.wipe_each _ (fun _ => spec_bind (Cover.wipe_each _ (fun _ => (spec_ok _).2 trivial) _) fun _ _ => (spec_ok _).2 trivial) _)
    fun _ _ => (spec_ok _).2 trivial

theorem fetch_spec (hc : Manned t c) (these : Slice Usize) (keys : Array (Array U8 32#usize) 4#usize) (sets : Array U32 4#usize)
    (h4 : these.val.length ≤ 4) (h : ∀ b ∈ these.val, b.val < c.sets.val.length) :
    bundle.firm.cover_loop0_loop0 ⟨0#usize, these.len⟩ c keys sets these ⦃ c' x y => c' = c ∧ ∀ k < these.val.length,
      x.val[k]! = c.covers.val[(nats these.val)[k]!]! ∧ y.val[k]! = c.sets.val[(nats these.val)[k]!]! ⦄ := by
  unfold bundle.firm.cover_loop0_loop0
  refine index_loop _ (fun n (z : Array (Array U8 32#usize) 4#usize × Array U32 4#usize) => ∀ k < n,
    z.1.val[k]! = c.covers.val[(nats these.val)[k]!]! ∧ z.2.val[k]! = c.sets.val[(nats these.val)[k]!]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' ⟨x, y⟩ hj e g
    have hj : j.val < these.val.length := by simpa using hj
    have lt := h _ (List.getElem_mem hj)
    have lx : x.val.length = 4 := x.property
    have ly : y.val.length = 4 := y.property
    simp only [bundle.firm.cover_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    step with cell_spec c.covers i (by rw [hc.covers.1, ei]; exact lt) as ⟨a, ea⟩
    step as ⟨i1, ei1⟩
    step with cell_spec c.sets i1 (by rw [ei1]; exact lt) as ⟨b, eb⟩
    step as ⟨x1, ex⟩
    step as ⟨y1, ey⟩
    refine ⟨_, rfl, fun k hk => ?_⟩
    dsimp only
    rw [ex, ey, Array.set_val_eq, Array.set_val_eq]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hk with q | rfl
    · have := g k q
      simpa only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (show j.val ≠ k by omega)] using this
    · rw [Residue.nats_get, getElem!_pos these.val _ hj, getElem!_pos (x.val.set ..) _ (by simp; omega),
        getElem!_pos (y.val.set ..) _ (by simp; omega), List.getElem_set_self, List.getElem_set_self, ea, eb, ei, ei1]
      exact ⟨rfl, rfl⟩
  · rintro it it' ⟨x, y⟩ e g
    simp only [bundle.firm.cover_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by simpa using g⟩

/-- What holds at the start and is kept by add_streams holds after all keys. -/
theorem groups_spec (W : Words64) (S : PadStreams) (hc : Manned t c) (hL : L.«class» ≠ .Large) (load : program.firm.Load)
    (order : alloc.vec.Vec Usize) (ws : alloc.vec.Vec U32) (count n : Usize) (hcount : count.val < 2 ^ 40)
    (ho : ∀ b ∈ order.val, b.val < c.sets.val.length) (hn : n.val = (order.val.length + 3) / 4) (I : ℕ → List U8 → store.Data → Prop)
    (hs : ∀ (first : Usize) here (b : Slice (alloc.vec.Vec U8)) (v : Slice (alloc.vec.Vec U32)) (held : Slice U8) sum,
      first.val + here ≤ order.val.length → RowsOf c L (fun k => (nats order.val)[first.val + k]!) here count.val b.val v.val →
      I first.val held.val sum → bundle.firm.add_streams (t, load.ask) (order.deref, ws.deref, first) (b, v) held sum ⦃ h s =>
        I (first.val + here) h.val s ⦄)
    (held : alloc.vec.Vec U8) (sum keys sets) (h0 : I 0 held.val sum) :
    bundle.firm.cover_loop0 load ⟨0#usize, n⟩ t c L sum order ws count held keys sets ⦃ s _ => ∃ h, I order.val.length h s ⦄ := by
  have L4 := lanes4
  have big : order.val.length ≤ Usize.max := order.property
  unfold bundle.firm.cover_loop0
  refine index_loop _ (fun f (z : Crew × store.Data × alloc.vec.Vec U8 × Array (Array U8 32#usize) 4#usize × Array U32 4#usize) =>
    z.1 = c ∧ I (min (4 * f) order.val.length) z.2.2.1.val z.2.1) _ _ _ _ (by simp) ⟨rfl, by simpa using h0⟩ ?_ ?_
  · rintro f it it' ⟨c', s, h, x, y⟩ hf nx ⟨g1, g3⟩
    dsimp only at g1 g3
    subst g1
    rw [min_eq_left (by omega)] at g3
    simp only [bundle.firm.cover_loop0.body, nx, bind_tc_ok]
    step as ⟨i3, e3⟩
    rw [L4] at e3
    step as ⟨rest, r1, r2⟩
    have lr : rest.val.length = order.val.length - 4 * f.val := by rw [r1, e3]; simp
    apply spec_bind (Pₘ := fun t : Slice Usize => t.val = (order.val.drop (4 * f.val)).take 4)
    · split
      · rw [spec_ok, ← e3, ← r1, List.take_of_length_le (by scalar_tac)]
      · step as ⟨t, t1, t2⟩
        rw [t1, r1, e3, L4]; simp [List.slice]
    intro these ht
    have lt : these.val.length = min 4 (order.val.length - 4 * f.val) := by simp [ht]
    have mem : ∀ b ∈ these.val, b.val < c'.sets.val.length := fun b hb => ho b (List.mem_of_mem_drop (List.mem_of_mem_take (ht ▸ hb)))
    step with fetch_spec hc these x y (by omega) mem as ⟨c1, x1, y1, e1, e2⟩
    subst e1
    have lc : these.len.val = these.val.length := by simp
    have lx : x1.val.length = 4 := x1.property
    have ly : y1.val.length = 4 := y1.property
    step as ⟨s1, a1, a2⟩
    step as ⟨s2, b1, b2⟩
    have a2 : s1.val.length = these.val.length := by simpa using a2
    have b2 : s2.val.length = these.val.length := by simpa using b2
    step with streams_spec (c := c1) (key := fun k => (nats order.val)[4 * f.val + k]!) W S hL s1 s2 count hcount (by omega) a2 b2 (fun k hk => by
      have at' : (nats these.val)[k]! = (nats order.val)[4 * f.val + k]! := by
        rw [Residue.nats_get these.val, Residue.nats_get order.val, ht]
        simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, if_pos (show k < 4 by omega)]
      rw [← at', ← (e2 k hk).1, ← (e2 k hk).2, a1, b1, hc.covers.1, Residue.nats_get, getElem!_pos these.val k hk]
      refine ⟨mem _ (List.getElem_mem hk), ?_, ?_⟩ <;> simp [List.slice, List.getElem!_eq_getElem?_getD, hk]) as ⟨b, v, hr⟩
    step as ⟨i5, e5⟩
    rw [L4] at e5
    simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, uncurry_apply_pair]
    step with hs i5 these.val.length b.deref v.deref h.slice s (by omega) (by rw [deref_val, deref_val, e5]; exact hr) (e5 ▸ g3) as ⟨h1, s', g⟩
    refine spec_bind (wipe_rows _ ⟨_, rfl⟩ b) fun _ _ => spec_bind (wipe_rows _ ⟨_, rfl⟩ v) fun _ _ => (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    rwa [show min (4 * (f.val + 1)) order.val.length = i5.val + these.val.length by omega]
  · rintro it it' ⟨c', s, h, x, y⟩ nx ⟨-, g3⟩
    simp only [bundle.firm.cover_loop0.body, nx, bind_tc_ok]
    rw [min_eq_right (by omega)] at g3
    exact (spec_ok _).2 ⟨_, rfl, _, g3⟩

end Refine.SeedEngineFirm.Proof.Vectors
