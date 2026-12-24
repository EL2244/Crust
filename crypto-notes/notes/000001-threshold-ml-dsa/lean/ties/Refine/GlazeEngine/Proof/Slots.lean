import Refine.GlazeEngine.Proof.Place
import Refine.GlazeEngine.Proof.Table
/-! # Lists of slots, and the inverse roots -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GlazeEngine.Prog
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc glaze_engine Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Refine.MoulinUnaided.Wire (Abort Wide)
open _root_.Glaze.Game.OnEngine
open _root_.Glaze.Game.OnEngine.Sign _root_.Glaze.Game.OnEngine.Fresh

variable [X : glaze_engine.Ext] {r : Request} {R : Prog.Run} {p p' p'' : program.Program} {g : gates.Gates} {ls : List (Fresh × ℕ)} {h c d e : ℕ}
omit X in
theorem St.after (st : St r R p ls h c) (q : Quiet R p p' d) : St r R p' ls h (c + d) := by simpa using (st.quiet q).st
omit X in
theorem Quiet.then (a : Quiet R p p' c) (b : Quiet R p' p'' d) (le : c + d ≤ e) : Quiet R p p'' e := (a.trans b).weaken le (by simp)
omit X in
theorem St.room (st : St r R p ls h c) (hc : c + d < 2 ^ 31) : MoulinUnaided.Prog.Room p d := by have := st.size; unfold MoulinUnaided.Prog.Room; omega
omit X in
theorem St.unit (st : St r R p ls h c) : Prog.unit p = val r 1 := by rw [val_unit, Prog.unit, st.one]
omit X in
/-- A list of fresh values holds their forms, and does not wait. -/
theorem St.fresh (st : St r R p ls h c) (F : Fits r) {ws x} (hx : x.Used r.n) (a : At p ws r.A (addr r · x)) :
    Lanes r R p ws (·.x x) ∧ Rdys p ws := by
  have := a.base st.good.toFormed fun k hk => by have := addr_lt F hk hx; rw [st.one, oneOf]; omega
  exact ⟨this.1.congr fun k hk => (val_x F hk hx).symm, this.2⟩
omit X in
/-- The masks of the next line are unused. -/
theorem St.unused (st : St r R p ls h c) (F : Fits r) {ws m} (next : ls ++ line r m <+: order r) (a : At p ws r.A (addr r · m)) :
    Unused p ws r.A (addr r · m) := by
  have u := (line_at (V := R.vals) F next F.1).2.2.1
  refine ⟨a, fun k hk => st.layout.cts_eq ▸ addr_lt F hk u, fun k hk c => ?_, fun i hi j hj e => (addr_inj F hi hj u u e).1⟩
  obtain ⟨y, hy, e⟩ := st.used _ c
  exact (line_at (V := R.vals) F next hk).2.2.2 y hy e.symm

/-- A loop that lists the slot F k for each attempt k. -/
theorem slot_loop {A : Usize} {a : ℕ → ℕ} (F : Usize → Result Usize) (hF : ∀ k : Usize, k.val < A.val → F k ⦃ x => x.val = a k.val ⦄)
    (lt : ∀ k < A.val, a k < 2 ^ 31) (few : A.val < 2 ^ 31) (body : Span × alloc.vec.Vec U32 → Result (ControlFlow (Span × alloc.vec.Vec U32) (alloc.vec.Vec U32)))
    (hs : ∀ it it' k w, nextOf it = ok (some k, it') → body (it, w) = do
      let i ← F k; let x ← program.Wire.slot i; let w ← alloc.vec.Vec.push w x; ok (.cont (it', w)))
    (hd : ∀ it it' w, nextOf it = ok (none, it') → body (it, w) = ok (.done w)) :
    loop body (⟨0#usize, A⟩, alloc.vec.Vec.with_capacity U32 A) ⦃ l => nats l.val = (List.range A.val).map a ⦄ := by
  have big := usize_big
  refine index_loop _ (fun k (l : alloc.vec.Vec U32) => nats l.val = (List.range k).map a) _ _ _ _ (by simp)
    (by simp [nats, alloc.vec.Vec.with_capacity]) (fun i it it' l hi e hl => ?_) fun it it' l e hl => by rw [hd _ _ _ e]; exact spec.ret ⟨_, rfl, hl⟩
  rw [hs _ _ _ _ e]
  refine spec_bind (hF i hi) fun x hx => spec_bind (slot_spec (by have := lt _ hi; omega)) fun y hy => ?_
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by rw [(nats_range hl).1]; omega)) fun l' hl' => spec.ret ⟨l', rfl, ?_⟩
  rw [hl', List.range_succ, List.map_append, ← hl, nats, nats, List.map_append]
  simp only [List.map_singleton, hy, hx]
/-- The program lists the places of a fresh value. -/
theorem listed (st : St r R p ls h c) (F : Fits r) (hc : c + 2 ^ 17 < 2 ^ 31) {x} (hx : x.Used r.n) {l : alloc.vec.Vec U32}
    (hl : nats l.val = (List.range r.A).map (addr r · x)) : p.list l.deref ⦃ y => Quiet R p y.2 (2 ^ 17) ∧ At y.2 y.1 r.A (addr r · x) ⦄ := by
  obtain ⟨z1, z2⟩ := nats_range hl
  have := few F
  have dz : l.deref.val = l.val := by simp
  have one := (st.good.toFormed.den_base le_rfl).2.2
  refine spec_mono (list_spec st.good (l := l.deref) (fun w hw => ?_) (st.room (by rw [dz, z1]; omega))) ?_
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (dz ▸ hw)
    have := addr_lt F (z1 ▸ hi) hx
    rw [← getElem!_pos l.val i hi, z2 i (z1 ▸ hi)]; rw [st.one, oneOf] at one; omega
  rintro ⟨y, p1⟩ ⟨s1, h1⟩
  rw [dz, z1] at s1 h1
  exact ⟨s1.weaken (by omega) le_rfl, h1.congr z2⟩
omit X in
theorem addr_small (F : Fits r) {x} (hx : x.Used r.n) : ∀ k < r.A, addr r k x < 2 ^ 31 := fun k hk => by
  have := addr_lt F hk hx; have := F.2.2.1; omega

theorem new_inv (w : Wide) {pl far} (hp : PlacementIs r pl) (hn : r.n ≤ 23) (hf : far.val < Moulin.P ∧ (far.val : Fp) = r.far) :
    gates.Gates.new pl far ⦃ g => ∀ R p, Inv r R p 0 g ⦄ := by
  unfold gates.Gates.new
  rw [clone_eq, bind_tc_ok]
  refine spec_bind (table_spec w) fun a ha => spec.ret fun R p => ?_
  exact ⟨⟨hp, hn, hf, ha⟩, rfl, ⟨⟨rfl, rfl⟩, by simp⟩, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp⟩
variable (C : Core r g) (st : St r R p ls h c)
include C
theorem last_spec : g.last ⦃ i => i.val = last r ⦄ := by
  have := C.placed.chain; have := C.placed.fits.2.1
  unfold gates.Gates.last gates.TABLE_DONE last
  step as ⟨i, hi⟩
  step with core.cmp.Ord.max.trait_default_Usize.spec as ⟨j, hj⟩
  rw [hj]; simp only [core.cmp.impls.OrdUsize.max]; split <;> scalar_tac
theorem number_spec {s} (hs : signOf s ∈ signs r.n) : g.number s ⦃ i => i.val = signNo r (signOf s) ⦄ := by
  have := C.placed.chain; have := C.short
  unfold gates.Gates.number
  cases s <;> simp only [signOf, signNo, bit_mem_signs, index_mem_signs] at hs ⊢
  · exact spec.ret rfl
  · step as ⟨j, hj⟩; omega
theorem sign_at_spec {i : Usize} (hi : i.val < r.n + 7) : g.sign_at i ⦃ s => signOf s ∈ signs r.n ∧ signNo r (signOf s) = i.val ⦄ := by
  have := C.placed.chain
  unfold gates.Gates.sign_at
  split
  · exact spec.ret ⟨by simp only [signOf, bit_mem_signs]; scalar_tac, rfl⟩
  · step as ⟨j, hj⟩
    simp only [signOf, signNo, index_mem_signs]; scalar_tac
include st
section
variable (hc : c + 2 ^ 17 < 2 ^ 31)
include hc
theorem keys_at (later : Bool) {l : Usize} (hl : l.val < 3) :
    g.keys p later l ⦃ y => Quiet R p y.2 (2 ^ 17) ∧ At y.2 y.1 r.A (addr r · (key later l.val)) ⦄ := by
  have F := C.placed.fits; have A := C.placed.attempts; have := few F
  unfold gates.Gates.keys gates.Gates.keys_loop
  refine spec_bind (slot_loop (g.place.key · later l) (fun k hk => key_spec C.placed (A ▸ hk) later hl) (A ▸ addr_small F (x := key later l.val) hl) (by omega) _
    (fun _ _ _ _ e => by simp only [gates.Gates.keys_loop.body, e, bind_tc_ok]; rfl) fun _ _ _ e => by
      simp only [gates.Gates.keys_loop.body, e, bind_tc_ok]; rfl) fun v hv => listed st F hc (x := key later l.val) hl (A ▸ hv)
theorem sources_at {s} (hs : signOf s ∈ signs r.n) :
    g.sources p s ⦃ y => Quiet R p y.2 (2 ^ 17) ∧ At y.2 y.1 r.A (addr r · (source (signOf s))) ⦄ := by
  have F := C.placed.fits; have A := C.placed.attempts; have := few F
  unfold gates.Gates.sources gates.Gates.sources_loop
  refine spec_bind (slot_loop (g.place.sign s) (fun k hk => sign_spec C.placed (A ▸ hk) hs) (A ▸ addr_small F (x := source _) hs) (by omega) _
    (fun _ _ _ _ e => by simp only [gates.Gates.sources_loop.body, e, bind_tc_ok]; rfl) fun _ _ _ e => by
      simp only [gates.Gates.sources_loop.body, e, bind_tc_ok]; rfl) fun v hv => listed st F hc (x := source _) hs (A ▸ hv)
theorem twins_at {s} {j : Usize} (hs : (twin (signOf s) j.val).Used r.n) :
    g.twin p s j ⦃ y => Quiet R p y.2 (2 ^ 17) ∧ At y.2 y.1 r.A (addr r · (twin (signOf s) j.val)) ⦄ := by
  have F := C.placed.fits; have A := C.placed.attempts; have := few F
  unfold gates.Gates.twin gates.Gates.twin_loop
  refine spec_bind (slot_loop (g.place.twin s j) (fun k hk => twin_spec C.placed (A ▸ hk) hs) (A ▸ addr_small F hs) (by omega) _
    (fun _ _ _ _ e => by simp only [gates.Gates.twin_loop.body, e, bind_tc_ok]; rfl) fun _ _ _ e => by
      simp only [gates.Gates.twin_loop.body, e, bind_tc_ok]; rfl) fun v hv => listed st F hc hs (A ▸ hv)
/-- The next inverse roots. -/
theorem roots_at {s n} (hs : signOf s ∈ signs r.n) (hn : signNo r (signOf s) = n) (a : Roots r R p g n) : g.roots p s ⦃ y =>
    Quiet R p y.2.2 (2 ^ 17) ∧ Roots r R y.2.2 y.2.1 (n + 1) ∧ y.2.1 = { g with inverses := y.2.1.inverses, stored := y.2.1.stored } ∧
      (y.1 = true ↔ ∀ k < r.A, root (Function.uncurry (squares r R.vals) (r.square k (signOf s))) ≠ 0) ⦄ := by
  have F := C.placed.fits; have A := C.placed.attempts; have := few F; have big := usize_big
  have short : n < 30 := by have := C.short; rw [← hn]; cases s <;> simp only [signOf, signNo, bit_mem_signs, index_mem_signs] at hs ⊢ <;> omega
  choose! i hi using fun k (hk : k < r.A) => square_at (V := R.vals) F hk hs
  unfold gates.Gates.roots gates.Gates.roots_loop0 gates.Gates.roots_loop1
  refine spec_bind (Pₘ := fun y => y.1 = p ∧ Fps y.2.val r.A fun k => R.vals (i k)) ?_ ?_
  · refine index_loop _ (fun k (l : alloc.vec.Vec U64) => Fps l.val k fun k => R.vals (i k)) _ _ _ _ (by simp)
      ⟨by simp [alloc.vec.Vec.with_capacity], by simp⟩ (fun k it it' l hk e hl => ?_) fun it it' l e hl => ?_
    · rw [A] at hk
      obtain ⟨j, hj, ej⟩ := joined F (paired_self hs) k hk
      simp only [gates.Gates.roots_loop0.body, e, bind_tc_ok]
      refine spec_bind (sign_spec C.placed hk hs) fun x hx => spec_bind (square_spec st.layout (p := j) (hx ▸ hj)) fun y hy => ?_
      refine spec_bind (opened_product_spec st.good.toFormed st.layout (by rw [st.heard, shownAt, List.length_map]; omega)
        (i := i k) (by rw [hy, hx, ← ej]; exact (hi k hk).1)) fun f hf => ?_
      refine spec_bind (alloc.vec.Vec.push_spec _ _ (by rw [hl.1]; omega)) fun l' hl' => spec.ret ⟨l', rfl, by simp [hl', hl.1], fun j hj => ?_⟩
      rw [hl']
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
      · rw [prefix_get (List.prefix_append ..) (hl.1 ▸ c)]; exact hl.2 j c
      · simpa [← hl.1] using hf
    · simp only [gates.Gates.roots_loop0.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, rfl, A ▸ hl⟩
  rintro ⟨_, v⟩ ⟨rfl, hv⟩
  refine spec_bind (inverse_roots_spec (s := v.deref) (by simpa using hv)) fun u hu => ?_
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ ∀ k < r.A, invRoot (R.vals (i k)) ≠ 0) ?_ fun b hb => ?_
  · refine index_loop _ (fun k (b : Bool) => b = true ↔ ∀ j < k, invRoot (R.vals (i j)) ≠ 0) _ _ _ _ (by simp) (by simp)
      (fun k it it' b hk e hb => ?_) fun it it' b e hb => ?_
    · rw [A] at hk
      simp only [gates.Gates.roots_loop1.body, e, bind_tc_ok]
      refine spec_bind (vec_read _ (hu.1 ▸ hk)) fun f hf => ?_
      have ne : core.cmp.PartialEq.ne.trait_default moulin_core.field.Fp.Insts.CoreCmpPartialEqFp f moulin_core.field.Fp.ZERO =
          ok (!decide (f = moulin_core.field.Fp.ZERO)) := by
        simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq]
      have w : Word f (invRoot (R.vals (i k))) := hf ▸ hu.2 k hk
      have z : f = moulin_core.field.Fp.ZERO ↔ invRoot (R.vals (i k)) = 0 :=
        ⟨fun e => (fp_word w).symm.trans (e ▸ fp_word fp_zero), fun e => UScalar.eq_of_val_eq ((e ▸ w).trans fp_zero.symm)⟩
      rw [ne, bind_tc_ok]
      refine spec.ret ⟨_, rfl, ?_⟩
      simp only [Bool.and_eq_true, hb, Bool.not_eq_true', decide_eq_false_iff_not, z, Nat.forall_lt_succ_right, ne_eq]
    · simp only [gates.Gates.roots_loop1.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, A ▸ hb⟩
  have inv : Fps u.val r.A fun k => (wires r R.vals k).inv (signOf s) := hu.congr fun k hk => (hi k hk).2.1.symm
  refine spec_bind (store_spec st.good (s := u.deref) (by simpa using inv) (st.room (by omega))) ?_
  rintro ⟨x, p1⟩ ⟨s1, h1⟩
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by rw [a.lengths.2]; omega)) fun v1 e1 => ?_
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by rw [a.lengths.1]; omega)) fun v2 e2 => spec.ret ⟨s1.weaken (by omega) le_rfl, ?_, rfl,
    hb.trans (forall₂_congr fun k hk => (hi k hk).2.2.symm)⟩
  have b := a.mono s1.toLater
  refine ⟨⟨by simp [e2, a.lengths.1], by simp [e1, a.lengths.2]⟩, fun t ht lt => ?_⟩
  dsimp only
  rw [e1, e2]
  rcases Nat.lt_succ_iff_lt_or_eq.1 lt with c | c
  · rw [List.getElem?_append_left (a.lengths.1 ▸ c), List.getElem?_append_left (a.lengths.2 ▸ c)]; exact b.each t ht c
  · obtain rfl : t = signOf s := by
      rw [← hn] at c
      rcases t with i | i <;> cases s <;> simp only [signOf, signNo, bit_mem_signs, index_mem_signs, bit.injEq, index.injEq, reduceCtorEq] at * <;> omega
    rw [c, List.getElem?_append_right a.lengths.1.le, List.getElem?_append_right a.lengths.2.le, a.lengths.1, a.lengths.2, Nat.sub_self]
    exact ⟨⟨u, rfl, inv⟩, x, rfl, h1⟩
end
end Refine.GlazeEngine.Prog
