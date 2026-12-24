import NistP.Small.Aeneas.Layout.Split
import NistP.Small.Aeneas.Units
/-! # From the loops to Lays, and the negations -/
namespace NistP.Small.Aeneas.Layout
open _root_.Aeneas _root_.Aeneas.Std WP fastp Seam
open Isa (W)

/-- The build has assembly for this bit. -/
abbrev Has (bit : U32) : Prop := (arch.offered &&& bit != 0#u32) = true

theorem Inside.reads {D : Dump} {e} (h : Inside D e) : Reads D.form e := fun _ hj => (h _ (List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩)).2

/-- What the loops give for one entry. -/
def Tabling {C : Curve} (D : Dump) (X : Format C.p) (f : field.Field) (split : Bool) : Prop :=
  ∀ i < 4, ∀ k < tabs D i, ∀ (e size : Usize) (x n : machine.Run) (m : machine.Memory) (t : List U64) (s : Slice U64) (uv : ℕ → C.F),
    e.val < Seam.size D i k → (decide (i ≠ 0) = true → size.val % D.form.least = 0) → e.val < size.val → size.val ≤ 1024 → D.form.entry * size.val ≤ s.length → x.n.val = 1 → Reads D.form x.at.val → Reads D.form n.at.val →
    (∀ h < 2, X.rep D.form.entryClass (words (wl m.val) (D.form.element (source x n h))) (uv h)) → size.val = Seam.size D i k → Seam.words D i ≤ t.length → s.val = t.drop (at' D i k) →
    field.Field.table f m x n s e size (i ≠ 0) ⦃ s' => Post X D split i k e.val t s.val s'.val (uv 0) (uv 1) ⦄

theorem lays {C : Curve} {D : Dump} {X : Format C.p} {f split} (c : Sane D) (table : Tabling D X f split)
    (pick : ∀ x n size first m t, Call D x.at.val n.at.val x.n.val size.val first.val → D.form.entry * size.val ≤ t.length → field.Field.pick f m x n t size first ⦃ Goal X D x n size first m t ⦄)
    (halves : Seam.Halves X D split) : Lays C D X f split where
  table i hi k hk e size x n m t s u v he hz x1 _ hx hn ht hs hu hv := by
    obtain ⟨a, b, d, -⟩ := c.2.1 i hi k hk
    exact table i hi k hk e size x n m t s (fun h => if h = 0 then u else v) he (hz ▸ a) (hz ▸ he) (hz ▸ b) (by rw [Slice.length, hs, hz, List.length_drop]; unfold at' at d; omega) x1 (Inside.reads hx) (Inside.reads hn)
      (fun h hh => by interval_cases h; exacts [hu, hv]) hz ht hs
  pick x n size first m t h _ l := pick x n size first m t (c.call h) l
  halves := halves

theorem mask_val {s : U64} {odd : Prop} [Decidable odd] (h : s.bv = mask odd) : (s.val = 0 ∨ s.val = ones) ∧ (s.val = 0 ↔ ¬ odd) := by
  have : s.val = (mask odd).toNat := congrArg BitVec.toNat h
  unfold mask at this; split at this <;> simp [*, ones]

theorem Arith.negates {E L p} {inst : words.Element E L} {X : Format p} (A : Arith inst X) (total : ∀ a s, inst.EntryInst.negate a s ⦃ _ => True ⦄) : Negates X inst.EntryInst.negate := fun a s odd _ h => by
  obtain ⟨z, e, -⟩ := spec_imp_exists (total a s)
  rw [e, spec_ok]
  intro v r
  have := A.negate a s v (mask_val h).1 r
  rw [e, spec_ok] at this
  simpa [(mask_val h).2] using A.rises _ _ _ _ (Nat.zero_le 1) this

theorem total384 (z s) : p384.P384.Insts.FastpWordsEntry6.negate z s ⦃ _ => True ⦄ := by
  unfold p384.P384.Insts.FastpWordsEntry6.negate p384.P384.Insts.FastpWordsElement6.sub p384.add_p core.num.U64.wrapping_neg arch.opaque
  step with array_spec 6#usize core.marker.CopyU64 core.default.DefaultU64 p384.EntryP3846.negate.closure.Insts.CoreOpsFunctionFnTupleUsizeU64 (z, s) (fun _ _ => True) (spec_ok _ |>.2 trivial) (fun i hi => by
    simp only [p384.EntryP3846.negate.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call]; step*) as ⟨u, hu⟩
  step with array_spec 6#usize core.marker.CopyU64 core.default.DefaultU64 p384.EntryP3846.negate.closure_1.Insts.CoreOpsFunctionFnTupleUsizeU64 (z, s) (fun _ _ => True) (spec_ok _ |>.2 trivial) (fun i hi => by
    simp only [p384.EntryP3846.negate.closure_1.Insts.CoreOpsFunctionFnTupleUsizeU64.call]; step*) as ⟨v, hv⟩
  step*

theorem total521 (a s) : p521.P521.Insts.FastpWordsEntry9.negate a s ⦃ _ => True ⦄ := by
  unfold p521.P521.Insts.FastpWordsEntry9.negate
  refine spec_mono (array_spec 9#usize _ _ _ _ (fun _ _ => True) (spec_ok _ |>.2 trivial) fun i hi => ?_) fun _ _ => trivial
  simp only [p521.EntryP5219.negate.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call, p521.mask, p521.MASK58, bind_assoc]; step*

theorem pairs_negates {p} {X : Format p} (L : Usize) (up : Up X) (neg : ∀ l v, X.rep 0 l v → X.rep 1 (l.map Avx2.negated) (-v)) : Negates X (neon.Pairs.Insts.FastpWordsEntry.negate (L := L)) := fun a s odd _ h => by
  unfold neon.Pairs.Insts.FastpWordsEntry.negate
  refine spec_mono (array_spec L _ _ _ _ (fun j w => w.bv = pairs (g a.val j) s.bv) (spec_ok _ |>.2 trivial) fun i hi => ?_) fun z hz v r => ?_
  · simp only [neon.EntryPairsL.negate.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call]
    step*
    rw [g_get (by scalar_tac), ← i1_post]
    simp only [U64.bv, i3_post, i7_post, core.num.U64.wrapping_sub_bv_eq, UScalar.bv_or] at i2_post1 i4_post1 i5_post1 i6_post1 i8_post1 ⊢
    rw [i4_post1, i8_post1, i6_post1, i5_post1, i2_post1]; simp only [U64.bv] at h; rw [h, pairs, mask]; split
    · exact congrArg _ (shifted _)
    · simp
  · rw [← range_g (n := L.val) _ (by simp), List.map_congr_left fun j hj => (g_get (by simpa using hj)).trans ((getElem!_pos z.val j _).symm ▸ hz j (List.mem_range.1 hj)), h]
    rw [← range_g (n := L.val) _ (by simp)] at r
    unfold mask; split
    · simpa only [pairs_ones, List.map_map, Function.comp_def] using neg _ _ r
    · simpa only [pairs_zero] using up _ _ r

theorem singles_negates {p} {X : Format p} (L : Usize) (up : Up X) (neg : ∀ l v, X.rep 0 l v → X.rep 1 (l.map (0 - ·)) (-v)) : Negates X (neon.Singles.Insts.FastpWordsEntry.negate (L := L)) := fun a s odd _ h => by
  unfold neon.Singles.Insts.FastpWordsEntry.negate
  refine spec_mono (array_spec L _ _ _ _ (fun j w => w.bv = (g a.val j ^^^ s.bv) - s.bv) (spec_ok _ |>.2 trivial) fun i hi => ?_) fun z hz v r => ?_
  · simp only [neon.EntrySinglesL.negate.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call]
    step*
    rw [g_get (by scalar_tac), ← i1_post, core.num.U64.wrapping_sub_bv_eq]
    exact congrArg (· - s.bv) i2_post1
  · rw [← range_g (n := L.val) _ (by simp), List.map_congr_left fun j hj => (g_get (by simpa using hj)).trans ((getElem!_pos z.val j _).symm ▸ hz j (List.mem_range.1 hj)), h]
    rw [← range_g (n := L.val) _ (by simp)] at r
    have e (w : W) : (w ^^^ .allOnes 64) - .allOnes 64 = 0 - w := by rw [BitVec.xor_allOnes, show 0 - w = -w from BitVec.zero_sub w, BitVec.neg_eq_not_add, BitVec.sub_eq_add_neg]; rfl
    unfold mask; split
    · simpa only [e, List.map_map, Function.comp_def] using neg _ _ r
    · simpa using up _ _ r

variable {C : Curve} {D : Dump} {X : Format C.p} {f : field.Field} (c : Sane D)
include c

theorem lays_words {E L} (inst : words.Entry E L) (tb : field.Field.table f = words.table inst) (pk : field.Field.pick f = words.pick inst) {a} (hf : shape D.form = (L.val, 1, L.val, a, 4))
    (canon : ∀ a u, X.rep D.form.entryClass (wl a.val) u → inst.canonical a ⦃ z => X.rep 0 (wl z.val) u ⦄) (up : Up X) (neg : Negates X inst.negate) (halves : Seam.Halves X D false) :
    Lays C D X f false := by
  simp only [shape, Prod.mk.injEq] at hf
  refine lays c (fun i hi k hk e size x n m t s uv he a b d l x1 hx hn r hz ht hs => ?_) (fun x n size first m t k l => pk ▸ words_pick k l up inst hf.1.symm hf.2.2.1 hf.2.1 neg) halves
  rw [tb]
  exact spec_mono (words_table c.1 a b d l x1 hx hn r inst hf.1.symm hf.2.2.1 hf.2.1 hf.2.2.2.2 canon) fun s' h => hs ▸ Done.post c hi hk he ht (.inl rfl) (hz ▸ hs ▸ h)

theorem lays_mulx (o : Has system.Cpu.MULX) (hk' : f.kind = .Mulx521) (hf : shape D.form = (9, 1, 12, 18, 4)) (canon : ∀ a u, X.rep D.form.entryClass (wl a.val) u → p521.P521.Insts.FastpWordsEntry9.canonical a ⦃ z => X.rep 0 (wl z.val) u ⦄)
    (up : Up X) (neg : Negates X p521.P521.Insts.FastpWordsEntry9.negate) (halves : Seam.Halves X D false) : Lays C D X f false := by
  simp only [shape, Prod.mk.injEq] at hf
  refine lays c (fun i hi k hk e size x n m t s uv he a b d l x1 hx hn r hz ht hs => ?_) (fun x n size first m t k l => ?_) halves <;> simp only [field.Field.table, field.Field.pick, hk', arch.assembly.ASSEMBLY, lift, bind_tc_ok, massert, o, if_true]
  · exact spec_mono (mulx_table c.1 a b d l x1 hx hn r ⟨hf.1, hf.2.2.1, hf.2.1⟩ canon) fun s' h => hs ▸ Done.post c hi hk he ht (.inl rfl) (hz ▸ hs ▸ h)
  · exact mulx_pick k l up ⟨hf.1, hf.2.2.1, hf.2.1⟩ neg

theorem lays_ifma (L : Usize) (bias : Slice U64) (tb : ∀ m x n t e z s, field.Field.table f m x n t e z s = ifma.table L m x n t e s)
    (pk : ∀ m x n t z d, field.Field.pick f m x n t z d = ifma.pick_loop0 L { start := 0#usize, «end» := x.n } m x.at n t z d bias) {a} (hf : shape D.form = (L.val, 600, 1, a, 8)) (pos : 0 < L.val)
    (hb : bias.length = L.val) (small : ∀ w ∈ bias.val, w.val < 2 ^ 63) (up : Up X) (neg : ∀ l v, X.rep 0 l v → X.rep 1 (List.zipWith (· - ·) (wl bias.val) l) (-v))
    (halves : Seam.Halves X D false) : Lays C D X f false := by
  simp only [shape, Prod.mk.injEq] at hf
  refine lays c (fun i hi k hk e size x n m t s uv he a b d l x1 hx hn r hz ht hs => ?_) (fun x n size first m t k l => pk .. ▸ ifma_loop k l up L bias hf.1.symm ⟨by omega, hf.2.2.1, hf.2.1⟩ hb small neg) halves
  rw [tb]
  refine spec_mono (ifma_table c.1 a b d l x1 hx hn L hf.1.symm ⟨hf.2.2.2.2, hf.2.2.1, hf.2.1⟩) fun s' h => hs ▸ Done.post c hi hk he ht (.inl rfl) (hz ▸ hs ▸ Done.of_set (z := fun h j => g m.val (cell D.form (source x n h) j)) h fun j hj => ?_)
  simpa only [element_eq, words_g, Form.entryClass, hf.2.1, OfNat.ofNat_ne_one, false_and, if_false] using r j hj

/-- table copies words, and secret ones by halves. -/
theorem lays_split (tb : ∀ (e size : Usize) secret m (x n : machine.Run) (t : Slice U64), (secret = true → size.val % D.form.least = 0) → e.val < size.val → size.val ≤ 1024 → D.form.entry * size.val ≤ t.length → x.n.val = 1 →
      Reads D.form x.at.val → Reads D.form n.at.val → field.Field.table f m x n t e size secret ⦃ t' => Both D.form secret size.val e.val (held D.form m x n) t.val (2 * D.form.limbs) t'.val ⦄)
    (pick : ∀ x n size first m t, Call D x.at.val n.at.val x.n.val size.val first.val → D.form.entry * size.val ≤ t.length → field.Field.pick f m x n t size first ⦃ Goal X D x n size first m t ⦄)
    (down : ∀ l v, X.rep D.form.entryClass l v → X.rep 0 l v) (halves : Seam.Halves X D true) : Lays C D X f true := by
  refine lays c (fun i hi k hk e size x n m t s uv he a b d l x1 hx hn r hz ht hs => spec_mono (tb e size _ m x n s a b d l x1 hx hn) fun s' h => ?_) pick halves
  replace r h hh := down _ _ (r h hh)
  simp only [element_eq, words_g] at r
  rw [hs] at h ⊢
  unfold Both at h
  by_cases z : i = 0
  · subst z
    exact Done.post c hi hk he ht (.inr rfl) (hz ▸ Done.of_set h r)
  · rw [if_pos (by simpa), hz] at h
    exact Half.post c hi hk he ht z h (r 0 (by decide)) (r 1 (by decide))

theorem lays_avx2 (L : Usize) (hL : L = 8#usize ∨ L = 9#usize) (tb : ∀ m x n t e z s, field.Field.table f m x n t e z s = avx2.table L m x n t e s) (pk : field.Field.pick f = avx2.pick L)
    (hf : shape D.form = (L.val, 600, 1, 2 * L.val, 4)) (up : Up X) (neg : ∀ l v, X.rep 0 l v → X.rep 1 (l.map Avx2.negated) (-v)) (halves : Seam.Halves X D true) : Lays C D X f true := by
  have ⟨k1, k2, k3⟩ : D.form.limbs = L.val ∧ D.form.step = 600 ∧ D.form.unit = 1 := ⟨congrArg (·.1) hf, congrArg (·.2.1) hf, congrArg (·.2.2.1) hf⟩
  exact lays_split c (fun e size s m x n t a b d l x1 hx hn => tb .. ▸ avx2_table c.1 a b d l x1 hx hn L hL hf)
    (fun x n size first m t k l => pk ▸ avx2_pick k l up L k1.symm ⟨by rcases hL with rfl | rfl <;> simp [k1, k3], k3, k2⟩ neg) (fun _ _ r => by rwa [Form.entryClass, if_neg fun q => (show D.form.step ≠ 1 by omega) q.1] at r) halves

theorem lays_neon {E} {L : Usize} (inst : words.Entry E L) (hL : L = 6#usize ∨ L = 8#usize ∨ L = 9#usize) (tb : field.Field.table f = neon.table L) (pk : field.Field.pick f = words.pick inst)
    (hf : shape D.form = (L.val, 1, L.val, 2 * L.val, 8)) (down : ∀ l v, X.rep D.form.entryClass l v → X.rep 0 l v) (up : Up X) (neg : Negates X inst.negate) (halves : Seam.Halves X D true) : Lays C D X f true := by
  have ⟨k1, k2, k3⟩ : D.form.limbs = L.val ∧ D.form.step = 1 ∧ D.form.unit = L.val := ⟨congrArg (·.1) hf, congrArg (·.2.1) hf, congrArg (·.2.2.1) hf⟩
  exact lays_split c (fun e size s m x n t a b d l x1 hx hn => tb ▸ neon_table c.1 a b d l x1 hx hn L hL hf)
    (fun x n size first m t k l => pk ▸ words_pick k l up inst k1.symm k3 k2 neg) down halves

end NistP.Small.Aeneas.Layout
