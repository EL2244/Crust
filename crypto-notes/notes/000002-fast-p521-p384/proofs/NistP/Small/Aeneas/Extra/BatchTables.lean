import NistP.Small.Aeneas.Extra.BatchPairs
/-! # The tables of a group -/
namespace NistP.Small.Aeneas
variable [Routines]
open _root_.Aeneas _root_.Aeneas.Std Result WP fastp NistP.SmallBase Finset Batch Expect.Batch
variable {C : Curve} {K : Kit C} {L : Usize} {p : curve.public.Plan} {words : Slice U64}

theorem Kitted.sizes (k : Kitted K L p words) : K.D.form.size = C.bytes ∧ K.D.form.bits = C.bits ∧ (side K.D.consts = 3 ∧ strip K.D.consts = 96 ∨ side K.D.consts = 4 ∧ strip K.D.consts = 88) := by
  have o := k.good.ok.of false
  have b : K.D.form.bits = C.bits := o.bits
  refine ⟨o.size, b, ?_⟩
  show K.D.form.bits / 128 = 3 ∧ stripOf K.D.form.bits = 96 ∨ K.D.form.bits / 128 = 4 ∧ stripOf K.D.form.bits = 88
  rw [b]; rcases k.curve with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] <;> decide

/-- Flagged, with the powers of F at 1 -/
def Begun' (K : Kit C) (m : machine.Memory) (off met : C.F) : Prop := Flagged K m off met ∧ El K m (tight K.D) 4 1 ∧ El K m (tight K.D) 5 1
def headsAt (K : Kit C) (m : machine.Memory) (hs : List (C.F × C.F)) : Prop := Els K m (tight K.D) (32 + 5 * strip K.D.consts) (33 + 5 * strip K.D.consts + 12 * side K.D.consts) hs

theorem heads_run (k : Kitted K L p words) {m off met} (h : Begun' K m off met) (hb : slotOf m 20 = K.D.b) {j : Usize} (hj : j.val = 10) {tb : Slice U64} {a b out : Slice U8} (la : 4032 ≤ a.length) (lo : out.length = 0)
    (y : ℕ → ℕ) (hy : ∀ i < 14 * side K.D.consts, beNat (bl ((a.val.drop (72 * i)).take C.bytes)) = y i ∧ y i < C.p) :
    curve.public.Plan.run p words j m tb (a, b) out ⦃ r => ∃ (off' z : C.F) (hs : List (C.F × C.F)), hs.length = 12 * side K.D.consts ∧ (off' = 0 ↔ off = 0 ∧ ∀ q ∈ Batch.coords C y (7 * side K.D.consts), q.2 ^ 2 = Curve.rhs q.1) ∧
      (∀ T, Plain T (7 * side K.D.consts) (Batch.coords C y (7 * side K.D.consts)) → z ≠ 0 → Headed (side K.D.consts) T hs) ∧ Begun' K r.2.1 off' (met * z) ∧ headsAt K r.2.1 hs ⦄ := by
  obtain ⟨s1, s2, s3⟩ := k.sizes
  have by' : C.bytes ≤ 72 := by rcases k.curve with e | e <;> omega
  have la : 4032 ≤ a.val.length := la
  let ι (i : ℕ) : List ℕ := if i = 13 then [K.D.b] else if i = 30 then [off.val] else if i = 31 then [met.val] else values (bl ((a.val.drop (72 * (i - 100))).take C.bytes))
  have at' (i) : ι (100 + i) = values (bl ((a.val.drop (72 * i)).take C.bytes)) := by simp only [ι]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
  have use r (s : Says C K.D.consts ι 53 r) := (show Batch.Says C K.D.consts ι 3 r from s) y (off, met) (by show side K.D.consts ∈ _; simp; omega)
    (fun i hi => ⟨_, at' i, by have : i < 14 * side K.D.consts := hi
                               simp [bl]; omega, (hy i hi).1⟩) (fun i hi => (hy i hi).2) rfl ⟨rfl, rfl⟩
  have pe : (K.D.run 53).prog = K.D.extras.getD j.val [] := by
    rw [hj]; show K.D.batches.getD 3 [] = _
    unfold Dump.batches; split <;> simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne]
  refine spec_mono (batch_items (bef := .number 3 :: .element 12 1 30 :: .element 13 1 31 :: Dump.both) (aft := .element 12 1 30 :: .element 13 1 31 :: pairItems (tight K.D) (32 + 5 * strip K.D.consts) (33 + 5 * strip K.D.consts + 12 * side K.D.consts) (12 * side K.D.consts) 1000)
    (kp := Dump.both ++ [Dump.Item.element 4 1 0, .element 5 1 0]) k.fine k.plan (k.further.runs 53 (by decide)) (by omega) pe (pe ▸ hj ▸ (k.filled 10 (by decide)).resolve_right (by omega))
    ⟨rfl, rfl, rfl, List.append_assoc .., rfl, (List.append_nil _).trans (List.append_nil _), rfl⟩ ι h.1.constant (show 72 * (14 * side K.D.consts) ≤ a.val.length by omega) (Nat.zero_le _) lo ?_ ?_
    (fun c => by obtain ⟨_, _, _, -, -, -, e⟩ := use [] (c _); cases e)) ?_
  · simp only [Dump.both, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, In]
    exact ⟨congrArg ([·]) hb.symm, by simpa [ι] using h.1.off, by simpa [ι] using h.1.met, by simpa using h.1.zero, by simpa using h.1.one⟩
  · refine List.forall_mem_append.2 ⟨List.forall_mem_flatMap.2 fun i hi => ?_, nofun⟩
    have hi : i < 14 * side K.D.consts := List.mem_range.1 hi
    refine inner_given (a := 9 * i) (congrArg (· + _) (words_length ..)) (show 8 * (9 * i) + K.D.form.size ≤ 72 * (14 * side K.D.consts) by omega) (show 72 * (14 * side K.D.consts) ≤ _ by omega) ?_
    rw [at', s1, show 8 * (9 * i) = 72 * i by omega]
  · rintro r ⟨l, s, c, v, ⟨u, _, rfl, e1, w, _, rfl, e2, o⟩, sy⟩
    obtain ⟨hs', -, rfl, e3⟩ := out_both o
    obtain ⟨off', z, hs, n, q1, q2, e⟩ := use _ sy
    rw [List.length_eq_zero_iff.1 (show r.2.2.val.length = 0 from l.trans lo)] at e
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (u, w) = (off', met * z) ∧ hs' = hs := List.cons.inj (listed_inj (a := (u, w) :: hs') (List.cons.inj e).2)
    exact ⟨_, z, _, n, q1, q2, ⟨⟨c, s.fixed (n := 0) (by simp [Dump.both]) h.1.zero, s.fixed (n := 1) (by simp [Dump.both]) h.1.one, e1, e2⟩, s.elem (c := 1) (h := 0) (by simp) h.2.1, s.elem (c := 1) (h := 0) (by simp) h.2.2⟩, e3⟩

theorem table_run (k : Kitted K L p words) {m off met hs} (h : Begun' K m off met) (hh : headsAt K m hs) (n : hs.length = 12 * side K.D.consts) {i} (hi : strip K.D.consts * i < 64 * side K.D.consts) {j : Usize} (hj : j.val = 11 + i) :
    curve.public.Plan.step p words j m ⦃ r => ∃ (z : C.F) (l : List (C.F × C.F)), l.length = min (strip K.D.consts) (64 * side K.D.consts - strip K.D.consts * i) ∧
      (∀ T, Headed (side K.D.consts) T hs → z ≠ 0 → Plain (fun e => entryAt T (strip K.D.consts * i + e)) l.length l) ∧ Begun' K r off (met * z) ∧ headsAt K r hs ∧ ElsIn K r K.D.form.entryClass K.D.form.entryClass 32 (32 + strip K.D.consts) l ⦄ := by
  obtain ⟨s1, s2, s3⟩ := k.sizes
  have i3 : i < 3 ∧ (i = 2 → C.bits = 521) := by
    rcases s3 with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [a, b] at hi
    · exact ⟨by omega, by omega⟩
    · exact ⟨by omega, fun _ => k.curve.elim (fun e => by rw [side, show K.D.consts.bits = C.bits from s2, e.1] at a; cases a) (·.1)⟩
  let ι (e : ℕ) : List ℕ := if e = 31 then [met.val] else (Batch.listed hs).getD (e - 1000) [0]
  have P : Pairs ι 1000 hs := fun e he => by
    simp only [Paired, ι, if_neg (show 1000 + 2 * e ≠ 31 by omega), if_neg (show 1000 + (2 * e + 1) ≠ 31 by omega), Nat.add_sub_cancel_left, Nat.add_assoc]
    exact Batch.listed_at he
  have use r (s : Says C K.D.consts ι (54 + i) r) : ∃ (z : C.F) (l : List (C.F × C.F)), l.length = min (strip K.D.consts) (64 * side K.D.consts - strip K.D.consts * i) ∧
      (∀ T, Headed (side K.D.consts) T hs → z ≠ 0 → Plain (fun e => entryAt T (strip K.D.consts * i + e)) (min (strip K.D.consts) (64 * side K.D.consts - strip K.D.consts * i)) l) ∧ r = [0] :: [(met * z).val] :: Batch.listed l := by
    have g : side K.D.consts ∈ [3, 4] := by simp; omega
    obtain ⟨i3, -⟩ := i3
    interval_cases i <;> exact s met hs g hi rfl n P
  have pe : (K.D.run (54 + i)).prog = K.D.extras.getD j.val [] := by
    rw [hj, show (K.D.run (54 + i)).prog = K.D.batches.getD (4 + i) [] by obtain ⟨i3, -⟩ := i3; interval_cases i <;> rfl]
    unfold Dump.batches
    split <;> rename_i c
    · rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega)]; simp [List.getD_eq_getElem?_getD, show 4 + i < 12 by omega, show 7 + (4 + i) = 11 + i by omega]
    · simp [List.getD_eq_getElem?_getD, show 4 + i < 12 by omega, show 7 + (4 + i) = 11 + i by omega]
  have it : Itemized K.D (K.D.run (54 + i)) (.element 13 1 31 :: Dump.both ++ pairItems (tight K.D) (32 + 5 * strip K.D.consts) (33 + 5 * strip K.D.consts + 12 * side K.D.consts) (12 * side K.D.consts) 1000)
      (.element 13 1 31 :: (List.range (min (strip K.D.consts) (64 * side K.D.consts - strip K.D.consts * i))).flatMap fun j => [.element (32 + j) K.D.form.entryClass 0, .element (32 + strip K.D.consts + j) K.D.form.entryClass 0])
      (.element 12 1 30 :: (Dump.both ++ [.element 4 1 0, .element 5 1 0]) ++ pairItems (tight K.D) (32 + 5 * strip K.D.consts) (33 + 5 * strip K.D.consts + 12 * side K.D.consts) (12 * side K.D.consts) 1000) [] ∧
      (K.D.run (54 + i)).in0 = 0 ∧ (K.D.run (54 + i)).in1 = 0 ∧ (K.D.run (54 + i)).out = 0 := by
    obtain ⟨i3, -⟩ := i3
    interval_cases i <;> exact ⟨⟨rfl, rfl, rfl, (List.append_nil _).symm, rfl, (List.append_nil _).trans (List.append_nil _), rfl⟩, rfl, rfl, rfl⟩
  refine plan_step fun t a b out lo => spec_mono (batch_items k.fine k.plan (k.further.runs (54 + i) (by simp [further]; omega)) (by omega) pe
    (pe ▸ hj ▸ (k.filled (11 + i) (by simp; omega)).resolve_right (by omega)) it.1 ι h.1.constant (it.2.1 ▸ Nat.zero_le _) (it.2.2.1 ▸ Nat.zero_le _) (by rw [it.2.2.2]; simp [lo]) ?_ nofun
    (fun c => by obtain ⟨_, _, -, -, e⟩ := use [] (c _); cases e)) ?_
  · simp only [Dump.both, List.cons_append, List.nil_append, List.forall_mem_cons, In]
    exact ⟨by simpa [ι] using h.1.met, by simpa using h.1.zero, by simpa using h.1.one, fun a ha => in_pairs hh P a (by rwa [n])⟩
  · rintro r ⟨l, s, c, v, ⟨w, _, rfl, e2, o⟩, sy⟩
    obtain ⟨l', -, rfl, e3⟩ := out_both o
    obtain ⟨z, l, q1, q2, e⟩ := use _ sy
    rw [List.length_eq_zero_iff.1 (show r.2.2.val.length = 0 from Eq.trans ‹r.2.2.length = _› (congrArg List.length lo))] at e
    obtain ⟨e, e'⟩ := List.cons.inj (List.cons.inj e).2
    obtain rfl := ZMod.val_injective _ (List.cons.inj e).1
    obtain rfl := listed_inj e'
    exact ⟨z, _, q1, q1 ▸ q2, ⟨⟨c, s.fixed (n := 0) (by simp [Dump.both]) h.1.zero, s.fixed (n := 1) (by simp [Dump.both]) h.1.one, s.elem (c := 1) (h := 30) (by simp) h.1.off, e2⟩,
      s.elem (c := 1) (h := 0) (by simp) h.2.1, s.elem (c := 1) (h := 0) (by simp) h.2.2⟩, s.els (h := 1000) (by rw [n]; exact List.subset_append_right ..) hh, e3⟩

omit [Routines] in
theorem TABLES_val' : curve.public.TABLES ⦃ r => r.val = 11 ⦄ := by unfold curve.public.TABLES; step*
omit [Routines] in
theorem HEADS_val' : curve.public.HEADS ⦃ r => r.val = 10 ⦄ := by unfold curve.public.HEADS; step*
theorem side_spec (k : Kitted K L p words) : curve.public.side p.f ⦃ r => r.val = side K.D.consts ⦄ := by
  unfold curve.public.side; step*; rw [k.plan.field, k.fine.bits] at *; assumption
theorem band_spec (k : Kitted K L p words) : curve.public.band p.f ⦃ r => r.val = strip K.D.consts ⦄ := by
  have e : p.f.bits.val = K.D.form.bits := by rw [k.plan.field, k.fine.bits]
  unfold curve.public.band
  rw [show strip K.D.consts = if K.D.form.bits = 521 then 88 else 96 from rfl, ← e]
  split <;> rename_i c
  · simp [c]
  · rw [if_neg (show ¬ p.f.bits.val = 521 from fun q => c (UScalar.eq_of_val_eq q))]; simp
theorem part_spec (k : Kitted K L p words) (i n : Usize) (h : i.val < 6) : curve.public.part p.f i n ⦃ r => r.at.val = 32 + strip K.D.consts * i.val ∧ r.n = n ⦄ := by
  have := k.sizes.2.2
  unfold curve.public.part comb.run curve.public.BANDS_AT
  step with band_spec k as ⟨b, hb⟩
  have : b.val * i.val ≤ 96 * 6 := Nat.mul_le_mul (by omega) h.le
  step*

omit [Routines] in
theorem front_spec {N : Usize} (a : Std.Array U8 N) (h : L.val ≤ N.val) : core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a { «end» := L }
    ⦃ y => y.1.length = L.val ∧ ∀ s : Slice U8, s.length = L.val → (y.2 s).val.take L.val = s.val ⦄ := by
  unfold core.array.Array.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ⟨L⟩ a.to_slice (by simpa using h)) fun ⟨s, back⟩ ⟨_, b, c⟩ => (spec_ok _).2 ⟨b, fun t e => ?_⟩
  have e : t.val.length = L.val := e
  have l : (back t).val.length = N.val := by rw [c]; simp [List.setSlice!]
  simp only [Array.from_slice, dif_pos l, Array.from_val, c]
  simp [List.setSlice!, e, h]

theorem bytes_spec (k : Kitted K L p words) {c x} {claims : Slice (curve.public.Claim L)} {t} (T : Toothed C c x claims t) (i n : Usize) (hi : i.val ≤ 24) (hn : n.val ≤ 28) (b : Std.Array (Std.Array U8 72#usize) 56#usize) :
    curve.public.Plan.tables_loop0 { start := 0#usize, «end» := n } t claims i b ⦃ r => ∀ j < 2 * n.val, beNat (bl ((r.val[j]!).val.take L.val)) = x (c.tooth (7 * i.val + j / 2) + j % 2) ∧ x (c.tooth (7 * i.val + j / 2) + j % 2) < C.p ⦄ := by
  have le : L.val ≤ 72 := by have := k.size; rcases k.curve with e | e <;> omega
  unfold curve.public.Plan.tables_loop0
  apply range_loop (fun n (r : Std.Array (Std.Array U8 72#usize) 56#usize) => ∀ j < 2 * n, beNat (bl ((r.val[j]!).val.take L.val)) = x (c.tooth (7 * i.val + j / 2) + j % 2) ∧ x (c.tooth (7 * i.val + j / 2) + j % 2) < C.p) (by simp) (by simp)
  · intro j r w _ hj e inv
    simp only [curve.public.Plan.tables_loop0.body, e, bind_tc_ok]
    step as ⟨u, hu⟩; step as ⟨v, hv⟩
    step with T.point v (by omega) as ⟨a, a1, a2, a3, a4⟩
    have := a.property
    step as ⟨i3, e3⟩; step as ⟨b0, back0, _, f0⟩
    refine spec_bind (front_spec b0 le) fun ⟨s, g0⟩ ⟨l0, k0⟩ => ?_
    step as ⟨x0, ex0⟩; step as ⟨s1, es1⟩; step as ⟨s2, es2⟩; step as ⟨i4, e4⟩; step as ⟨b1, back1, _, f1⟩
    refine spec_bind (front_spec b1 le) fun ⟨s', g1⟩ ⟨l1, k1⟩ => ?_
    step as ⟨x1, ex1⟩; step as ⟨s4, es4⟩; step as ⟨s5, es5⟩
    refine ⟨_, rfl, fun q hq => ?_⟩
    have lw := w.property
    have z0 : beNat (bl ((g0 s2).val.take L.val)) = x (c.tooth v.val) := by rw [k0 s2 (by simp [es2, es1]), ← a1, es2, es1, ex0]; simp [half, List.getElem?_eq_getElem (show 0 < a.val.length by scalar_tac)]
    have z1 : beNat (bl ((g1 s5).val.take L.val)) = x (c.tooth v.val + 1) := by rw [k1 s5 (by simp [es5, es4]), ← a2, es5, es4, ex1]; simp [half, List.getElem?_eq_getElem (show 1 < a.val.length by scalar_tac)]
    simp only [f0, f1, Array.set_val_eq, e4, e3, List.getElem!_eq_getElem?_getD] at inv ⊢
    rcases (show q < 2 * j.val ∨ q = 2 * j.val ∨ q = 2 * j.val + 1 by omega) with d | rfl | rfl
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]; exact inv q d
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by scalar_tac), show 7 * i.val + 2 * j.val / 2 = v.val by omega, show 2 * j.val % 2 = 0 by omega]; exact ⟨z0, a3⟩
    · rw [List.getElem?_set_self (by simp; scalar_tac), show 7 * i.val + (2 * j.val + 1) / 2 = v.val by omega, show (2 * j.val + 1) % 2 = 1 by omega]; exact ⟨z1, a4⟩
  · intro r w e inv
    simpa [curve.public.Plan.tables_loop0.body, e] using inv

/-- The room begins with the entries l. -/
def Laid (K : Kit C) (t : Slice U64) (l : List (C.F × C.F)) : Prop := ∀ e (h : e < l.length), Roomed K t.val e l[e]

theorem Laid.append (k : Kitted K L p words) {t t' : Slice U64} {a b} (h : Laid K t a) (e : t'.val.take (K.D.form.entry * a.length) = t.val.take (K.D.form.entry * a.length))
    (n : ∀ j (h : j < b.length), Roomed K t'.val (a.length + j) b[j]) : Laid K t' (a ++ b) := fun i hi => by
  rw [List.getElem_append]
  split <;> rename_i c
  · have w (s) (hs : s + K.D.form.limbs ≤ K.D.form.entry * a.length) : Small.words (wl t'.val) (List.range' s K.D.form.limbs) = Small.words (wl t.val) (List.range' s K.D.form.limbs) :=
      List.map_congr_left fun q hq => by
        have := congrArg (·[q]?) e
        simp only [List.getElem?_take, show q < K.D.form.entry * a.length by have := List.mem_range'_1.1 hq; omega, if_true] at this
        simp [wl, List.getD_eq_getElem?_getD, this]
    have := Nat.mul_le_mul_left K.D.form.entry (Nat.succ_le_of_lt c)
    have := k.twice
    rw [Nat.mul_succ] at *
    rw [Roomed, w _ (by omega), w _ (by omega)]; exact h i c
  · have := n (i - a.length) (by simp at hi; omega)
    rwa [Nat.add_sub_cancel' (by omega)] at this

theorem strips_spec (k : Kitted K L p words) {m off met hs} (h : Begun' K m off met) (hh : headsAt K m hs) (n : hs.length = 12 * side K.D.consts) {t : Slice U64} (lt : 33792 ≤ t.length) {l} (hl : Laid K t l)
    (i j : Usize) (li : l.length = 64 * i.val) (few : i.val + side K.D.consts ≤ 24) (hj : strip K.D.consts * j.val < 64 * side K.D.consts + strip K.D.consts) :
    curve.public.Plan.tables_loop1 { start := 0#usize, «end» := j } p.f p.b p.start p.weigh p.end p.ahead words m t i p.f ⦃ y => y.2.length = t.length ∧ ∃ (met' : C.F) (M : List (C.F × C.F)), Begun' K y.1 off met' ∧ Laid K y.2 (l ++ M) ∧
      M.length = min (strip K.D.consts * j.val) (64 * side K.D.consts) ∧ (met' ≠ 0 → met ≠ 0 ∧ ∀ T, Headed (side K.D.consts) T hs → Plain (entryAt T) M.length M) ⦄ := by
  have sk := k.sizes.2.2
  unfold curve.public.Plan.tables_loop1
  apply range_loop (fun j (y : machine.Memory × Slice U64) => headsAt K y.1 hs ∧ y.2.length = t.length ∧ ∃ (met' : C.F) (M : List (C.F × C.F)), Begun' K y.1 off met' ∧ Laid K y.2 (l ++ M) ∧
      M.length = min (strip K.D.consts * j) (64 * side K.D.consts) ∧ (met' ≠ 0 → met ≠ 0 ∧ ∀ T, Headed (side K.D.consts) T hs → Plain (entryAt T) M.length M)) (by simp)
    ⟨hh, rfl, met, [], h, by simpa using hl, by simp, fun z => ⟨z, fun _ _ => ⟨rfl, nofun⟩⟩⟩
  · rintro a r ⟨m, u⟩ - ha e ⟨h1, h2, w, M, h3, h4, h5, h6⟩
    have lo : strip K.D.consts * a.val < 64 * side K.D.consts ∧ a.val < 3 := by rcases sk with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rw [a1, a2] at hj ⊢ <;> omega
    rw [min_eq_left lo.1.le] at h5
    simp only [curve.public.Plan.tables_loop1.body, e, bind_tc_ok, curve.public.ENTRIES, curve.public.SUM_Y, curve.public.SUM_X]
    step with band_spec k as ⟨b, hb⟩; step with side_spec k as ⟨g, hg⟩
    have : b.val * a.val < 64 * g.val := by rw [hb, hg]; exact lo.1
    step as ⟨i3, e3⟩; step as ⟨i4, e4⟩; step as ⟨i5, e5⟩; step as ⟨n', en⟩
    step with TABLES_val' as ⟨i6, e6⟩; step as ⟨i7, e7⟩
    refine spec_bind (table_run k h3 h1 n lo.1 (j := i7) (by omega)) fun m1 ⟨z, v, q1, q2, q3, q4, q5⟩ => ?_
    step with part_spec k as ⟨x, x1, x2⟩; step as ⟨i8, e8⟩; step with part_spec k as ⟨y, y1, y2⟩
    step as ⟨i9, e9⟩; step as ⟨i10, e10⟩; step as ⟨i11, e11⟩
    have f : i11.val = (l ++ M).length := by rw [List.length_append, li, h5, e11, e9, e10, hb]
    have lv : n'.val = v.length := by rw [q1, en, ← hb, ← hg, ← e4, ← e3, ← e5]; simp
    have room : i11.val + v.length ≤ 1536 := by rw [f, List.length_append, li, h5, q1]; omega
    rw [k.plan.field]
    step with k.rooms.table x y i11 m1 u v (x2 ▸ lv) (y2.trans x2.symm) (by rw [x1, q1]; simp; omega) (by rw [y1, e8, q1]; simp; omega)
      ((Nat.mul_le_mul k.entry room).trans (by have : u.length = _ := h2; omega)) (by simpa [x1, y1, e8, ElsIn, El] using q5) as ⟨u', r1, r2, r3⟩
    refine ⟨_, rfl, q4, r1.trans h2, w * z, M ++ v, q3, List.append_assoc .. ▸ h4.append k (f ▸ r3) (f ▸ r2), by rw [List.length_append, h5, q1, Nat.mul_add_one]; omega,
      fun c => ⟨(h6 (left_ne_zero_of_mul c)).1, fun T hT => ⟨rfl, fun i hi => ?_⟩⟩⟩
    rw [List.getElem_append]
    split <;> rename_i d
    · exact ((h6 (left_ne_zero_of_mul c)).2 T hT).2 i d
    · have := (q2 T hT (right_ne_zero_of_mul c)).2 (i - M.length) (by rw [List.length_append] at hi; omega)
      beta_reduce at this
      rwa [show strip K.D.consts * a.val + (i - M.length) = i by omega] at this
  · rintro r ⟨m, u⟩ e inv
    simpa [curve.public.Plan.tables_loop1.body, e] using inv.2

omit [Routines] in
theorem flat_at {N : Usize} : ∀ (l : List (Std.Array U8 N)) (j n : ℕ), j < l.length → n ≤ N.val → (((l.map (·.val)).flatten).drop (N.val * j)).take n = (l[j]!).val.take n
  | a :: l, 0, n, _, h => by simp [List.take_append_of_le_length (show n ≤ a.val.length by simpa using h)]
  | a :: l, j + 1, n, c, h => by
    have := flat_at l j n (by simpa using c) h
    rw [List.map_cons, List.flatten_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' (by simp), this]; simp

theorem tables_spec' (k : Kitted K L p words) {c x} {claims : Slice (curve.public.Claim L)} {t} (T : Toothed C c x claims t) {m off met} (h : Begun' K m off met) {u : Slice U64} (lt : 33792 ≤ u.length) {l} (hl : Laid K u l)
    (i n : Usize) (li : l.length = 64 * i.val) (few : i.val + side K.D.consts ≤ 24) (hn : n.val ≤ side K.D.consts) :
    curve.public.Plan.tables p words m u t claims (Array.make 2#usize [i, n]) ⦃ y => y.2.length = u.length ∧ ∃ (off' met' : C.F) (M : List (C.F × C.F)), Begun' K y.1 off' met' ∧ Laid K y.2 (l ++ M) ∧
      64 * n.val ≤ M.length ∧ M.length ≤ 64 * side K.D.consts ∧ (off' = 0 ↔ off = 0 ∧ ∀ j < 7 * side K.D.consts, ∃ P : C.Point, Batch.At x (c.tooth (7 * i.val + j)) P) ∧
      (met' ≠ 0 → met ≠ 0 ∧ ∀ T : ℕ → C.Point, (∀ j < 7 * side K.D.consts, Batch.At x (c.tooth (7 * i.val + j)) (T j)) → Plain (entryAt T) M.length M) ⦄ := by
  have sk := k.sizes.2.2
  have le : C.bytes ≤ 72 := by rcases k.curve with e | e <;> omega
  unfold curve.public.Plan.tables curve.public.ENTRIES core.slice.SliceArray.as_flattened
  simp only [bind_assoc, lift, bind_tc_ok, Array.to_slice_mut]
  step as ⟨i', ei⟩; step as ⟨n', en⟩
  obtain rfl : i = i' := ei.symm
  obtain rfl : n = n' := en.symm
  step with side_spec k as ⟨g, hg⟩; step as ⟨g7, e7⟩
  step with bytes_spec k T i g7 (by omega) (by omega) as ⟨b, hb⟩
  step as ⟨t3, e3⟩; step as ⟨m1, s1, s2, _⟩
  have fl : ((b.to_slice.val.map (·.val)).flatten).length = 4032 := by
    rw [List.length_flatten, List.map_map, List.map_congr_left (g := fun _ => 72) fun a _ => a.property]; simp
  rw [dif_pos (by rw [fl]; scalar_tac)]
  simp only [bind_tc_ok]
  step with HEADS_val' as ⟨j, ej⟩
  let y (j : ℕ) := x (c.tooth (7 * i.val + j / 2) + j % 2)
  rw [e3] at s1 s2
  have h' : Begun' K m1 off met := ⟨⟨s2.constant k.fine (by decide) h.1.constant, s2.el (by decide) h.1.zero, s2.el (by decide) h.1.one, s2.el (by decide) h.1.off, s2.el (by decide) h.1.met⟩, s2.el (by decide) h.2.1, s2.el (by decide) h.2.2⟩
  refine spec_bind (heads_run k h' (s1.trans k.plan.b) (by omega) (by rw [Slice.length, Slice.from_val]; exact fl.ge) rfl y fun q hq => ?_) ?_
  · have := hb q (by omega)
    rw [k.size] at this
    rw [Slice.from_val, Array.val_to_slice]
    exact ⟨(congrArg beNat (congrArg bl (show ((b.val.map (·.val)).flatten.drop (72 * q)).take _ = _ from flat_at b.val q _ (by simp; omega) le))).trans this.1, this.2⟩
  rintro ⟨_, m2, _⟩ ⟨off', z, hs, q1, q2, q3, q4, q5⟩
  have ly : (Batch.coords C y (7 * side K.D.consts)).length = 7 * side K.D.consts := by simp [Batch.coords]
  have yi (j) (hj : j < (Batch.coords C y (7 * side K.D.consts)).length) : (Batch.coords C y (7 * side K.D.consts))[j] = ((x (c.tooth (7 * i.val + j)) : C.F), (x (c.tooth (7 * i.val + j) + 1) : C.F)) := by
    simp [Batch.coords, y, show 2 * j / 2 = j by omega, show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega]
  step as ⟨a, ea⟩; step with band_spec k as ⟨w, ew⟩; step with div_ceil_spec a w (by omega) as ⟨d, ed⟩
  have cnt : strip K.D.consts * d.val < 64 * side K.D.consts + strip K.D.consts ∧ 64 * n.val ≤ strip K.D.consts * d.val := by
    rw [ed, ea, ew]; rcases sk with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rw [a1] at hn ⊢ <;> rw [a2] <;> simp <;> omega
  refine spec_mono (strips_spec k q4 q5 q1 lt hl i d li few cnt.1) fun r ⟨r1, met', M, r2, r3, r4, r5⟩ => ⟨r1, off', met', M, r2, r3, by omega, by omega, q2.trans (and_congr_right fun _ => ⟨fun h j hj => ?_, fun h q hq => ?_⟩),
    fun c => ⟨left_ne_zero_of_mul (r5 c).1, fun T hT => (r5 c).2 T (q3 T ⟨ly, fun j hj => by rw [yi]; exact (hT j (ly ▸ hj)).2.2⟩ (right_ne_zero_of_mul (r5 c).1))⟩⟩
  · obtain ⟨P, a⟩ := on_iff.1 (h _ (List.getElem_mem (ly ▸ hj)))
    rw [yi] at a
    have b0 := (hb (2 * j) (by omega)).2
    have b1 := (hb (2 * j + 1) (by omega)).2
    rw [show 2 * j / 2 = j by omega, show 2 * j % 2 = 0 by omega] at b0
    rw [show (2 * j + 1) / 2 = j by omega, show (2 * j + 1) % 2 = 1 by omega] at b1
    exact ⟨P, b0, b1, a⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    obtain ⟨P, a⟩ := h j (ly ▸ hj)
    rw [yi]; exact on_iff.2 ⟨P, a.2.2⟩

theorem tables (k : Kitted K L p words) : Tables K L p words := by
  intro m room claims t c x n g all T h e4 e5 lt hg ha hn
  have sk := k.sizes.2.2
  have few := T.few
  have G : side K.D.consts = 3 ∨ side K.D.consts = 4 := by omega
  unfold curve.public.Plan.sum_loop0
  apply range_loop (fun b (y : machine.Memory × Slice U64) => y.2.length = room.length ∧ ∃ (off met : C.F) (l : List (C.F × C.F)), Begun' K y.1 off met ∧ Laid K y.2 l ∧
      (off = 0 ↔ ∀ q < 7 * (side K.D.consts * b), ∃ P : C.Point, Batch.At x (c.tooth q) P) ∧ 64 * min (side K.D.consts * b) c.all ≤ l.length ∧ l.length ≤ 64 * (side K.D.consts * b) ∧
      ∀ T : ℕ → C.Point, (∀ q < 7 * (side K.D.consts * b), Batch.At x (c.tooth q) (T q)) → met ≠ 0 → Plain (entryAt T) l.length l) (by simp)
    ⟨rfl, 0, 1, [], ⟨h, e4, e5⟩, nofun, by simp, by simp, by simp, fun _ _ _ => ⟨rfl, nofun⟩⟩
  · rintro b r ⟨m, u⟩ - hb e ⟨h1, off, met, l, h2, h3, h4, h5, h6, h7⟩
    have le : side K.D.consts * b.val < c.all ∧ side K.D.consts * b.val + side K.D.consts ≤ 24 := by rw [hn, hg] at hb; rcases G with a | a <;> rw [a] at hb ⊢ <;> omega
    simp only [curve.public.Plan.sum_loop0.body, e, bind_tc_ok]
    have : g.val * b.val < all.val := by rw [hg, ha]; exact le.1
    step as ⟨i, ei⟩; step as ⟨d, ed⟩; step as ⟨w, ew⟩
    rw [hg] at ei
    have ew : w.val = min (side K.D.consts) (c.all - i.val) := by rw [ew, ← hg, ← ha, ← ed]; simp
    have ll : l.length = 64 * i.val := by omega
    refine spec_bind (tables_spec' k T h2 (h1 ▸ lt) h3 i w ll (by omega) (by omega)) fun ⟨m', u'⟩ ⟨r1, off', met', M, r2, r3, r4, r5, r6, r7⟩ => (spec_ok _).2 ?_
    have split (P : ℕ → Prop) : (∀ q < 7 * (side K.D.consts * (b.val + 1)), P q) ↔ (∀ q < 7 * (side K.D.consts * b.val), P q) ∧ ∀ j < 7 * side K.D.consts, P (7 * i.val + j) := by
      rw [Nat.mul_add_one, ← ei]
      exact ⟨fun h => ⟨fun q hq => h q (by omega), fun j hj => h _ (by omega)⟩, fun h q hq => if c : q < 7 * i.val then h.1 q c else by
        simpa only [Nat.add_sub_cancel' (not_lt.1 c)] using h.2 (q - 7 * i.val) (by omega)⟩
    refine ⟨_, rfl, r1.trans h1, off', met', l ++ M, r2, r3, by rw [r6, h4, split], by rw [List.length_append, Nat.mul_add_one]; omega, by rw [List.length_append, Nat.mul_add_one]; omega, fun T hT z => ⟨rfl, fun j hj => ?_⟩⟩
    obtain ⟨a1, a2⟩ := (split fun q => Batch.At x (c.tooth q) (T q)).1 hT
    rw [List.getElem_append]
    split <;> rename_i d
    · exact (h7 T a1 (r7 z).1).2 j d
    · have := ((r7 z).2 (fun q => T (7 * i.val + q)) a2).2 (j - l.length) (by rw [List.length_append] at hj; omega)
      rwa [entryAt_add, show 64 * i.val + (j - l.length) = j by omega] at this
  · rintro r ⟨m, u⟩ e ⟨h1, off, met, l, h2, h3, h4, h5, -, h7⟩
    simp only [curve.public.Plan.sum_loop0.body, e, bind_tc_ok, spec_ok]
    have te : 7 * (side K.D.consts * n.val) = teeth K.D.consts c := by rw [teeth, hn, hg, mul_assoc]
    rw [min_eq_right (by rw [hn, hg]; rcases G with a | a <;> rw [a] <;> omega)] at h5
    have len (t) (ht : t < c.all) : ((l.drop (64 * t)).take 64).length = 64 := by simp; omega
    refine ⟨_, rfl, h1, off, met, fun t => (l.drop (64 * t)).take 64, h2.1, h2.2.1, h2.2.2, fun t ht => ⟨len t ht, fun e he => ?_⟩, te ▸ h4, fun T hT z t ht => ⟨len t ht, fun i hi => ?_⟩⟩
    · simpa using h3 (64 * t + e) (by have := len t ht ▸ he; omega)
    · have lt : i < 64 := len t ht ▸ hi
      have := (h7 T (te ▸ hT) z).2 (64 * t + i) (by omega)
      rw [← entryAt_add, entryAt, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt] at this
      simpa using this

end NistP.Small.Aeneas
