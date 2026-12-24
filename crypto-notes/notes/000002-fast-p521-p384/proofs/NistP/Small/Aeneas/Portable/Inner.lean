import NistP.Small.Aeneas.Portable.Wp
/-! # Reads, writes and the inner loops of words.rs -/
namespace NistP.Small.Aeneas.Port
open _root_.Aeneas _root_.Aeneas.Std WP fastp

variable {E : Type} {L : Usize} {inst : words.Element E L} {tables : Slice U64} {in0 in1 : Slice U8} {Q : St → Prop}

theorem wps_append : ∀ (a b : List Op), wps inst tables in0 in1 Q (a ++ b) = wps inst tables in0 in1 (wps inst tables in0 in1 Q b) a
  | [], _ => rfl
  | o :: a, b => by funext s; simp only [List.cons_append, wps, wps_append a b]

theorem At.get {s N a P} (h : At s N a P) : ∃ x, x.val = seg s.m.val a N.val ∧ P x :=
  ⟨.from (seg s.m.val a N.val) (by have := h.1; simp [seg]; omega), by simp, h.2 _ (by simp)⟩

theorem andThen {α β} {m : Result α} {k : α → Result β} {P : α → Prop} {R : β → Prop} (h : m ⦃ x => P x ⦄) (g : ∀ x, P x → k x ⦃ y => R y ⦄) :
    (m >>= k) ⦃ y => R y ⦄ := spec_bind h g

theorem At.nine {s : St} {a : Usize} {P : Nine → Prop} (h : At s 9#usize a.val P) : machine.Memory.number s.m a ⦃ x => P x ⦄ := by
  unfold machine.Memory.number
  have := h.1
  step*
  exact h.2 x (by simp_all [seg])

theorem At.el {s : St} {a : Usize} {P : _ → Prop} (h : At s L a.val P) : machine.element L (Array.to_slice s.m) a ⦃ x => P x ⦄ := by
  have := h.1
  apply spec_mono (element_spec L _ a (by simp; omega))
  exact fun x hx => h.2 x (by simpa [seg] using hx)

theorem To.put {s : St} {d : Usize} {l} (h : To s d.val l Q) (z : Slice U64) (e : z.val = l) :
    modulus.put (Array.to_slice s.m) d z ⦃ v => Q { s with m := Array.from_slice s.m v } ⦄ := by
  subst e
  have := h.1
  apply spec_mono (put_spec _ z d (by simp; omega))
  intro v hv
  refine h.2 _ ?_
  rw [Array.from_slice_val _ _ (by simp [hv]; omega)]
  simpa [Port.put] using hv

theorem To.nine {s : St} {d : Usize} {z : Nine} (h : To s d.val z.val Q) : machine.Memory.set_number s.m d z ⦃ m => Q { s with m := m } ⦄ := by
  unfold machine.Memory.set_number
  simp only [lift, Array.to_slice_mut, bind_tc_ok]
  exact andThen (h.put _ (by simp)) fun v hv => by simpa using hv

theorem range'_map {α} (f : ℕ → α) {i n : ℕ} (h : i < n) : (List.range' i (n - i)).map f = f i :: (List.range' (i + 1) (n - (i + 1))).map f := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  simp [show i + k + 1 - i = k + 1 by omega, List.range'_succ]

/-- A loop over 0..n whose turn i does the operation op i. -/
theorem range_loop (body : core.ops.range.Range Usize × machine.Memory → Result (ControlFlow (core.ops.range.Range Usize × machine.Memory) machine.Memory))
    (op : ℕ → Op) (n : Usize) (s : St)
    (stop : ∀ r m, r.end = n → n.val ≤ r.start.val → body (r, m) = .ok (.done m))
    (turn : ∀ r m P, r.end = n → r.start.val < n.val → wp inst tables in0 in1 { s with m := m } P (op r.start.val) →
      body (r, m) ⦃ y => ∃ r' m', y = .cont (r', m') ∧ r'.end = n ∧ r'.start.val = r.start.val + 1 ∧ P { s with m := m' } ⦄)
    (w : wps inst tables in0 in1 Q ((List.range n.val).map op) s) : loop body (⟨0#usize, n⟩, s.m) ⦃ m => Q { s with m := m } ⦄ := by
  apply loop.spec_decr_nat (fun x => n.val - x.1.start.val)
    (fun x => x.1.end = n ∧ x.1.start.val ≤ n.val ∧ wps inst tables in0 in1 Q ((List.range' x.1.start.val (n.val - x.1.start.val)).map op) { s with m := x.2 })
  · rintro ⟨r, m⟩ ⟨e, le, h⟩
    dsimp only at e le h
    rcases le.lt_or_eq with lt | eq
    · rw [range'_map op lt] at h
      apply spec_mono (turn r m _ e lt h)
      rintro _ ⟨r', m', rfl, e', s', h'⟩
      exact ⟨⟨e', by dsimp only; omega, by simpa only [s'] using h'⟩, by dsimp only; omega⟩
    · rw [stop r m e eq.ge]; simpa [eq, wps] using h
  · exact ⟨rfl, by simp, by simpa [List.range_eq_range'] using w⟩

theorem each_spec {F} (I : core.ops.function.Fn F (Std.Array U64 L × Std.Array U64 L × Slice U64) (Std.Array U64 L)) (f : F) (op : ℕ → Op) (s : St) (d a b step n : Usize)
    (hL : L.val ≤ 9) (h : d.val < 2 ^ 25 ∧ a.val < 2 ^ 25 ∧ b.val < 2 ^ 25 ∧ step.val ≤ 9 ∧ n.val < 256)
    (w : wps inst tables in0 in1 Q ((List.range n.val).map op) s)
    (H : ∀ i t P, i < n.val → wp inst tables in0 in1 t P (op i) → At t L (a.val + L.val * i) fun x => At t L (b.val + step.val * i) fun y =>
      I.call f (x, y, Array.to_slice t.m) ⦃ z => To t (d.val + L.val * i) z.val P ⦄) : words.each I s.m d a b step n f ⦃ m => Q { s with m := m } ⦄ := by
  unfold words.each words.each_loop
  refine range_loop _ op n s (fun r m e le => ?_) (fun r m P e lt hw => ?_) w
  · have := core.iter.range.IteratorRange.next_Usize_none_spec r (by simpa [e] using le)
    obtain ⟨⟨o, r'⟩, h1, h2⟩ := spec_imp_exists this
    simp only [words.each_loop.body, h1, bind_tc_ok]
    simp_all
  · have hi := H _ _ P lt hw
    have l9 : L.val * r.start.val ≤ 9 * 256 := Nat.mul_le_mul hL (by omega)
    have s9 : step.val * r.start.val ≤ 9 * 256 := Nat.mul_le_mul h.2.2.2.1 (by omega)
    simp only [words.each_loop.body]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
    subst ho
    simp only [lift, Array.to_slice_mut, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    rw [← e1, ← e2] at hi
    refine andThen hi.el fun x hx => ?_
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    rw [← e3, ← e4] at hx
    refine andThen hx.el fun y hy => andThen hy fun z hz => ?_
    step as ⟨i5, e5⟩
    rw [← e5] at hz
    refine andThen (hz.put _ (by simp)) fun v hv => ?_
    exact (spec_ok _).2 ⟨_, _, rfl, h2.trans e, h1, hv⟩

theorem scans_spec (s : St) (d a b size n : Usize) (off : ℕ) (t : Slice U64) (ht : t.val = tables.val.drop off) (hL : L.val ≤ 9)
    (h : d.val < 2 ^ 16 ∧ a.val < 2 ^ 16 ∧ b.val < 2 ^ 16 ∧ n.val < 256)
    (w : wps inst tables in0 in1 Q ((List.range n.val).map fun i => .scan (d.val + L.val * i) (a.val + L.val * i) (b.val + i) off size.val) s) :
    words.steps_loop0_loop0 inst ⟨0#usize, n⟩ s.m d a b t size ⦃ m => Q { s with m := m } ⦄ := by
  unfold words.steps_loop0_loop0
  refine range_loop _ _ n s (fun r m e le => ?_) (fun r m P e lt hw => ?_) w
  · have := core.iter.range.IteratorRange.next_Usize_none_spec r (by simpa [e] using le)
    obtain ⟨⟨o, r'⟩, h1, h2⟩ := spec_imp_exists this
    simp only [words.steps_loop0_loop0.body, h1, bind_tc_ok]
    simp_all
  · obtain ⟨b0, b1, hi⟩ := hw
    have l9 : L.val * r.start.val ≤ 9 * 256 := Nat.mul_le_mul hL (by omega)
    have tl : t.length = tables.length - off := by simp [Slice.length, ht]
    have two : 2 * L.val * size.val = L.val * size.val + L.val * size.val := by ring
    simp only [words.steps_loop0_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
    subst ho
    simp only [lift, Array.to_slice_mut, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨g, eg⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    have : i4.val ≤ t.length := by omega
    step as ⟨s1, p1, q1⟩
    have ul : (seg tables.val (off + L.val * size.val) (L.val * size.val)).length ≤ Usize.max := by
      have := tables.property; simp [seg]; omega
    have hx := hi g s1 (.from _ ul) (by rw [eg, e1]; rfl) (by simp [p1, ht, e4, seg, List.slice]) (by simp)
    refine andThen hx fun x hx => ?_
    rw [← e2, ← e3] at hx
    refine andThen (hx.put _ (by simp)) fun v hv => ?_
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    have : i6.val * size.val ≤ Usize.max := by have := tables.property; rw [e6]; simp only [Slice.length] at b1; omega
    step as ⟨i7, e7⟩
    have : i4.val ≤ i7.val ∧ i7.val ≤ t.length := by rw [e7, e6]; omega
    step as ⟨s5, p5, q5⟩
    obtain rfl : s5 = .from _ ul := Slice.ext _ _ (by simp [p5, ht, e4, e7, e6, two, seg, List.slice])
    refine andThen hv fun y hy => andThen hy fun z hz => ?_
    rw [← e5] at hz
    refine andThen (hz.put _ (by simp)) fun u hu => ?_
    exact (spec_ok _).2 ⟨_, _, rfl, h2.trans e, h1, hu⟩

theorem put_seg {α} (l : List α) (d n : ℕ) : put l d (seg l d n) = l ∨ l.length < d + n := by
  by_cases h : l.length < d + n
  · exact .inr h
  · left
    rw [put, seg, List.length_take, List.length_drop, min_eq_left (by omega), ← List.drop_drop, List.append_assoc, List.take_append_drop, List.take_append_drop]

theorem put_put {α} {l x y : List α} {d : ℕ} (h : d ≤ l.length) (e : x.length = y.length) : put (put l d x) d y = put l d y := by
  have : (l.take d).length = d := by simp [h]
  simp only [put, List.append_assoc, List.take_left' this, ← e]
  rw [← List.drop_drop, List.drop_left' this, List.drop_left]

theorem seg_put {α} {l x : List α} {d k n : ℕ} (h : d ≤ l.length) (e : k + n ≤ x.length) : seg (put l d x) (d + k) n = seg x k n := by
  have : (l.take d).length = d := by simp [h]
  simp only [put, seg, List.append_assoc]
  rw [← List.drop_drop, List.drop_left' this, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp; omega)]

abbrev Four (L : Usize) := Std.Array U64 L × Std.Array U64 L × Std.Array U64 L × Std.Array U64 L
def flat (z : Four L) : List U64 := z.1.val ++ z.2.1.val ++ z.2.2.1.val ++ z.2.2.2.val
theorem flat_length (z : Four L) : (flat z).length = 4 * L.val := by simp [flat]; omega

theorem flat_seg (z : Four L) : seg (flat z) 0 L.val = z.1.val ∧ seg (flat z) L.val L.val = z.2.1.val ∧ seg (flat z) (2 * L.val) L.val = z.2.2.1.val ∧
    seg (flat z) (3 * L.val) L.val = z.2.2.2.val := by
  obtain ⟨a, b, c, d⟩ := z
  have (x : Std.Array U64 L) := x.property
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [flat, seg, List.append_assoc]
  · simp
  · rw [List.drop_left' (this a), List.take_left' (this b)]
  · rw [← List.append_assoc, List.drop_left' (by simp; omega), List.take_left' (this c)]
  · rw [← List.append_assoc, ← List.append_assoc, List.drop_left' (by simp; omega), List.take_of_length_le (this d).le]

/-- A doubling on the memory in which z has been written is one on z. -/
theorem dbl_turn {s : St} {d : ℕ} {z : Four L} {r : List Op} (h : To s d (flat z) (wps inst tables in0 in1 Q (.dbl d :: r))) :
    double inst z.1 z.2.1 z.2.2.1 z.2.2.2 ⦃ y => To s d (flat y) (wps inst tables in0 in1 Q r) ⦄ := by
  have b := h.1
  have l : s.m.val.length = 7704 := s.m.property
  have fl := flat_length z
  have d0 : d ≤ s.m.val.length := by omega
  let m : machine.Memory := .from (put s.m.val d (flat z)) (by simp [put] at *; omega)
  have e : m.val = put s.m.val d (flat z) := by simp [m]
  obtain ⟨a0, a1, a2, a3⟩ := flat_seg z
  have k := ((((h.2 m e).2 z.1 (by rw [e, ← a0, ← seg_put d0 (by omega)]; rfl)).2 z.2.1 (by rw [e, seg_put d0 (by omega), a1])).2 z.2.2.1
    (by rw [e, seg_put d0 (by omega), a2])).2 z.2.2.2 (by rw [e, seg_put d0 (by omega), a3])
  refine spec_mono k fun y hy => ⟨hy.1, fun m' e' => hy.2 m' ?_⟩
  rw [e', e, put_put d0 (by rw [fl]; exact (flat_length y).symm)]; rfl

theorem put_then {α} {l x y : List α} {d : ℕ} (h : d + x.length ≤ l.length) : put (put l d x) (d + x.length) y = put l d (x ++ y) := by
  have : (l.take d ++ x).length = d + x.length := by simp; omega
  simp only [put]
  rw [List.take_left' this, ← List.drop_drop, List.drop_left' this, List.drop_drop, List.length_append, List.append_assoc _ x y, Nat.add_assoc]

theorem four_put (m : Std.Array U64 7704#usize) (d : Usize) (z : Std.Array (Std.Array U64 L) 4#usize) (h : d.val + 4 * L.val ≤ 7704) :
    words.twice_loop1 ⟨0#usize, 4#usize⟩ m d z ⦃ v => v.val = put m.val d.val (z.val.map (·.val)).flatten ⦄ := by
  have len (k) (hk : k ≤ 4) : ((z.val.take k).map (·.val)).flatten.length = L.val * k := by
    rw [List.length_flatten, List.map_map, List.map_congr_left (g := fun _ => L.val) fun x _ => x.property, List.map_const', List.sum_replicate, List.length_take, z.property]
    simp [Nat.min_eq_left hk, Nat.mul_comm]
  unfold words.twice_loop1
  apply loop.spec_decr_nat (fun x => 4 - x.1.start.val) (fun x => x.1.end = 4#usize ∧ x.1.start.val ≤ 4 ∧ x.2.val = put m.val d.val ((z.val.take x.1.start.val).map (·.val)).flatten)
  · rintro ⟨r, a⟩ ⟨e, le, q⟩
    dsimp only at e le q
    unfold words.twice_loop1.body
    rcases le.lt_or_eq with lt | eq
    · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
      subst ho
      have : L.val * r.start.val + L.val ≤ 4 * L.val := by nlinarith
      simp only [lift, Array.to_slice_mut, bind_tc_ok]
      step as ⟨i1, e1⟩; step as ⟨i2, e2⟩; step as ⟨a1, e3⟩
      step as ⟨s2, e4⟩
      refine ⟨h2.trans e, by omega, ?_, by omega⟩
      have l1 : a1.val.length = L.val := a1.property
      have lz : r.start.val < z.val.length := by have := z.property; simp_all
      rw [Array.from_slice_val _ _ (by have := a.property; simp_all; omega), e4, h1, List.take_add_one, List.getElem?_eq_getElem lz, List.map_append, List.flatten_append,
        ← put_then (by rw [len _ le]; have := m.property; simp_all; omega), ← q, len _ le, e2, e1]
      simp [put, e3, getElem!_pos z.val r.start.val lz]
    · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
      subst ho
      rw [eq, List.take_of_length_le (by simp)] at q
      exact (spec_ok _).2 q
  · exact ⟨rfl, by simp, by simp [put]⟩

theorem twice_body (r z) : words.twice_loop0.body inst r z.1 z.2.1 z.2.2.1 z.2.2.2 = (do
    let (o, r') ← core.iter.range.IteratorRange.next core.iter.range.StepUsize r
    match o with
    | none => .ok (.done z)
    | some _ => do let y ← double inst z.1 z.2.1 z.2.2.1 z.2.2.2; .ok (.cont (r', y))) := by
  simp [words.twice_loop0.body, double, words.twice.call,
    words.twice.closure_1.Insts.CoreOpsFunctionFnTupleSharedArrayU64LArrayU64L.call,
    words.twice.closure.Insts.CoreOpsFunctionFnPairSharedArrayU64LSharedArrayU64LArrayU64L.call,
    words.twice.closure_1.closure.Insts.CoreOpsFunctionFnPairSharedArrayU64LSharedArrayU64LArrayU64L.call,
    words.twice.closure.closure.Insts.CoreOpsFunctionFnPairSharedArrayU64LSharedArrayU64LArrayU64L.call]
  rfl

theorem twice_spec (s : St) (d n : Usize) (hL : L.val ≤ 9) (h0 : 0 < n.val) (w : wps inst tables in0 in1 Q (.replicate n.val (.dbl d.val)) s) :
    words.twice inst s.m d n ⦃ m => Q { s with m := m } ⦄ := by
  obtain ⟨k, hk⟩ : ∃ k, n.val = k + 1 := ⟨n.val - 1, by omega⟩
  have w1 : wp inst tables in0 in1 s (wps inst tables in0 in1 Q (.replicate k (.dbl d.val))) (.dbl d.val) := by rw [hk] at w; exact w
  obtain ⟨a, ea, w2⟩ := At.get w1
  obtain ⟨b, eb, w3⟩ := w2.get
  obtain ⟨c, ec, w4⟩ := w3.get
  obtain ⟨e, ee, -⟩ := w4.get
  have b3 := w4.1
  have get (j : Usize) (x : Std.Array U64 L) (hj : j.val ≤ 3) (hx : x.val = seg s.m.val (d.val + j.val * L.val) L.val) :
      words.twice.closure_2.Insts.CoreOpsFunctionFnTupleUsizeArrayU64L.call inst (s.m, d) j ⦃ y => y = x ⦄ := by
    have : L.val * j.val ≤ L.val * 3 := Nat.mul_le_mul_left _ hj
    unfold words.twice.closure_2.Insts.CoreOpsFunctionFnTupleUsizeArrayU64L.call
    step*
    exact Std.Array.ext _ _ (by simp_all [seg, mul_comm])
  unfold words.twice
  refine andThen (get 0#usize a (by simp) (by simpa using ea)) fun _ h => h ▸ ?_
  refine andThen (get 1#usize b (by simp) (by simpa using eb)) fun _ h => h ▸ ?_
  refine andThen (get 2#usize c (by simp) (by simpa using ec)) fun _ h => h ▸ ?_
  refine andThen (get 3#usize e (by simp) (by simpa using ee)) fun _ h => h ▸ ?_
  have start : To s d.val (flat (a, b, c, e)) (wps inst tables in0 in1 Q (.replicate n.val (.dbl d.val))) := by
    refine ⟨by rw [flat_length]; omega, fun m' e' => ?_⟩
    have : flat (a, b, c, e) = seg s.m.val d.val (4 * L.val) := by
      simp only [flat, ea, eb, ec, ee, seg, show 4 * L.val = L.val + L.val + L.val + L.val by omega, List.take_add, List.drop_drop]
      rw [show d.val + (L.val + L.val) = d.val + 2 * L.val by omega, show d.val + (L.val + L.val + L.val) = d.val + 3 * L.val by omega]
    rw [this, (put_seg ..).resolve_right (by simp; omega)] at e'
    rwa [Std.Array.ext _ _ e']
  have loop : words.twice_loop0 inst ⟨0#usize, n⟩ a b c e ⦃ y => To s d.val (flat y) Q ⦄ := by
    unfold words.twice_loop0
    apply loop.spec_decr_nat (fun x => n.val - x.1.start.val)
      (fun x => x.1.end = n ∧ x.1.start.val ≤ n.val ∧ To s d.val (flat x.2) (wps inst tables in0 in1 Q (.replicate (n.val - x.1.start.val) (.dbl d.val))))
    · rintro ⟨r, z⟩ ⟨e, le, h⟩
      dsimp only at e le h
      show words.twice_loop0.body inst r z.1 z.2.1 z.2.2.1 z.2.2.2 ⦃ _ ⦄
      rw [twice_body]
      rcases le.lt_or_eq with lt | eq
      · step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
        subst ho
        rw [show n.val - r.start.val = n.val - r'.start.val + 1 by omega] at h
        exact andThen (dbl_turn h) fun y hy => (spec_ok _).2 ⟨h2.trans e, by dsimp only; omega, hy, by dsimp only; omega⟩
      · step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
        subst ho
        rw [eq, Nat.sub_self] at h
        exact (spec_ok _).2 h
    · exact ⟨rfl, by simp, by simpa using start⟩
  refine andThen loop fun ⟨y0, y1, y2, y3⟩ hy => ?_
  have fl := flat_length (y0, y1, y2, y3)
  refine andThen (four_put s.m d (Std.Array.make 4#usize [y0, y1, y2, y3]) (by have := hy.1; omega)) fun v hv => (spec_ok _).2 (hy.2 v ?_)
  simpa [flat] using hv

end NistP.Small.Aeneas.Port
