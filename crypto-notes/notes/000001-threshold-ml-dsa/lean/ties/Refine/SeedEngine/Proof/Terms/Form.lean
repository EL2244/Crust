import Refine.SeedEngine.Proof.Terms.Form.Linear
/-! # Local operations -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Classical
namespace Terms
variable {P : Plan} {s : store.Store} {x : Mem}

theorem operands_spec (op : Op) : terms.operands op ⦃ r => r.val.map (·.val) = operands op ⦄ := by
  cases op with
  | Sum l _ => simp [terms.operands, operands, vecClone_eq Wire.Insts.CoreCloneClone wireClone_eq]
  | Pick l _ => simp [terms.operands, operands, vecClone_eq Wire.Insts.CoreCloneClone wireClone_eq]
  | Concat l =>
    unfold terms.operands terms.operands_loop
    refine index_loop _ (fun k (r : alloc.vec.Vec Wire) => r.val = (l.val.take k).map (·.1)) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro i it it' r hi e p
      have hi : i.val < l.val.length := by simpa using hi
      have := l.property
      have : r.val.length = i.val := by rw [p]; simp; omega
      simp only [terms.operands_loop.body, e, bind_tc_ok]
      step as ⟨a, b, c, ha⟩
      step as ⟨r', hr⟩
      refine ⟨_, rfl, ?_⟩
      rw [hr, p, List.take_add_one, List.getElem?_eq_getElem hi, ← ha]; simp
    · rintro it it' r e p
      simp only [terms.operands_loop.body, e, bind_tc_ok]
      exact spec_ok _ |>.2 ⟨_, rfl, by simp [p, operands]⟩
  | _ => simp [terms.operands, operands, lift, alloc.slice.Slice.into_vec]

theorem wires_set {n l} {y : ℕ → Vec} (h : Wires P n l y) {w d v} (hd : IsVec (deg P) n (node P w).ring (node P w).count.val d v) :
    Wires P n (l.set w d) (Function.update y w v) := by
  refine ⟨by simpa using h.1, fun u hu => ?_⟩
  by_cases c : u = w
  · subst c; simpa using hd
  · rw [List.getElem_set_ne (Ne.symm c), Function.update_of_ne c]; exact h.2 u _

/-- A vector of bits has no width to keep. -/
theorem held_set (h : Stands P s x) {w n c r} {l v} (hv : IsVec (deg P) n r c (.Words l) v) :
    ∀ u < P.nodes.val.length, ∀ k y, Function.update x.points w v u = .two k y → k = heldBits P u := fun u hu k y e => by
  by_cases q : u = w
  · subst q; rw [Function.update_self] at e; subst e; exact hv.elim
  · exact h.held u hu k y ((Function.update_of_ne q ..).symm.trans e)
theorem held_k (h : Stands P s x) {w l} :
    ∀ u < P.nodes.val.length, ∀ k y, Function.update x.points w (.k l) u = .two k y → k = heldBits P u := fun u hu k y e => by
  by_cases q : u = w
  · subst q; rw [Function.update_self] at e; cases e
  · exact h.held u hu k y ((Function.update_of_ne q ..).symm.trans e)
theorem write_eq {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    ∃ a back, v.index_mut_usize i = ok (a, back) ∧ ∀ d, (back d).val = v.val.set i.val d := by
  obtain ⟨⟨a, back⟩, e, -, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_mut_usize_spec v i h)
  exact ⟨a, _, e, by simp⟩

/-- The test that all operands are there. -/
theorem there_loop (h : Stands P s x) (knows : Bool) (reads : alloc.vec.Vec Wire) (hr : ∀ a ∈ reads.val, a.val < P.nodes.val.length) :
    terms.form_loop3 ⟨0#usize, reads.len⟩ s knows reads true ⦃ s' k t => s' = s ∧ k = knows ∧
      (t = true ↔ ∀ a ∈ reads.val.map (·.val), (x.points a).There ∧ (knows = true → (x.values a).There)) ⦄ := by
  unfold terms.form_loop3
  refine index_loop _ (fun j (r : Bool × Bool) => r.1 = knows ∧ (r.2 = true ↔ ∀ a ∈ (reads.val.take j).map (·.val),
    (x.points a).There ∧ (knows = true → (x.values a).There))) _ _ _ (knows, true) (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨k, t⟩ hi e ⟨rfl, p⟩
    have hi : i.val < reads.val.length := by simpa using hi
    have ha := hr _ (List.getElem_mem hi)
    have l1 := h.points.1
    have l2 := h.values.1
    have next (b : Bool) (hb : b = true ↔ (x.points reads.val[i.val].val).There ∧ (k = true → (x.values reads.val[i.val].val).There)) :
        (t && b) = true ↔ ∀ a ∈ (reads.val.take (i.val + 1)).map (·.val), (x.points a).There ∧ (k = true → (x.values a).There) := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi, Bool.and_eq_true, p, hb, List.map_append, List.forall_mem_append]
      simp
    simp only [terms.form_loop3.body, e, bind_tc_ok]
    step as ⟨a, ea⟩
    subst ea
    step as ⟨d, ed⟩
    refine spec_bind (there_spec (ed ▸ h.points.2 _ _)) fun b hb => ?_
    cases b
    · simp only [Bool.false_eq_true, if_false, bind_tc_ok]
      exact spec_ok _ |>.2 ⟨_, rfl, rfl, next false (by simp [← hb])⟩
    · cases k
      · simp only [Bool.false_eq_true, if_false, if_true, bind_tc_ok]
        exact spec_ok _ |>.2 ⟨_, rfl, rfl, by simpa using next true (by simp [← hb])⟩
      · simp only [if_true, bind_assoc]
        step as ⟨a, ea⟩
        subst ea
        step as ⟨d, ed⟩
        refine spec_bind (there_spec (ed ▸ h.values.2 _ _)) fun b' hb' => ?_
        exact spec_ok _ |>.2 ⟨_, rfl, rfl, by simpa using next b' (by simp [← hb, hb'])⟩
  · rintro it it' ⟨k, t⟩ e ⟨rfl, p⟩
    simp only [terms.form_loop3.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, rfl, rfl, by simpa using p⟩

/-- What form does after the test. -/
def tail (P : Plan) (s : store.Store) (w : Usize) (e : small.Small) (knows there : Bool) : Result (Bool × store.Store) :=
  if there then do
    let v ← terms.linear P s.points.deref s.publics.deref w e.m
    let (_, back) ← s.points.index_mut_usize w
    if knows then
      let v1 ← terms.linear P s.values.deref s.publics.deref w 1#usize
      let (_, back1) ← s.values.index_mut_usize w
      ok (true, { s with points := back (.Words v), values := back1 (.Words v1) })
    else ok (true, { s with points := back (.Words v) })
  else ok (false, s)

theorem tail_spec (W : Words64) (h : Stands P s x) (w : Usize) (hP : Near P w.val) {j} (e : small.Small) (knows there : Bool)
    (hw : w.val < P.nodes.val.length) (hl : Local (node P w.val).op) (hs : ∀ U, (node P w.val).op ≠ .OfSet U) (he : IsSmall e (deg P))
    (hk : knows = true ↔ Knows P w.val j)
    (ht : there = true ↔ (∀ a ∈ operands (node P w.val).op, (x.points a).There ∧ (knows = true → (x.values a).There)) ∧
      ∀ p ∈ coefficients (node P w.val).op, (x.publics p).There) :
    tail P s w e knows there ⦃ b s' => (b = true ↔ Formable P x w.val j) ∧
      Stands P s' (if Formable P x w.val j then formed P x w.val j else x) ⦄ := by
  have f1 : Formable P x w.val j ↔ there = true := by
    rw [ht, hk, Formable]
    split
    · exact absurd ‹_› (hs _)
    · rfl
  have f2 : formed P x w.val j = { x with
      points := Function.update x.points w.val (linear (node P w.val) x.points x.publics),
      values := if Knows P w.val j then Function.update x.values w.val (linear (node P w.val) x.values x.publics) else x.values } := by
    unfold formed
    dsimp only
    split
    · exact absurd ‹_› (hs _)
    · rfl
  unfold tail
  cases there
  · rw [if_neg (by simp), f1, if_neg (by simp)]
    exact spec_ok _ |>.2 ⟨by simp, h⟩
  · obtain ⟨t1, t2⟩ := ht.1 rfl
    have := hP.degree.bounds
    have em := he.2.1
    rw [if_pos rfl, f1, if_pos rfl, f2]
    refine spec_bind (linear_spec W s.points.deref s.publics.deref w e.m hP hw (by rw [deref_val, em]; exact h.points) (by simpa using h.publics)
      (by omega) (by omega) hl hs (fun a ha => (t1 a ha).1) t2) fun v hv => ?_
    obtain ⟨_, back, e1, e2⟩ := write_eq s.points w (h.points.1 ▸ hw)
    have p := wires_set h.points (em ▸ hv)
    rw [← e2] at p
    simp only [e1, bind_tc_ok]
    cases knows
    · rw [if_neg (c := Knows ..) (by simp [← hk])]
      exact spec_ok _ |>.2 ⟨by simp, { h with points := p, held := held_set h hv }⟩
    · rw [if_pos (hk.1 rfl)]
      refine spec_bind (linear_spec W s.values.deref s.publics.deref w 1#usize hP hw (by rw [deref_val]; exact h.values) (by simpa using h.publics)
        (by simp) (by simp) hl hs (fun a ha => (t1 a ha).2 rfl) t2) fun v1 hv1 => ?_
      obtain ⟨_, back1, e3, e4⟩ := write_eq s.values w (h.values.1 ▸ hw)
      have p1 := wires_set h.values hv1
      rw [← e4] at p1
      simp only [e3, bind_tc_ok]
      exact spec_ok _ |>.2 ⟨by simp, { h with points := p, values := p1, held := held_set h hv }⟩

/-- Bits times an element of E, plane by plane. -/
theorem planes_times {m c} {a : U8} {y : K} (ha : IsE m a y) {r : List U64} {f : ℕ → Bool} (hf : ∀ i, c ≤ i → f i = false)
    (hl : r.length = m * ((c + 63) / 64))
    (h : ∀ e < m, ∀ i < 64 * ((c + 63) / 64), bit r (64 * (e * ((c + 63) / 64)) + i) = (a.val.testBit e && f i)) :
    Planes m m c r ((List.range c).map fun i => bitK (f i) * y) := by
  refine ⟨hl, fun e he i h1 h2 => by rw [h e he i h2, hf i h1, Bool.and_false], List.map_congr_left fun i hi => ?_⟩
  rw [← ha.2, inE, digits_eq _ ha.1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [h e (Finset.mem_range.1 he) i (by have := List.mem_range.1 hi; omega), bitK_and, bitK, bitK]; ring

theorem bit_u8 {a u b : U8} {k : ℕ} (hu : u.val = a.val >>> k) (hb : b.val = (u &&& 1#u8).val) : b = 1#u8 ↔ a.val.testBit k = true := by
  rw [UScalar.eq_equiv, hb, UScalar.val_and, hu, Nat.testBit, Nat.and_comm]; simp

/-- The copies of the values of a set. -/
theorem copies_spec (v : alloc.vec.Vec store.Data) (w k n : Usize) (out l : alloc.vec.Vec U64) (a : U8) (hn : n.val ≤ 8) (hw : w.val < v.val.length)
    (hv : v.val[w.val] = .Words l) (hl : l.val.length = k.val) (ho : out.val = List.replicate (n.val * k.val) 0#u64) :
    terms.form_loop5 ⟨0#usize, n⟩ v w k out a ⦃ r => r.val.length = n.val * k.val ∧
      ∀ e < n.val, ∀ i < 64 * k.val, bit r.val (64 * (e * k.val) + i) = (a.val.testBit e && bit l.val i) ⦄ := by
  unfold terms.form_loop5
  have lo : out.val.length = n.val * k.val := by simp [ho]
  have big : n.val * k.val ≤ Usize.max := lo ▸ out.property
  refine spec_mono (plane_loop _ id (fun e i => a.val.testBit e && bit l.val i) n k.val out lo ?_ ?_) ?_
  · rintro e it it' y he h ly hw' -
    simp only [terms.form_loop5.body, h, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨b, hb⟩
    split
    · have on := (bit_u8 hu hb).1 ‹_›
      step as ⟨i1, h1⟩
      step as ⟨i2, h2⟩
      have : i2.val * k.val = e.val * k.val + k.val := by rw [h2, Nat.add_mul, one_mul]
      step as ⟨i3, h3⟩
      step as ⟨plane, back, g1, g2, g3⟩
      step as ⟨d, hd⟩
      rw [hd, hv]
      simp only [store.Data.words, bind_tc_ok]
      have : plane.length = l.deref.length := by rw [g2]; simp; omega
      step as ⟨z, hz⟩
      exact ⟨_, rfl, .inr ⟨z.val, by rw [g3, h1, vec_setSlice], by simp [hz, hl], fun i _ => by simp [hz, on]⟩⟩
    · have off : a.val.testBit e.val = false := by simpa using mt (bit_u8 hu hb).2 ‹_›
      exact spec_ok _ |>.2 ⟨_, rfl, .inl ⟨rfl, fun i _ => by simp [ho, bit_zeros, off]⟩⟩
  · rintro it it' s e
    simp [terms.form_loop5.body, e]
  · rintro _ ⟨y, rfl, h⟩; exact h

/-- With the factor zero nothing is copied. -/
theorem no_copies (s : store.Store) (w k n : Usize) (out : alloc.vec.Vec U64) (a : U8) (hn : n.val ≤ 8) (ha : a.val = 0) :
    terms.form_loop6 ⟨0#usize, n⟩ s w k out a ⦃ s' r => s' = s ∧ r = out ⦄ := by
  unfold terms.form_loop6
  refine index_loop _ (fun _ r => r = out) _ _ _ out (by simp) rfl ?_ ?_
  · rintro e it it' _ he h rfl
    simp only [terms.form_loop6.body, h, bind_tc_ok]
    step as ⟨u, hu⟩
    step as ⟨b, hb⟩
    rw [if_neg (by rw [bit_u8 hu hb, ha]; simp)]
    simp
  · rintro it it' _ e rfl
    simp only [terms.form_loop6.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, rfl, rfl⟩

theorem before {w} (h : NodeOk P w) : ∀ a ∈ operands (node P w).op, a < w := by
  obtain ⟨-, -, -, -, ok⟩ := h
  generalize (node P w).op = op at ok
  cases op with
  | Xor a b => simpa [operands] using ⟨ok.2.1.1.1, ok.2.2.1.1⟩
  | Not a => simpa [operands] using ok.2.1.1
  | And a p => simpa [operands] using ok.2.1.1.1
  | Flip a p => simpa [operands] using ok.2.1.1.1
  | Sum l _ => simp only [operands, List.forall_mem_map]; exact fun a ha => (ok.2.2 a ha).1.1
  | Concat l => simp only [operands, List.forall_mem_map]; exact fun a ha => (ok.2.2 a ha).1.1
  | Low a => simpa [operands] using ok.2.1
  | Pick l _ => simp only [operands, List.forall_mem_map]; exact fun a ha => (ok.2.2.2.2.2.2.1 a ha).1
  | _ => simp [operands]
theorem public_there {m u d v} (h : IsPublic m u d v) : store.Data.is_some d ⦃ r => (r = true ↔ v.There) ⦄ := by
  rcases h with h | ⟨-, l, rfl, -, rfl⟩
  · exact there_spec h
  · exact spec_mono (is_some_spec _) fun _ e => e.trans (by simp [Vec.There])

theorem form_spec (W : Words64) (h : Stands P s x) (w j : Usize) (hP : Near P w.val) (e : small.Small) (hw : w.val < P.nodes.val.length)
    (hl : Local (node P w.val).op) (hj : j.val < P.terms.n.val) (he : IsSmall e (deg P)) :
    terms.form P s w e j ⦃ b s' => (b = true ↔ Formable P x w.val j.val) ∧
      Stands P s' (if Formable P x w.val j.val then formed P x w.val j.val else x) ⦄ := by
  have M := umax W
  have n31 := hP.terms.2.2.1
  have m8 := hP.degree.bounds
  have em := he.2.1
  obtain ⟨-, -, hc, hslot, ok⟩ := hP.rules
  have at' := node_read hw
  unfold terms.form
  simp only [at', bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have knows : i1 = 1#u32 ↔ Knows P w.val j.val := by
    rw [UScalar.eq_equiv, bit_one hi hi1, Knows]; cases (node P w.val).known.val.testBit j.val <;> simp
  step as ⟨k, hk⟩
  have hk : k.val = ((node P w.val).count.val + 63) / 64 := by rw [hk]; rfl
  have first : ∀ {f : store.Store × Bool × Bool → Result (Bool × store.Store)} {post},
      (∀ t, (t = true ↔ ∀ a ∈ operands (node P w.val).op, (x.points a).There ∧ (decide (i1 = 1#u32) = true → (x.values a).There)) →
        f (s, decide (i1 = 1#u32), t) ⦃ post ⦄) →
      (do let reads ← terms.operands (node P w.val).op
          terms.form_loop3 ⟨0#usize, reads.len⟩ s (decide (i1 = 1#u32)) reads true >>= f) ⦃ post ⦄ := fun hf => by
    refine spec_bind (operands_spec _) fun reads hr => ?_
    refine spec_bind (there_loop h _ reads fun a ha => (before hP.rules _ (hr ▸ List.mem_map_of_mem ha)).trans hw) ?_
    rintro ⟨_, _, t⟩ ⟨rfl, rfl, ht⟩
    exact hf t (hr ▸ ht)
  have last := fun t hs ht => tail_spec W h w hP (j := j.val) e (decide (i1 = 1#u32)) t hw hl hs he (by simpa using knows) ht
  have pub : ∀ p : Usize, p.val < P.publics.val.length → ∀ {f : Bool → Result (Bool × store.Store)} {post},
      (∀ b, (b = true ↔ (x.publics p.val).There) → f b ⦃ post ⦄) →
      (do let d ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice store.Data) s.publics p
          store.Data.is_some d >>= f) ⦃ post ⦄ := fun p hp _ _ hf => by
    have := h.publics.1
    step as ⟨d, hd⟩
    exact spec_bind (public_there (hd ▸ h.publics.2 _ _)) hf
  generalize hop : (node P w.val).op = op at first last ok hl ⊢
  cases op with
  | Xor | Not | Sum | Concat | Zero | Low => exact first fun t ht => last t (by simp) (by simp [ht, coefficients])
  | And a p => exact first fun t ht => pub p ok.2.2.1.1 fun b hb => last (t && b) (by simp) (by simp [ht, hb, coefficients])
  | Flip a p => exact first fun t ht => pub p ok.2.2.1.1 fun b hb => last (t && b) (by simp) (by simp [ht, hb, coefficients])
  | Drawn | Second | Given | Shown => exact hl.elim
  | Pick l p => exact first fun t ht => pub p ok.2.2.1 fun b hb => last (t && b) (by simp) (by simp [ht, hb, coefficients])
  | OfSet U =>
    obtain ⟨hr, hU, known⟩ := ok
    have f1 : Formable P x w.val j.val ↔ (Knows P w.val j.val → (x.values w.val).There) := by rw [Formable, hop]
    have f2 : formed P x w.val j.val = { x with points := Function.update x.points w.val (.k ((List.range (node P w.val).count.val).map fun i =>
        (x.values w.val).ks.getD i 0 * phi (pointE (deg P)) (slotE P.terms (node P w.val).slot.val) U.val j.val)) } := by
      simp only [formed, hop]
    have room : P.terms.n.val < 2 ^ deg P := by have := (degree_of hP.terms).2; have := hP.terms.2.2.2.2.1; unfold deg; omega
    have fits : e.m.val * k.val ≤ 8 * 2 ^ 32 := Nat.mul_le_mul (by omega) (by rw [cap_eq] at hc; omega)
    have lv := h.values.1
    obtain ⟨_, back, e1, e2⟩ := write_eq s.points w (h.points.1 ▸ hw)
    have start : ∀ {f : alloc.vec.Vec U64 → U8 → Result (Bool × store.Store)} {post},
        (∀ out a, out.val = List.replicate (e.m.val * k.val) 0#u64 →
          IsE (deg P) a (phi (pointE (deg P)) (slotE P.terms (node P w.val).slot.val) U.val j.val) → f out a ⦃ post ⦄) →
        (do let i2 ← e.m * k
            let out ← alloc.vec.from_elem core.clone.CloneU64 0#u64 i2
            let i3 ← keys.Terms.slot P.terms (node P w.val).slot
            small.Small.phi_at e U j i3 >>= f out) ⦃ post ⦄ := fun hf => by
      step as ⟨i2, h2⟩
      refine spec_bind (fromElem_spec core.clone.CloneU64 0#u64 rfl i2) fun out ho => ?_
      refine spec_bind (slot_spec _ _ hP.terms hslot) fun i3 h3 => ?_
      exact spec_bind (phiE_spec _ e U j i3 he h3 room hU hj (by omega)) fun a ha => hf out a (h2 ▸ ho) ha
    dsimp only
    split
    · have kn := knows.1 ‹_›
      step as ⟨d, hd⟩
      have hv := hd ▸ h.values.2 w.val (by omega)
      refine spec_bind (there_spec hv) fun b hb => ?_
      cases b
      · rw [if_neg (by simp), f1, if_neg (by simp [kn, ← hb])]
        exact spec_ok _ |>.2 ⟨by simp [kn, ← hb], h⟩
      · obtain ⟨l, y, g1, g2, g3⟩ := bits_of (hr ▸ hv) (hb.1 rfl)
        rw [if_pos rfl, f1, if_pos fun _ => hb.1 rfl, f2]
        refine start fun out a ho ha => ?_
        refine spec_bind (copies_spec _ w k e.m out l a (by omega) (by omega) (hd ▸ g1) (by rw [g3.1, hk, one_mul]) ho) fun r ⟨q1, q2⟩ => ?_
        rw [em, hk] at q1 q2
        have p := wires_set (w := w.val) (d := .Words r) h.points (v := .k _) ⟨hr, planes_times ha (fun i hi => g3.high hi) q1 q2⟩
        simp only [e1, bind_tc_ok]
        refine spec_ok _ |>.2 ⟨by simp [← hb], { h with points := ?_, held := held_k h }⟩
        have val : ∀ i ∈ List.range (node P w.val).count.val, bitK (bit l.val i) = (x.values w.val).ks.getD i 0 := fun i hi => by
          rw [g2, g3.eq]
          simp [Vec.ks, List.getD_eq_getElem?_getD, List.mem_range.1 hi, pt_one]
        rw [← e2, List.map_congr_left fun i hi => congrArg (· * _) (val i hi)] at p
        exact p
    · have kn := mt knows.2 ‹_›
      have zero : phi (pointE (deg P)) (slotE P.terms (node P w.val).slot.val) U.val j.val = 0 := by
        refine Finset.prod_eq_zero (i := j.val) (mem_members.2 ⟨by omega, ?_⟩) (by simp)
        rw [Knows, known, Nat.sub_sub, Nat.add_comm 1, Nat.testBit_two_pow_sub_succ hU] at kn
        simpa [hj] using kn
      rw [f1, if_pos fun c => absurd c kn, f2]
      refine start fun out a ho ha => ?_
      have a0 : a.val = 0 := inE_inj hP.degree ha.1 (by positivity) (by rw [ha.2, zero, inE, digits_zero])
      refine spec_bind (no_copies s w k e.m out a (by omega) a0) ?_
      rintro ⟨_, _⟩ ⟨rfl, rfl⟩
      have p := wires_set (w := w.val) (d := .Words _) h.points (v := .k _) ⟨hr, by rw [ho, em, hk]; exact planes_zero⟩
      refine spec_bind (Pₘ := fun r => r.2 = back) (by rw [e1]; simp) ?_
      rintro ⟨_, _⟩ rfl
      refine spec_ok _ |>.2 ⟨by simp [kn], { h with points := ?_, held := held_k h }⟩
      rw [← e2] at p
      simp only [zero, mul_zero, List.map_const', List.length_range]
      exact p

end Terms

theorem forms_holds : Forms := ⟨Terms.operands_spec, fun W _ _ _ w j e hP h hw hl hj he => Terms.form_spec W h w j (Terms.near hP hw) e hw hl hj he⟩

end Refine.SeedEngine.Batch.Proof
