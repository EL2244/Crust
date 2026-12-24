import Refine.SeedEngineFirm.Proof.Fit.Marks
/-! # Loops over holders, rows of words, and their comparison -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Fit
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
variable {σ β T : Type}

/-- A loop over the holders H, whose state follows the members of a part that it has met. -/
theorem part_loop (body : Span × σ → Result (ControlFlow (Span × σ) β)) (I : List ℕ → σ → Prop) (post : β → Prop) {H part : ℕ} {all : List Usize}
    (ha : nats all = listed H) (hp : members part ⊆ members H) (b : Usize) (hb : b.val = all.length) (s : σ) (h0 : I [] s)
    (hs : ∀ (i : Usize) it it' x l, i.val < all.length → (all[i.val]!).val = (listed H)[i.val]! → i.val < (listed H).length →
      (all[i.val]!).val ∈ members H → l.length ≤ 32 → nextOf it = ok (some i, it') → I l x →
      body (it, x) ⦃ r => if part.testBit (all[i.val]!).val then ∃ x', r = cont (it', x') ∧ I (l ++ [(all[i.val]!).val]) x' else r = cont (it', x) ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → I (listed part) x → body (it, x) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨0#usize, b⟩, s) ⦃ post ⦄ := by
  have ln : all.length = (listed H).length := by rw [← ha, nats_length]
  refine index_loop body (fun i x => I (((listed H).take i).filter part.testBit) x) post _ b s (by simp) (by simpa using h0) ?_ ?_
  · intro i it it' x hi e h
    have e' : (all[i.val]!).val = (listed H)[i.val]! := by rw [nats_bang, ha]
    rw [take_next (by omega), List.filter_append, ← e']
    refine spec_mono (hs i it it' x _ (by omega) e' (by omega) (e' ▸ listed_at (by omega))
      ((List.length_filter_le ..).trans ((List.length_take_le' ..).trans (listed_le H))) e h) fun r hr => ?_
    split at hr <;> rename_i c
    · rwa [List.filter_cons_of_pos c]
    · exact ⟨x, hr, by rwa [List.filter_cons_of_neg c, List.filter_nil, List.append_nil]⟩
  · intro it it' x e h
    exact hd it it' x e (by rwa [List.take_of_length_le (by omega), listed_filter hp] at h)
theorem part_turn (U : U32) (j : Usize) (hj : j.val < 32) {P : β → Prop} {x : β} {f : Result β} (h : j.val ∈ members U.val → f ⦃ P ⦄) :
    (do let a ← U >>> j; let b ← lift (a &&& 1#u32); if b = 1#u32 then f else ok x) ⦃ r => if U.val.testBit j.val then P r else r = x ⦄ := by
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  have c := bit_one ha hb
  cases g : U.val.testBit j.val
  · rw [if_neg fun d => by simp [d, g] at c]
    exact (spec_ok _).2 (by simp)
  · rw [if_pos (UScalar.eq_of_val_eq (by rw [c, g]; rfl))]
    simpa using h (mem_members.2 ⟨hj, g⟩)

theorem first_spec (U : U32) (c : Usize) : firm.fit.first U c ⦃ r => members r.val = ((listed U.val).take c.val).toFinset ⦄ := by
  unfold firm.fit.first firm.fit.first_loop
  step as ⟨all, ha⟩
  have ln : all.val.length = (listed U.val).length := by rw [← ha, nats_length]
  step as ⟨b, hb⟩
  have hb : b.val = min c.val (listed U.val).length := by scalar_tac
  refine index_loop _ (fun i (v : U32) => members v.val = ((listed U.val).take i).toFinset) _ _ _ _ (by simp) (by simp [members_zero]) ?_ ?_
  · intro i it it' v hi e hv
    have e' : (all.val[i.val]!).val = (listed U.val)[i.val]! := by rw [nats_bang, ha]
    have lt := (mem_members.1 (listed_at (U := U.val) (i := i.val) (by omega))).1
    simp only [firm.fit.first_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, vec_at all i (by omega)]
    step with U32.ShiftLeft_spec _ all.val[i.val]! (by rw [e']; exact lt) as ⟨s, s1, _⟩
    simp only [Std.lift, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, members_or, hv, take_next (by omega), List.toFinset_append, shift_one lt (e' ▸ s1)]; simp
  · intro it it' v e hv
    simp only [firm.fit.first_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hv, hb, ← List.take_take, List.take_length]⟩
theorem copy_eq (d : store.Data) (h : ∀ l, d ≠ .Six l) : firm.mirror.copy d = ok d := by
  cases d <;> first | rfl | exact absurd rfl (h _) | (simp only [firm.mirror.copy]; rw [vecClone_eq _ fun _ => rfl, bind_tc_ok])
theorem kept_spec {Q : store.Data → ℕ → Prop} (H S : U32) (d : Slice store.Data) (hd : List.Forall₂ Q d.val (listed H.val))
    (hS : members S.val ⊆ members H.val) (six : ∀ l j, ¬ Q (.Six l) j) : firm.fit.kept H S d ⦃ r => List.Forall₂ Q r.val (listed S.val) ⦄ := by
  unfold firm.fit.kept firm.fit.kept_loop
  have := @usize_big
  step as ⟨all, ha⟩
  refine part_loop _ (fun l (v : alloc.vec.Vec store.Data) => List.Forall₂ Q v.val l) _ ha hS _ (by simp) _ .nil ?_ ?_
  · intro i it it' v l hi e' hi' m hl e hv
    have q := along_at hd hi'
    simp only [firm.fit.kept_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, vec_at all i hi,
      slice_at d i (hd.length_eq ▸ hi'), copy_eq d.val[i.val]! fun x c => six x _ (c ▸ q)]
    refine part_turn S _ (mem_members.1 m).1 fun _ => ?_
    step with alloc.vec.Vec.push_spec v _ (by rw [hv.length_eq]; omega) as ⟨w, hw⟩
    exact ⟨_, rfl, hw ▸ List.rel_append hv (.cons (e' ▸ q) .nil)⟩
  · intro it it' v e hv
    simp only [firm.fit.kept_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hv⟩

/-! ## Rows -/
theorem length_flat {N : Usize} (x : List (Array T N)) : (x.flatMap (·.val)).length = N.val * x.length := by
  induction x with
  | nil => simp
  | cons a x ih => rw [List.flatMap_cons, List.length_append, ih, a.property, List.length_cons]; ring
theorem flat_at [Inhabited T] {N : Usize} (x : List (Array T N)) {i c : ℕ} (hi : i < x.length) (hc : c < N.val) :
    (x.flatMap (·.val))[N.val * i + c]! = (x[i]!).val[c]! := by
  induction x generalizing i with
  | nil => simp at hi
  | cons a x ih =>
    have := a.property
    rw [List.flatMap_cons, List.getElem!_eq_getElem?_getD]
    cases i with
    | zero => simp [List.getElem?_append_left (show c < a.val.length by omega)]
    | succ i =>
      rw [List.getElem?_append_right (by rw [this]; nlinarith), this, show N.val * (i + 1) + c - N.val = N.val * i + c by rw [Nat.mul_succ]; omega,
        ← List.getElem!_eq_getElem?_getD, ih (by simpa using hi)]; simp
theorem join_loop {N : Usize} (inst : core.clone.Clone T) (hc : ∀ x, inst.clone x = ok x) (x : Slice (Array T N)) (out : alloc.vec.Vec T)
    (h : out.val.length + N.val * x.val.length ≤ Usize.max) (body : Span × alloc.vec.Vec T → Result (ControlFlow (Span × alloc.vec.Vec T) (alloc.vec.Vec T)))
    (hs : ∀ i it it' o, nextOf it = ok (some i, it') → body (it, o) = do
      let a ← Slice.index_usize x i
      let r ← alloc.vec.Vec.extend_from_slice inst o a.to_slice
      ok (cont (it', r)))
    (hd : ∀ it it' o, nextOf it = ok (none, it') → body (it, o) = ok (done o)) :
    loop body (⟨0#usize, x.len⟩, out) ⦃ r => r.val = out.val ++ x.val.flatMap (·.val) ⦄ := by
  refine index_loop _ (fun i (v : alloc.vec.Vec T) => v.val = out.val ++ (x.val.take i).flatMap (·.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi e hv
    have hi : i.val < x.val.length := by simpa using hi
    have : N.val * (i.val + 1) ≤ N.val * x.val.length := Nat.mul_le_mul_left _ hi
    rw [hs i it it' v e]
    step as ⟨a, ha⟩
    step with extend_spec' inst hc v a.to_slice (by
      rw [hv, List.length_append, length_flat, List.length_take, Nat.min_eq_left hi.le, to_slice_val, a.property]; rw [Nat.mul_succ] at this; omega) as ⟨w, hw⟩
    refine ⟨_, rfl, ?_⟩
    rw [hw, hv, List.take_add_one, List.getElem?_eq_getElem hi, List.flatMap_append, to_slice_val, ha]; simp
  · intro it it' v e hv
    rw [hd it it' v e]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hv⟩
/-- The residues of a vector in a row, and its words. -/
def flatOf (d : store.Data) : List U32 := residuesIn d ++ (fsOf d).flatMap (·.val) ++ (psOf d).flatMap (·.val)
def rowOf (d : store.Data) : List U64 := wideOf d ++ (lsOf d).flatMap (·.val) ++ (largeOf d).flatMap (·.val)
theorem flat_f_spec (out : alloc.vec.Vec U32) (x : Slice fq.F) (h : out.val.length + 11 * x.val.length ≤ Usize.max) :
    firm.fit.flat_f out x ⦃ r => r.val = out.val ++ x.val.flatMap (·.val) ⦄ := by
  unfold firm.fit.flat_f firm.fit.flat_f_loop
  refine join_loop core.clone.CloneU32 (fun _ => rfl) x out h _ (fun i it it' o e => ?_) fun it it' o e => ?_ <;>
    simp [firm.fit.flat_f_loop.body, e, lift]
theorem flat_p_spec (out : alloc.vec.Vec U32) (x : Slice fp.P) (h : out.val.length + 26 * x.val.length ≤ Usize.max) :
    firm.fit.flat_p out x ⦃ r => r.val = out.val ++ x.val.flatMap (·.val) ⦄ := by
  unfold firm.fit.flat_p firm.fit.flat_p_loop
  refine join_loop core.clone.CloneU32 (fun _ => rfl) x out h _ (fun i it it' o e => ?_) fun it it' o e => ?_ <;>
    simp [firm.fit.flat_p_loop.body, e, lift]
theorem flat_l_spec (out : alloc.vec.Vec U64) (x : Slice lam.Lam) (h : out.val.length + 256 * x.val.length ≤ Usize.max) :
    firm.fit.flat_l out x ⦃ r => r.val = out.val ++ x.val.flatMap (·.val) ⦄ := by
  unfold firm.fit.flat_l firm.fit.flat_l_loop
  refine join_loop core.clone.CloneU64 (fun _ => rfl) x out h _ (fun i it it' o e => ?_) fun it it' o e => ?_ <;>
    simp [firm.fit.flat_l_loop.body, e, lift]
theorem flat_large_spec (out : alloc.vec.Vec U64) (x : Slice large.Six) (h : out.val.length + 6 * x.val.length ≤ Usize.max) :
    firm.fit.flat_large out x ⦃ r => r.val = out.val ++ x.val.flatMap (·.val) ⦄ := by
  unfold firm.fit.flat_large firm.fit.flat_large_loop
  refine join_loop core.clone.CloneU64 (fun _ => rfl) x out h _ (fun i it it' o e => ?_) fun it it' o e => ?_ <;>
    simp [firm.fit.flat_large_loop.body, e, lift]
theorem flat_spec (d : store.Data) (h : (flatOf d).length ≤ Usize.max) : firm.fit.flat d ⦃ r => r.val = flatOf d ⦄ := by
  unfold firm.fit.flat
  replace h : (residuesIn d).length + 11 * (fsOf d).length + 26 * (psOf d).length ≤ Usize.max := by
    simp only [flatOf, List.length_append, length_flat] at h; exact h
  step as ⟨s, hs⟩
  step with toVec_spec core.clone.CloneU32 (fun _ => rfl) s as ⟨a, ha⟩
  step as ⟨s1, h1⟩
  step with flat_f_spec a s1 (by rw [ha, hs, h1]; omega) as ⟨b, hb⟩
  step as ⟨s2, h2⟩
  exact spec_mono (flat_p_spec b s2 (by rw [hb, ha, hs, h1, h2, List.length_append, length_flat]; exact h)) fun r hr => by
    rw [hr, hb, ha, hs, h1, h2, flatOf]
theorem row_spec (d : store.Data) (h : (rowOf d).length ≤ Usize.max) : firm.fit.words d ⦃ r => r.val = rowOf d ⦄ := by
  unfold firm.fit.words
  replace h : (wideOf d).length + 256 * (lsOf d).length + 6 * (largeOf d).length ≤ Usize.max := by
    simp only [rowOf, List.length_append, length_flat] at h; exact h
  step as ⟨s, hs⟩
  step as ⟨s1, h1⟩
  step with Usize.mul_spec (x := 256#usize) (y := s1.len) (by simp [h1]; omega) as ⟨i, hi⟩
  step with Usize.add_spec (x := s.len) (y := i) (by simp [hi, hs, h1]; omega) as ⟨i1, hi1⟩
  step as ⟨s2, h2⟩
  step with Usize.mul_spec (x := 6#usize) (y := s2.len) (by simp [h2]; omega) as ⟨i2, hi2⟩
  step with Usize.add_spec (x := i1) (y := i2) (by simp [hi, hi1, hi2, hs, h1, h2]; omega) as ⟨i3, hi3⟩
  step as ⟨s3, h3⟩
  step with extend_spec' core.clone.CloneU64 (fun _ => rfl) (alloc.vec.Vec.with_capacity U64 i3) s3 (by simp [h3]; omega) as ⟨a, ha⟩
  step as ⟨s4, h4⟩
  rw [with_capacity_val, List.nil_append, h3] at ha
  step with flat_l_spec a s4 (by rw [ha, h4]; omega) as ⟨b, hb⟩
  step as ⟨s5, h5⟩
  exact spec_mono (flat_large_spec b s5 (by rw [hb, ha, h4, h5, List.length_append, length_flat]; exact h)) fun r hr => by
    rw [hr, hb, ha, h4, h5, rowOf]

/-! ## Comparisons -/
/-- The result names a place under n that is bad, or there is none. -/
def Finds (bad : ℕ → Prop) (n : ℕ) : Option Usize → Prop
  | none => ∀ i < n, ¬ bad i
  | some p => p.val < n ∧ bad p.val
theorem find_loop (body : Span → Result (ControlFlow Span (Option Usize))) (bad : ℕ → Prop) (post : Option Usize → Prop) (b : Usize)
    (hs : ∀ (i : Usize) it it', i.val < b.val → nextOf it = ok (some i, it') → body it ⦃ r => (r = cont it' ∧ ¬ bad i.val) ∨ ∃ y, r = done y ∧ post y ⦄)
    (hd : ∀ it it', nextOf it = ok (none, it') → body it = ok (done none)) (hn : (∀ i < b.val, ¬ bad i) → post none) :
    loop body ⟨0#usize, b⟩ ⦃ post ⦄ := by
  refine span_scan stepsSize body (fun k => ∀ i < k, ¬ bad i) post _ b (by simp) ?_ ?_
  · intro i it it' _ hi e h
    refine spec_mono (hs i it it' hi e) fun r => Or.imp_left fun ⟨a, c⟩ => ⟨a, fun j hj => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    exacts [h j hj, c]
  · intro it it' e h
    rw [hd it it' e]
    exact (spec_ok _).2 ⟨_, rfl, hn (by simpa using h)⟩
theorem differs_values_spec (x y : Slice U32) (h : x.val.length ≤ y.val.length) :
    firm.fit.differs_values x y ⦃ Finds (fun i => x.val[i]! ≠ y.val[i]!) x.val.length ⦄ := by
  unfold firm.fit.differs_values firm.fit.differs_values_loop
  refine find_loop _ (fun i => x.val[i]! ≠ y.val[i]!) _ _ (fun i it it' hi e => ?_) (fun it it' e => by simp [firm.fit.differs_values_loop.body, e])
    (by simp [Finds])
  have hi : i.val < x.val.length := by simpa using hi
  simp only [firm.fit.differs_values_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at x i hi, slice_at y i (by omega), bne_iff_ne]
  split
  · exact (spec_ok _).2 (.inr ⟨_, rfl, hi, ‹_›⟩)
  · exact (spec_ok _).2 (.inl ⟨rfl, ‹_›⟩)
theorem differs_k_spec (x y : Slice k.K) (c : Usize) (h : c.val ≤ x.val.length) (h' : c.val ≤ y.val.length) :
    firm.fit.differs_k x y c ⦃ Finds (fun i => x.val[i]! ≠ y.val[i]!) c.val ⦄ := by
  unfold firm.fit.differs_k firm.fit.differs_k_loop
  refine find_loop _ (fun i => x.val[i]! ≠ y.val[i]!) _ _ (fun i it it' hi e => ?_) (fun it it' e => by simp [firm.fit.differs_k_loop.body, e]) id
  simp only [firm.fit.differs_k_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at x i (by omega), slice_at y i (by omega), words_ne, decide_eq_true_eq]
  split
  · exact (spec_ok _).2 (.inr ⟨_, rfl, hi, ‹_›⟩)
  · exact (spec_ok _).2 (.inl ⟨rfl, ‹_›⟩)
theorem xor_low {a b n : ℕ} : (a ^^^ b) &&& (2 ^ n - 1) = 0 ↔ a % 2 ^ n = b % 2 ^ n := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.xor_mod_two_pow, Nat.xor_eq_zero_iff]
theorem differs_wide_spec (x y : Slice U64) (bits : U64) {n : ℕ} (hb : bits.val = 2 ^ n - 1) (h : x.val.length ≤ y.val.length) :
    firm.fit.differs_wide x y bits ⦃ Finds (fun i => (x.val[i]!).val % 2 ^ n ≠ (y.val[i]!).val % 2 ^ n) x.val.length ⦄ := by
  unfold firm.fit.differs_wide firm.fit.differs_wide_loop
  refine find_loop _ (fun i => (x.val[i]!).val % 2 ^ n ≠ (y.val[i]!).val % 2 ^ n) _ _ (fun i it it' hi e => ?_)
    (fun it it' e => by simp [firm.fit.differs_wide_loop.body, e]) (by simp [Finds])
  have hi : i.val < x.val.length := by simpa using hi
  simp only [firm.fit.differs_wide_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at x i hi, slice_at y i (by omega), bne_iff_ne, Std.lift,
    ne_eq, UScalar.eq_equiv, UScalar.val_and, UScalar.val_xor, hb, show (0#u64 : U64).val = 0 from rfl, xor_low]
  split
  · exact (spec_ok _).2 (.inr ⟨_, rfl, hi, ‹_›⟩)
  · exact (spec_ok _).2 (.inl ⟨rfl, ‹_›⟩)
/-- The lowest bit that is set. -/
theorem lowest {x : ℕ} (h0 : x ≠ 0) (h : x < 2 ^ 64) : let t := (List.range 64).findIdx x.testBit
    t < 64 ∧ x.testBit t = true ∧ ∀ i < t, x.testBit i = false := by
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h0
  have lt : i < 64 := (Nat.pow_lt_pow_iff_right (by decide)).1 ((Nat.ge_two_pow_of_testBit hi).trans_lt h)
  have c : (List.range 64).findIdx x.testBit < (List.range 64).length := List.findIdx_lt_length_of_exists ⟨i, List.mem_range.2 lt, hi⟩
  refine ⟨by simpa using c, by simpa using List.findIdx_getElem (w := c), fun j hj => ?_⟩
  simpa using List.not_of_lt_findIdx hj
theorem differs_bits_spec (W : Words64) (x y : Slice U64) (w : Usize) {m : ℕ} (hx : x.val.length = m * w.val) (hy : y.val.length = m * w.val)
    (hw : w.val < 2 ^ 50) : firm.fit.differs_bits x y w ⦃ Finds (fun p => ∃ c < m, bit x.val (64 * (c * w.val) + p) ≠ bit y.val (64 * (c * w.val) + p))
      (64 * w.val) ⦄ := by
  unfold firm.fit.differs_bits firm.fit.differs_bits_loop
  have := umax W
  refine find_loop _ (fun i => x.val[i]! ≠ y.val[i]!) _ _ (fun i it it' hi e => ?_) (fun it it' e => by simp [firm.fit.differs_bits_loop.body, e])
    fun h p hp ⟨c, hc, ne⟩ => ne ?_
  · have hi : i.val < x.val.length := by simpa using hi
    have w0 : 0 < w.val := Nat.pos_of_ne_zero fun c => by simp [c] at hx; simp [hx] at hi
    simp only [firm.fit.differs_bits_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at x i hi, slice_at y i (by omega), bne_iff_ne, Std.lift]
    split <;> rename_i c
    · have low := lowest (x := (x.val[i.val]! ^^^ y.val[i.val]!).val) (fun z => c (UScalar.eq_of_val_eq z)) (UScalar.hBounds _)
      have := Nat.mod_lt i.val w0
      step as ⟨a, ha⟩
      step as ⟨b, hb⟩
      step as ⟨t, ht⟩
      rw [← ht] at low
      have et : (UScalar.cast .Usize t).val = t.val := by scalar_tac
      step as ⟨p, hp⟩
      refine .inr ⟨_, rfl, by omega, i.val / w.val, Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega), fun z => ?_⟩
      have d := Nat.div_add_mod' i.val w.val
      rw [bit_eq, bit_eq, show (64 * (i.val / w.val * w.val) + p.val) / 64 = i.val by omega,
        show (64 * (i.val / w.val * w.val) + p.val) % 64 = t.val by omega] at z
      have := low.2.1
      rw [UScalar.val_xor, Nat.testBit_xor, z, Bool.xor_self] at this
      cases this
    · exact (spec_ok _).2 (.inl ⟨rfl, fun z => z (UScalar.eq_of_val_eq (Nat.xor_eq_zero_iff.1 (by
        rw [← UScalar.val_xor, not_not.1 c]; rfl)))⟩)
  · have : c * w.val + w.val ≤ m * w.val := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hc
    rw [bit_eq, bit_eq, not_not.1 (h _ (by simp; omega))]

end Refine.SeedEngineFirm.Proof.Fit
