import Refine.Stateless.Proof.KeysRead
/-! # Reading the marks, the names and the sets of key tags -/
noncomputable section
namespace Refine.Stateless.Stored
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Rust.Scalar nunatak_stateless
open Refine.Nunatak (RustTag set_at zeros slice_read vec_write Q_val at_array)

theorem set_get {T : Type} [Inhabited T] {N : Usize} (a : Std.Array T N) (i : Usize) (v : T) (h : i.val < N.val) (j : ℕ) :
    (a.set i v).val[j]! = if j = i.val then v else a.val[j]! := by
  rw [Std.Array.set_val_eq, set_at _ _ _ _ (by simpa using h)]
theorem numberAt_one (l : List U8) (a : ℕ) (h : a < l.length) : numberAt l a 1 = (l[a]!).val := by
  rw [numberAt, List.drop_eq_getElem_cons h, List.take_succ_cons, List.take_zero, getElem!_pos l a h]
  simp [number, bytes]
theorem numberAt_succ (l : List U8) (a n : ℕ) (h : a < l.length) :
    numberAt l a (n + 1) = (l[a]!).val + 256 * numberAt l (a + 1) n := by
  rw [numberAt, List.drop_eq_getElem_cons h, List.take_succ_cons, getElem!_pos l a h]
  rfl
theorem numberAt_two (l : List U8) (a : ℕ) (h : a + 2 ≤ l.length) : numberAt l a 2 = u2 l a := by
  rw [numberAt_succ _ _ _ (by omega), numberAt_one _ _ (by omega), u2]
theorem numberAt_three (l : List U8) (a : ℕ) (h : a + 3 ≤ l.length) : numberAt l a 3 = u3 l a := by
  rw [numberAt_succ _ _ _ (by omega), numberAt_two _ _ (by omega), u2, u3, Nat.add_assoc a 1 1]; omega
/-- Bit l of a byte. -/
theorem bit_of {x y z : U8} {l : ℕ} (hy : y.val = x.val >>> l) (hz : z.val = (y &&& 1#u8).val) :
    z.val = (x.val.testBit l).toNat := by
  rw [hz, UScalar.val_and, hy, show (1#u8).val = 1 from rfl, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow,
    Nat.toNat_testBit]
@[step] theorem sets_in_spec (f : U8) :
    keys.sets_in f ⦃ n => n.val = if f.val = 0 then 0 else if f.val = 3 then 2 else 1 ⦄ := by
  obtain ⟨f0, -, -, f3, -⟩ := forms
  unfold keys.sets_in
  refine spec_ite (fun c => (spec_ok _).2 (by rw [if_pos (by rw [c, f0])]; rfl)) fun c => ?_
  have n0 : f.val ≠ 0 := fun e => c (UScalar.eq_of_val_eq (e.trans f0.symm))
  refine spec_ite (fun d => (spec_ok _).2 (by rw [if_neg n0, if_pos (by rw [d, f3])]; rfl)) fun d => (spec_ok _).2 ?_
  rw [if_neg n0, if_neg fun e => d (UScalar.eq_of_val_eq (e.trans f3.symm))]; rfl
theorem read_marks_spec (b : Slice U8) (h : 31049 ≤ b.val.length) :
    keys.read_marks b ⦃ m => ∀ k < 4, (m.val[k]!).val = markAt b.val k ⦄ := by
  have hm := marks_len
  obtain ⟨-, -, -, -, f4⟩ := forms
  unfold keys.read_marks
  step as ⟨n, en⟩
  refine spec_ite (fun c => (spec_ok _).2 fun k hk => ?_) fun c => ?_
  · rw [markAt, if_pos (by scalar_tac)]
    unfold keys.WHOLE
    interval_cases k <;> first | rfl | exact f4
  have ne : b.val.length ≠ 258885 := by scalar_tac
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨a, ea⟩
  step as ⟨s, sb, es, esb⟩
  step as ⟨i5, e5⟩
  have va : a.val = b.val.length - 72 := by scalar_tac
  step with range_spec b a i5 (by omega) as ⟨s1, f1⟩
  rw [show i5.val - a.val = 4 by omega, va] at f1
  have l1 : s1.val.length = 4 := f1 ▸ seg_length (by omega)
  step as ⟨s2, f2⟩
  step as ⟨s3, f3⟩
  step as ⟨k, hk⟩
  rw [esb, f2, copied _ _ l1, f1, markAt, if_neg ne, numberAt_one _ _ (by omega), seg]
  simp [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hk]
theorem unnamed : bytes link.UNNAMED.val = List.replicate 64 0 := by unfold link.UNNAMED; rfl
theorem read_names_spec (b : Slice U8) (me : Usize) (fl : U8) (h : 31049 ≤ b.val.length) :
    keys.read_names b me fl ⦃ a ok' => (∀ j < 4, bytes (a.val[j]!).val = nameAt b.val j) ∧ (ok' = true ↔
      (b.val.length ≠ 258885 → ∀ j < 4, (nameAt b.val j = List.replicate 64 0 ↔ j = me.val ∨ fl.val.testBit j))) ⦄ := by
  have hm := marks_len; have hp := parties; have hn := name_bytes; have := b.property
  unfold keys.read_names
  step as ⟨n, en⟩
  refine spec_ite (fun c => (spec_ok _).2 ?_) fun c => ?_
  · have e : b.val.length = 258885 := by scalar_tac
    refine ⟨fun j hj => ?_, by simp [e]⟩
    rw [nameAt, if_pos e, ← unnamed]
    interval_cases j <;> rfl
  have ne : b.val.length ≠ 258885 := by scalar_tac
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨i5, e5⟩
  step as ⟨i6, e6⟩
  step as ⟨a, ea⟩
  have va : a.val = b.val.length - 328 := by scalar_tac
  unfold keys.read_names_loop
  refine index_loop _ (fun n (x : Std.Array (Std.Array U8 64#usize) 4#usize × Bool) =>
    (∀ j < n, bytes (x.1.val[j]!).val = nameAt b.val j) ∧ (x.2 = true ↔
      ∀ j < n, (nameAt b.val j = List.replicate 64 0 ↔ j = me.val ∨ fl.val.testBit j))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro l it it' ⟨x, f⟩ hl e ⟨h1, h2⟩
    simp only [keys.read_names_loop.body, e, bind_tc_ok]
    dsimp only at h1 h2
    rw [hp] at hl
    step as ⟨y, back, ey, eb⟩
    step as ⟨s, sb, es, esb⟩
    step as ⟨i, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨j3, g3⟩
    step as ⟨j4, g4⟩
    rw [hn] at e0 g3
    step with range_spec b i1 j4 (by omega) as ⟨s1, f1⟩
    rw [show j4.val - i1.val = 64 by omega, show i1.val = b.val.length - 328 + 64 * l.val by omega] at f1
    have l1 : s1.val.length = 64 := f1 ▸ seg_length (by omega)
    step as ⟨s2, f2⟩
    have at' (k : ℕ) : (back (sb s2)).val[k]! = if k = l.val then sb s2 else x.val[k]! := by
      rw [eb]; exact set_get _ _ _ hl k
    have nm : bytes (sb s2).val = nameAt b.val l.val := by rw [esb, f2, copied _ _ l1, f1, nameAt, if_neg ne, seg]
    step with at_array as ⟨a2, ea2⟩
    step as ⟨s3, f3⟩
    step
    have held : (if l != me then do
          let i5 ← fl >>> l
          let i6 ← lift (i5 &&& 1#u8)
          ok (decide (i6 = 0#u8))
        else ok false : Result Bool) ⦃ r => r = true ↔ ¬ (l.val = me.val ∨ fl.val.testBit l.val) ⦄ := by
      refine spec_ite (fun c => ?_) fun c => (spec_ok _).2 (by simp [show l.val = me.val by scalar_tac])
      have : l.val ≠ me.val := by scalar_tac
      step as ⟨u, eu⟩
      step as ⟨v, ev⟩
      have := bit_of eu ev
      rw [decide_eq_true_iff, UScalar.eq_equiv, this]
      cases fl.val.testBit l.val <;> simp [*]
    step with held as ⟨hd, ehd⟩
    have all (k) (hk : k < l.val + 1) : bytes ((back (sb s2)).val[k]!).val = nameAt b.val k := by
      rw [at']; split_ifs with w
      exacts [w ▸ nm, h1 k (by omega)]
    refine spec_ite (fun c => ?_) fun c => (spec_ok _).2 ⟨_, rfl, all, ?_⟩
    · step with at_array as ⟨a3, ea3⟩
      rw [array_ne, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, all, ?_⟩
      have z : a3 = link.UNNAMED ↔ nameAt b.val l.val = List.replicate 64 0 := by
        rw [← all l.val (by omega), ← ea3, ← unnamed, bytes_inj, Std.Array.eq_iff]
      rw [Nat.forall_lt_succ_right, ← h2, ← z]
      dsimp only
      generalize (l.val = me.val ∨ fl.val.testBit l.val = true) = P at ehd ⊢
      clear z ea3
      by_cases w : a3 = link.UNNAMED <;> by_cases p : P <;> cases hd <;> simp [w, p, c] at ehd ⊢
    · rw [Nat.forall_lt_succ_right, ← h2]; simp [c]
  · rintro it it' ⟨x, f⟩ e ⟨h1, h2⟩
    simp only [keys.read_names_loop.body, e, bind_tc_ok]
    rw [hp] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, h1, h2.trans ⟨fun a _ => a, fun a => a ne⟩⟩
theorem setsEnd_succ (l : List U8) (n : ℕ) : setsEnd l (n + 1) = setsEnd l n +
    76032 * if markAt l (1 + n) = 0 then 0 else if markAt l (1 + n) = 3 then 2 else 1 := by
  rw [setsEnd, setsEnd, Finset.sum_range_succ, Nat.mul_add, Nat.add_assoc]
theorem setsEnd_zero (l : List U8) : setsEnd l 0 = 30721 := by simp [setsEnd]
theorem setsEnd_mono (l : List U8) {m n : ℕ} (h : m ≤ n) : setsEnd l m ≤ setsEnd l n := by
  induction h with
  | refl => rfl
  | step _ ih => rw [setsEnd_succ]; omega
theorem setsEnd_le (l : List U8) (n : ℕ) : setsEnd l n ≤ 30721 + 152064 * n := by
  induction n with
  | zero => rw [setsEnd_zero]
  | succ n ih => rw [setsEnd_succ]; split_ifs <;> omega
theorem setsEnd_short {l : List U8} (h : l.length = 258885) : setsEnd l 3 = 258817 := by
  simp [setsEnd, markAt, h]
theorem marks_fit_spec (l : List U8) (me : Usize) (m : Std.Array U8 4#usize) (n : Usize) (hme : me.val < 4)
    (hm : ∀ k < 4, (m.val[k]!).val = markAt l k) : keys.marks_fit me m n ⦃ r => r = true ↔
      markAt l 0 < 16 ∧ (markAt l 0).testBit me.val = false ∧ (∀ i < 3, markAt l (1 + i) ≤ 4) ∧
      (n.val = 258885 ∨ n.val = setsEnd l 3 + 328) ⦄ := by
  have h4 := marks_len; have big := usize_big
  obtain ⟨-, -, -, -, f4⟩ := forms
  unfold keys.marks_fit
  step with at_array as ⟨x, ex⟩
  have vx : x.val = markAt l 0 := by rw [ex]; exact hm 0 (by omega)
  have first : (if x < 16#u8 then do
        let i1 ← Array.index_usize m 0#usize
        let i2 ← i1 >>> me
        let i3 ← lift (i2 &&& 1#u8)
        ok (decide (i3 = 0#u8))
      else ok false : Result Bool) ⦃ r => r = true ↔ markAt l 0 < 16 ∧ (markAt l 0).testBit me.val = false ⦄ := by
    refine spec_ite (fun c => ?_) fun c => (spec_ok _).2 (by simp [show ¬ markAt l 0 < 16 by scalar_tac])
    have : markAt l 0 < 16 := by scalar_tac
    step with at_array as ⟨y, ey⟩
    step as ⟨u, eu⟩
    step as ⟨v, ev⟩
    have := bit_of eu ev
    rw [decide_eq_true_iff, UScalar.eq_equiv, this, ey, hm 0 (by omega)]
    cases (markAt l 0).testBit me.val <;> simp [*]
  step with first as ⟨fit, efit⟩
  have loop : keys.marks_fit_loop ⟨1#usize, keys.MARKS⟩ m fit 0#usize ⦃ f s =>
      (f = true ↔ fit = true ∧ ∀ i < 3, markAt l (1 + i) ≤ 4) ∧ 30721 + 76032 * s.val = setsEnd l 3 ⦄ := by
    unfold keys.marks_fit_loop
    refine index_loop _ (fun k (y : Bool × Usize) => 1 ≤ k ∧ (y.1 = true ↔ fit = true ∧ ∀ i < k - 1, markAt l (1 + i) ≤ 4) ∧
      30721 + 76032 * y.2.val = setsEnd l (k - 1)) _ _ _ _ (by simp [h4]) (by simp [setsEnd_zero]) ?_ ?_
    · rintro k it it' ⟨f, s⟩ hk e ⟨h0, h1, h2⟩
      simp only [keys.marks_fit_loop.body, e, bind_tc_ok]
      dsimp only at h1 h2
      rw [h4] at hk
      have bound := setsEnd_le l (k.val - 1)
      have vk : (m.val[k.val]!).val = markAt l (1 + (k.val - 1)) := by rw [hm _ hk]; congr 1; omega
      have test : (if f = true then do
            let i ← Array.index_usize m k
            ok (decide (i ≤ keys.SHARED))
          else ok false : Result Bool) ⦃ r => r = true ↔ f = true ∧ markAt l (1 + (k.val - 1)) ≤ 4 ⦄ := by
        refine spec_ite (fun c => ?_) fun c => (spec_ok _).2 (by simp [c])
        step with at_array as ⟨y, ey⟩
        rw [decide_eq_true_iff, ← vk, ← ey, ← f4]; simp [c]
      step with test as ⟨f', ef⟩
      step with at_array as ⟨y, ey⟩
      step as ⟨c, ec⟩
      have c2 : c.val ≤ 2 := by rw [ec]; split_ifs <;> omega
      step as ⟨s', es⟩
      refine ⟨_, rfl, by omega, ?_, ?_⟩
      · rw [show k.val + 1 - 1 = k.val - 1 + 1 by omega, Nat.forall_lt_succ_right, ef, h1, and_assoc]
      · rw [show k.val + 1 - 1 = k.val - 1 + 1 by omega, setsEnd_succ, ← h2, ← vk, ← ey, ← ec, es]; omega
    · rintro it it' ⟨f, s⟩ e ⟨-, h1, h2⟩
      simp only [keys.marks_fit_loop.body, e, bind_tc_ok]
      rw [h4] at h1 h2
      exact (spec_ok _).2 ⟨_, rfl, h1, h2⟩
  step with loop as ⟨f, s, ef, es⟩
  have bound := setsEnd_le l 3
  refine spec_ite (fun c => ?_) fun c => (spec_ok _).2 ⟨nofun, fun h => absurd (ef.2 ⟨efit.2 ⟨h.1, h.2.1⟩, h.2.2.1⟩) c⟩
  obtain ⟨a1, a2⟩ := ef.1 c
  step as ⟨i1, e1⟩
  refine spec_ite (fun d => (spec_ok _).2 ⟨fun _ => ⟨(efit.1 a1).1, (efit.1 a1).2, a2, .inl (by rw [d, e1])⟩, fun _ => rfl⟩) fun d => ?_
  have d' : n.val ≠ 258885 := fun w => d (UScalar.eq_of_val_eq (w.trans e1.symm))
  step*

/-! ## The sets of key tags -/

/-- The vector v holds the set at the place p of l, or nothing. -/
def SetIs (l : List U8) (p : Option ℕ) (v : List RustTag) : Prop := (p = none → v = []) ∧ ∀ a, p = some a →
  v.length = 2816 ∧ ∀ n < 2816, ∀ r < 9, ((v[n]!).val[r]!).val = u3 l (a + 27 * n + 3 * r)
def Small (l : List U8) (p : Option ℕ) : Prop := ∀ a, p = some a → ∀ n < 2816, ∀ r < 9, u3 l (a + 27 * n + 3 * r) < q
theorem tags_clone (v : alloc.vec.Vec RustTag) :
    alloc.vec.CloneVec.clone (core.clone.CloneArray 9#usize core.clone.CloneU32) v = ok v := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (Slice.clone_spec (s := v.slice)
    (clone := (core.clone.CloneArray 9#usize core.clone.CloneU32).clone) fun x _ => by
      obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32 x fun _ _ => rfl)
      exact e)
  simp [alloc.vec.CloneVec.clone, e, ← h]
theorem read_sets_spec (b : Slice U8) (a : Usize) (f : U8) (hf : f.val ≤ 4)
    (h : a.val + 76032 * (if f.val = 0 then 0 else if f.val = 3 then 2 else 1) ≤ b.val.length) :
    keys.read_sets b a f ⦃ x y o =>
      SetIs b.val (if f.val = 0 ∨ f.val = 2 then none else some a.val) x.val ∧
      SetIs b.val (if f.val = 0 ∨ f.val = 1 then none else some (a.val + if f.val = 3 then 76032 else 0)) y.val ∧
      (o.val = 0 ↔ Small b.val (if f.val = 0 ∨ f.val = 2 then none else some a.val) ∧
        Small b.val (if f.val = 0 ∨ f.val = 1 then none else some (a.val + if f.val = 3 then 76032 else 0))) ⦄ := by
  obtain ⟨f0, f1, f2, f3, f4⟩ := forms
  have := b.property
  have nil : SetIs b.val none (alloc.vec.Vec.new RustTag).val := ⟨fun _ => rfl, nofun⟩
  have no : Small b.val none := nofun
  have full {p : ℕ} {v : List RustTag} (l : v.length = 2816)
    (e : ∀ k < 2816, ∀ r < 9, ((v[k]!).val[r]!).val = u3 b.val (p + 27 * k + 3 * r)) : SetIs b.val (some p) v :=
    ⟨nofun, fun _ w => Option.some.inj w ▸ ⟨l, e⟩⟩
  have small {p : ℕ} : Small b.val (some p) ↔ ∀ k < 2816, ∀ r < 9, u3 b.val (p + 27 * k + 3 * r) < q :=
    ⟨fun s => s p rfl, fun s _ w => Option.some.inj w ▸ s⟩
  have val {c : U8} {n : ℕ} (e : c.val = n) : f = c ↔ f.val = n := by rw [UScalar.eq_equiv, e]
  unfold keys.read_sets
  refine spec_ite (fun c => ?_) fun c => ?_
  · have := (val f0).1 c
    exact (spec_ok _).2 (by simp only [this, true_or, if_true]; exact ⟨nil, nil, fun _ => ⟨no, no⟩, fun _ => rfl⟩)
  have n0 := mt (val f0).2 c
  rw [if_neg n0] at h
  step with read_tags_spec b a (by split_ifs at h <;> omega) as ⟨v, o, l, ev, eo⟩
  refine spec_ite (fun c => ?_) fun c => ?_
  · have := (val f1).1 c
    exact (spec_ok _).2 (by simp +decide only [this, if_true, if_false]; exact ⟨full l ev, nil, by rw [eo, small]; simp [no]⟩)
  have n1 := mt (val f1).2 c
  refine spec_ite (fun c => ?_) fun c => ?_
  · have := (val f2).1 c
    exact (spec_ok _).2 (by
      simp +decide only [this, if_true, if_false, Nat.add_zero]; exact ⟨nil, full l ev, by rw [eo, small]; simp [no]⟩)
  have n2 := mt (val f2).2 c
  refine spec_ite (fun c => ?_) fun c => ?_
  · have := (val f4).1 c
    rw [tags_clone, bind_tc_ok]
    exact (spec_ok _).2 (by
      simp +decide only [this, if_true, if_false, Nat.add_zero]; exact ⟨full l ev, full l ev, by rw [eo, small, and_self]⟩)
  have n4 := mt (val f4).2 c
  have three : f.val = 3 := by omega
  rw [if_pos three] at h
  step as ⟨i, ei⟩
  step as ⟨a', ea⟩
  step with read_tags_spec b a' (by omega) as ⟨v', o', l', ev', eo'⟩
  step as ⟨z, ez⟩
  rw [ea, ei] at ev' eo'
  simp +decide only [three, if_true, if_false]
  exact ⟨full l ev, full l' ev', by rw [ez, UScalar.val_or, Nat.or_eq_zero_iff, eo, eo', small, small]⟩
theorem setAt_givers (l : List U8) {me w : ℕ} (hme : me < 4) (hw : w < 4) (ne : w ≠ me) :
    let f := markAt l (1 + slot me w); let a := setsEnd l (slot me w)
    setAt l me w (lower me w) = (if f = 0 ∨ f = 2 then none else some a) ∧
    setAt l me w (higher me w) = if f = 0 ∨ f = 1 then none else some (a + if f = 3 then 76032 else 0) := by
  obtain ⟨-, -, a1, a2, a3, a4, a5, a6, -⟩ := givers_are hme hw ne
  simp [setAt, rank_eq, ne, a1, a2, a3, a4, a5, a6]
theorem setAt_none (l : List U8) {me w g : ℕ} (h : w = me ∨ g = me ∨ g = w) : setAt l me w g = none := by
  unfold setAt
  exact if_pos (by tauto)
theorem giver_cases {me w g : ℕ} (hme : me < 4) (hw : w < 4) (ne : w ≠ me) (hg : g < 4) :
    (g = me ∨ g = w) ∨ g = lower me w ∨ g = higher me w := by
  by_cases a : g = me
  · exact .inl (.inl a)
  by_cases b : g = w
  exacts [.inl (.inr b), .inr ((givers_are hme hw ne).2.2.2.2.2.2.2.2 g hg a b)]
theorem tags_body (b : Slice U8) (me : Usize) (m : Std.Array U8 4#usize) (w : Usize) (it it' x) (s n : Usize) (o : U32)
    (e : nextOf it = ok (some w, it')) (hme : me.val < 4) (hw : w.val < 4) (ne : w.val ≠ me.val) (hn : n.val < 4)
    (hf : (m.val[n.val]!).val ≤ 4) (h : s.val + 76032 * (if (m.val[n.val]!).val = 0 then 0 else
      if (m.val[n.val]!).val = 3 then 2 else 1) ≤ b.val.length) :
    keys.Keys.read_key_tags_loop.body me b m it x s n o ⦃ r => ∃ (i1 i2 : Usize) (lo hi : alloc.vec.Vec RustTag)
      (s' n' : Usize) (o' : U32), r = cont (it', x.set w (((x.val[w.val]!).set i1 lo).set i2 hi), s', n', o') ∧
      i1.val = lower me.val w.val ∧ i2.val = higher me.val w.val ∧ let f := (m.val[n.val]!).val
      SetIs b.val (if f = 0 ∨ f = 2 then none else some s.val) lo.val ∧
      SetIs b.val (if f = 0 ∨ f = 1 then none else some (s.val + if f = 3 then 76032 else 0)) hi.val ∧
      s'.val = s.val + 76032 * (if f = 0 then 0 else if f = 3 then 2 else 1) ∧ n'.val = n.val + 1 ∧
      (o'.val = 0 ↔ o.val = 0 ∧ Small b.val (if f = 0 ∨ f = 2 then none else some s.val) ∧
        Small b.val (if f = 0 ∨ f = 1 then none else some (s.val + if f = 3 then 76032 else 0))) ⦄ := by
  have := b.property
  obtain ⟨g1, g2, -⟩ := givers_are hme hw ne
  simp only [keys.Keys.read_key_tags_loop.body, e, bind_tc_ok]
  refine spec_ite (fun _ => ?_) fun c => absurd (show (w != me) = true by scalar_tac) c
  step with givers_spec me w hme hw ne as ⟨g, eg0, eg1⟩
  step with at_array as ⟨f, ef⟩
  rw [← ef] at hf h ⊢
  step with read_sets_spec b s f hf h as ⟨lo, hi, out, r1, r2, r3⟩
  step with at_array as ⟨i1, e1⟩
  have v1 : i1.val = lower me.val w.val := by rw [e1]; exact eg0
  step
  step
  step as ⟨a1, bk, ea1, ebk⟩
  step as ⟨v, bk1, ev, ebk1⟩
  step as ⟨a4, bk2, ea4, ebk2⟩
  step as ⟨a5, ea5⟩
  step with at_array as ⟨i2, e2⟩
  have v2 : i2.val = higher me.val w.val := by rw [e2]; exact eg1
  step
  step
  step as ⟨a7, bk3, ea7, ebk3⟩
  step as ⟨v', bk4, ev', ebk4⟩
  step as ⟨a10, bk5, ea10, ebk5⟩
  step as ⟨a11, ea11⟩
  step as ⟨o', eo⟩
  step with at_array as ⟨f', ef'⟩
  step as ⟨c4, ec4⟩
  rw [ef', ← ef] at ec4
  step as ⟨i5, e5⟩
  rw [← ec4] at h
  step as ⟨i6, e6⟩
  step as ⟨s', es⟩
  step as ⟨n', en⟩
  refine ⟨i1, i2, lo, hi, s', n', o', ?_, v1, v2, r1, r2, by rw [es, e6, e5, ec4], en,
    by rw [eo, UScalar.val_or, Nat.or_eq_zero_iff, r3]⟩
  have bang {T : Type} [Inhabited T] {l : List T} {i : ℕ} (h : i < l.length) : l[i] = l[i]! := (getElem!_pos l i h).symm
  have twice {T : Type} (y : Std.Array T 4#usize) (i : Usize) (u v : T) : (y.set i u).set i v = y.set i v := by
    simp [Std.Array.eq_iff, Std.Array.set_val_eq]
  replace ea1 := ea1.trans (bang _); replace ev := ev.trans (bang _); replace ea4 := ea4.trans (bang _)
  replace ea7 := ea7.trans (bang _); replace ev' := ev'.trans (bang _); replace ea10 := ea10.trans (bang _)
  have k1 : bk (bk1 v) = x := by rw [ebk1, ev, ← Nunatak.set_same, ebk, ea1, ← Nunatak.set_same]
  have k3 : bk3 (bk4 v') = bk2 a5 := by rw [ebk4, ev', ← Nunatak.set_same, ebk3, ea7, ← Nunatak.set_same]
  rw [k1] at ea4
  rw [k3] at ea10
  rw [ebk5, k3, ea11, ea10, ebk2, k1, twice, set_get _ _ _ hw, if_pos rfl, ea5, ea4]
theorem read_key_tags_spec (k : keys.Keys) (b : Slice U8) (m : Std.Array U8 4#usize) (hme : k.me.val < 4)
    (hm : ∀ i < 4, (m.val[i]!).val = markAt b.val i) (hf : ∀ i < 3, markAt b.val (1 + i) ≤ 4)
    (h : setsEnd b.val 3 ≤ b.val.length) (h0 : ∀ j < 4, ∀ g < 4, ((k.key_tags.val[j]!).val[g]!).val = []) :
    keys.Keys.read_key_tags k b m ⦃ o y => y = { k with key_tags := y.key_tags } ∧
      (∀ j < 4, ∀ g < 4, SetIs b.val (setAt b.val k.me.val j g) ((y.key_tags.val[j]!).val[g]!).val) ∧
      (o.val = 0 ↔ ∀ j < 4, ∀ g < 4, Small b.val (setAt b.val k.me.val j g)) ⦄ := by
  have h4 := parties; have := b.property
  have loop (p : Usize) (hp : p.val = 30721) : keys.Keys.read_key_tags_loop ⟨0#usize, params.PARTIES⟩ k.me k.key_tags b m p
      1#usize 0#u32 ⦃ a o => (∀ j < 4, ∀ g < 4, SetIs b.val (setAt b.val k.me.val j g) ((a.val[j]!).val[g]!).val) ∧
      (o.val = 0 ↔ ∀ j < 4, ∀ g < 4, Small b.val (setAt b.val k.me.val j g)) ⦄ := by
    unfold keys.Keys.read_key_tags_loop
    refine index_loop _ (fun n (x : Std.Array (Std.Array (alloc.vec.Vec RustTag) 4#usize) 4#usize × Usize × Usize × U32) =>
      x.2.1.val = setsEnd b.val (slot k.me.val n) ∧ x.2.2.1.val = 1 + slot k.me.val n ∧
      (∀ j < 4, ∀ g < 4, if j < n then SetIs b.val (setAt b.val k.me.val j g) ((x.1.val[j]!).val[g]!).val
        else ((x.1.val[j]!).val[g]!).val = []) ∧
      (x.2.2.2.val = 0 ↔ ∀ j < n, ∀ g < 4, Small b.val (setAt b.val k.me.val j g))) _ _ _ _ (by simp)
      ⟨by simp [slot, setsEnd_zero, hp], by simp [slot], fun j hj g hg => by simpa using h0 j hj g hg, by simp⟩ ?_ ?_
    · rintro w it it' ⟨x, s, n, o⟩ hw e ⟨h1, h2, h3, h5⟩
      dsimp only at h1 h2 h3 h5 ⊢
      rw [h4] at hw
      by_cases ne : w.val ≠ k.me.val
      · have sl : slot k.me.val w.val ≤ 2 := by unfold slot; split <;> omega
        obtain ⟨g1, g2, -⟩ := givers_are hme hw ne
        obtain ⟨s1, s2⟩ := setAt_givers b.val hme hw ne
        have nx := setsEnd_succ b.val (slot k.me.val w.val)
        have mono := setsEnd_mono b.val (show slot k.me.val w.val + 1 ≤ 3 by omega)
        have n4 : n.val < 4 := by omega
        have vf : (m.val[n.val]!).val = markAt b.val (1 + slot k.me.val w.val) := by rw [hm _ n4, h2]
        rw [← vf, ← h1] at s1 s2 nx
        refine spec_mono (tags_body b k.me m w it it' x s n o e hme hw ne n4 (vf ▸ hf _ (by omega))
          (nx ▸ mono.trans h)) ?_
        rintro _ ⟨i1, i2, lo, hi, s', n', o', rfl, v1, v2, r1, r2, es, en, r3⟩
        rw [← s1] at r1 r3
        rw [← s2] at r2 r3
        rw [← nx] at es
        clear s1 s2 nx vf mono e hm hf h h0
        refine ⟨_, rfl, by rw [slot_succ, if_neg ne]; exact es, by rw [slot_succ, if_neg ne]; dsimp only; omega,
          fun j hj g hg => ?_, ?_⟩
        · dsimp only
          rw [set_get _ _ _ hw]
          have old := h3 j hj g hg
          by_cases u : j = w.val
          · subst u
            rw [if_neg (lt_irrefl _)] at old
            rw [if_pos (Nat.lt_succ_self _), if_pos rfl, set_get _ _ _ (v2 ▸ g2), set_get _ _ _ (v1 ▸ g1.trans g2), v1, v2]
            by_cases u2 : g = higher k.me.val w.val
            · rw [if_pos u2, u2]; exact r2
            by_cases u1 : g = lower k.me.val w.val
            · rw [if_neg u2, if_pos u1, u1]; exact r1
            rw [if_neg u2, if_neg u1, setAt_none _ (.inr ((giver_cases hme hw ne hg).resolve_right (not_or.2 ⟨u1, u2⟩)))]
            exact ⟨fun _ => old, nofun⟩
          · rw [if_neg u]
            by_cases lt : j < w.val
            · rw [if_pos lt] at old; rwa [if_pos (Nat.lt_succ_of_lt lt)]
            · rw [if_neg lt] at old; rwa [if_neg (by omega)]
        · rw [r3, h5, Nat.forall_lt_succ_right (n := w.val)]
          refine and_congr_right fun _ => ⟨fun a g hg => ?_, fun a => ⟨a _ (g1.trans g2), a _ g2⟩⟩
          rcases giver_cases hme hw ne hg with u | rfl | rfl
          · rw [setAt_none _ (.inr u)]; exact nofun
          exacts [a.1, a.2]
      · have eq : w.val = k.me.val := not_not.1 ne
        simp only [keys.Keys.read_key_tags_loop.body, e, bind_tc_ok]
        refine spec_ite (fun c => absurd c (by scalar_tac)) fun _ => (spec_ok _).2 ⟨_, rfl, by rw [slot_succ, if_pos eq]; exact h1, by rw [slot_succ, if_pos eq]; exact h2,
          fun j hj g hg => ?_, ?_⟩
        · have := h3 j hj g hg
          by_cases lt : j < w.val
          · rw [if_pos lt] at this; rwa [if_pos (by omega)]
          · rw [if_neg lt] at this
            split_ifs with u
            · rw [setAt_none _ (.inl (by omega))]; exact ⟨fun _ => this, nofun⟩
            · exact this
        · rw [h5, Nat.forall_lt_succ_right (n := w.val)]
          exact ⟨fun a => ⟨a, fun g _ => by rw [setAt_none _ (.inl eq)]; exact nofun⟩, And.left⟩
    · rintro it it' ⟨x, s, n, o⟩ e ⟨-, -, h3, h5⟩
      simp only [keys.Keys.read_key_tags_loop.body, e, bind_tc_ok]
      rw [h4] at h3 h5
      exact (spec_ok _).2 ⟨_, rfl, fun j hj g hg => by simpa only [hj, if_true] using h3 j hj g hg, h5⟩
  unfold keys.Keys.read_key_tags
  step as ⟨p, ep⟩
  step with loop p ep as ⟨a, o, g1, g2⟩
  exact ⟨g1, g2⟩

/-! ## The flags -/

theorem nonzero_bit (k : Std.Array U8 32#usize) :
    keys.nonzero k ⦃ r => r.val ≤ 1 ∧ (r.val = 0 ↔ ∀ i < 32, (k.val[i]!).val = 0) ⦄ := by
  unfold keys.nonzero keys.nonzero_loop
  have key := index_loop (fun x : Span × U32 => keys.nonzero_loop.body k x.1 x.2)
    (fun n x => x.val < 2 ^ 8 ∧ (x.val = 0 ↔ ∀ i < n, (k.val[i]!).val = 0))
    (fun x => x.val < 2 ^ 8 ∧ (x.val = 0 ↔ ∀ i < 32, (k.val[i]!).val = 0)) 0#usize 32#usize 0#u32 (by simp) (by simp) ?_ ?_
  · step with key as ⟨x, h1, h2⟩
    step as ⟨i, ei⟩
    step as ⟨r, er⟩
    have z : (0#u32).val = 0 := rfl
    rw [er, ei, ← h2, show (core.num.U32.wrapping_sub 0#u32 x).val >>> 31 = _ from top_of_sub (k := 31) rfl (by simp) (by omega)]
    split <;> omega
  · intro i it it' x hi e ⟨h1, h2⟩
    simp only [keys.nonzero_loop.body, e, bind_tc_ok]
    step with at_array as ⟨y, ey⟩
    step as ⟨y', ey'⟩
    step as ⟨z, ez⟩
    have hy := y.hBounds
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [ez, UScalar.val_or, ey', wide]; exact Nat.or_lt_two_pow h1 hy
    · rw [ez, UScalar.val_or, Nat.or_eq_zero_iff, h2, Nat.forall_lt_succ_right, ey', wide, ey]
  · intro it it' x e h
    simp only [keys.nonzero_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem flags_loop (me : Usize) (a : Std.Array (Std.Array U8 32#usize) 4#usize) (x : Std.Array Bool 4#usize)
    (m : Std.Array U8 4#usize) (bad : U32) : keys.Keys.read_secrets_loop1 ⟨0#usize, params.PARTIES⟩ me a x m bad ⦃ y o =>
      (∀ j < 4, y.val[j]! = (m.val[0]!).val.testBit j) ∧ (o.val = 0 ↔ bad.val = 0 ∧ ∀ j < 4,
        ((∀ i < 32, ((a.val[j]!).val[i]!).val = 0) ↔ j = me.val ∨ (m.val[0]!).val.testBit j)) ⦄ := by
  have h4 := parties
  unfold keys.Keys.read_secrets_loop1
  refine index_loop _ (fun n (z : Std.Array Bool 4#usize × U32) => (∀ j < n, z.1.val[j]! = (m.val[0]!).val.testBit j) ∧
    (z.2.val = 0 ↔ bad.val = 0 ∧ ∀ j < n, ((∀ i < 32, ((a.val[j]!).val[i]!).val = 0) ↔ j = me.val ∨ (m.val[0]!).val.testBit j)))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro l it it' ⟨y, o⟩ hl e ⟨h1, h2⟩
    simp only [keys.Keys.read_secrets_loop1.body, e, bind_tc_ok]
    dsimp only at h1 h2
    rw [h4] at hl
    step with at_array as ⟨f, ef⟩
    step as ⟨u, eu⟩
    step as ⟨v, ev⟩
    have bit : decide (v = 1#u8) = (m.val[0]!).val.testBit l.val := by
      have := bit_of eu ev
      rw [ef] at this
      rw [Bool.eq_iff_iff, decide_eq_true_iff, UScalar.eq_equiv, this]
      cases (m.val[0]!).val.testBit l.val <;> simp
    step as ⟨_, back, _, eb⟩
    have all (k) (hk : k < l.val + 1) : (back (decide (v = 1#u8))).val[k]! = (m.val[0]!).val.testBit k := by
      rw [eb, set_get _ _ _ hl]; split_ifs with w
      exacts [w ▸ bit, h1 k (by omega)]
    refine spec_ite (fun c => ?_) fun c => ?_
    · have ne : l.val ≠ me.val := by scalar_tac
      step with at_array as ⟨t, et⟩
      rw [all _ (by omega)] at et
      step with at_array as ⟨p, ep⟩
      step with nonzero_bit p as ⟨z, z1, ez⟩
      step as ⟨h, eh⟩
      step as ⟨w, ew⟩
      step as ⟨o', eo⟩
      refine ⟨_, rfl, all, ?_⟩
      rw [eo, UScalar.val_or, Nat.or_eq_zero_iff, h2, Nat.forall_lt_succ_right (n := l.val), and_assoc, ← ep, ← ez, ← et, ew,
        UScalar.val_xor, eh]
      refine and_congr_right fun _ => and_congr_right fun _ => ?_
      obtain z | z : z.val = 0 ∨ z.val = 1 := by omega
      all_goals cases t <;> simp [z, ne]
    · have eq : l.val = me.val := by scalar_tac
      step with at_array as ⟨p, ep⟩
      step with nonzero_bit p as ⟨z, z1, ez⟩
      step as ⟨h, eh⟩
      step as ⟨w, ew⟩
      step as ⟨o', eo⟩
      refine ⟨_, rfl, all, ?_⟩
      rw [eo, UScalar.val_or, Nat.or_eq_zero_iff, h2, Nat.forall_lt_succ_right (n := l.val), and_assoc, ← ep, ← ez, ew,
        UScalar.val_xor, eh]
      simp [eq]
  · rintro it it' ⟨y, o⟩ e h
    simp only [keys.Keys.read_secrets_loop1.body, e, bind_tc_ok]
    rw [h4] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem read_secrets_spec (k : keys.Keys) (b : Slice U8) (m : Std.Array U8 4#usize) (hme : k.me.val < 4)
    (h : 30721 ≤ b.val.length) : keys.Keys.read_secrets k b m ⦃ o y => y.me = k.me ∧ y.pk = k.pk ∧ y.public = k.public ∧
      y.t0 = k.t0 ∧ y.rules = k.rules ∧ y.names = k.names ∧ y.key_tags = k.key_tags ∧
      y.kd.val = seg b.val 1 64 ∧ y.cookie.val = seg b.val 321 32 ∧
      (∀ j < 4, (y.seeds.val[j]!).val = seg b.val (65 + 32 * j) 32 ∧ (y.pair.val[j]!).val = seg b.val (193 + 32 * j) 32) ∧
      y.pieces.val[k.me.val]! = k.pieces.val[k.me.val]! ∧
      (∀ j < 4, j ≠ k.me.val → (y.pieces.val[j]!).val.length = 2816 ∧
        ∀ i < 2816, ((y.pieces.val[j]!).val[i]!).val = u3 b.val (5377 + 8448 * slot k.me.val j + 3 * i)) ∧
      (∀ j < 4, y.lacks.val[j]! = (m.val[0]!).val.testBit j) ∧
      (o.val = 0 ↔ (∀ i < 32, ((seg b.val (65 + 32 * k.me.val) 32)[i]!).val = 0) ∧
        (∀ j < 4, ((∀ i < 32, ((seg b.val (193 + 32 * j) 32)[i]!).val = 0) ↔ j = k.me.val ∨ (m.val[0]!).val.testBit j)) ∧
        ∀ j < 4, j ≠ k.me.val → ∀ i < 2816, u3 b.val (5377 + 8448 * slot k.me.val j + 3 * i) < q) ⦄ := by
  unfold keys.Keys.read_secrets
  step as ⟨s, sb, es, esb⟩
  step with range_spec b 1#usize 65#usize (by simp; omega) as ⟨s1, f1⟩
  have l1 : s1.val.length = 64 := f1 ▸ seg_length (by simp; omega)
  step as ⟨s2, f2⟩
  step as ⟨s3, f3⟩
  step
  step with keys_loop b k.seeds k.pair (by omega) as ⟨a1, a2, hk⟩
  step as ⟨s4, sb', es', esb'⟩
  step as ⟨i, ei⟩
  step with range_spec b 321#usize i (by simp; omega) as ⟨s5, f5⟩
  rw [ei] at f5
  have l5 : s5.val.length = 32 := f5 ▸ seg_length (by simp; omega)
  step as ⟨s6, f6⟩
  step with at_array as ⟨a3, e3⟩
  step as ⟨bad, z1⟩
  step with flags_loop k.me a2 k.lacks m bad as ⟨a5, bad1, g5, g6⟩
  step as ⟨p, ep⟩
  step with pieces_loop b k.me k.pieces bad1 bad1 p rfl ep hme (by omega) as ⟨a6, bad2, g2, g3, g4⟩
  refine ⟨by rw [esb, f2, copied _ _ l1, f1], by rw [esb', f6, copied _ _ l5, f5], hk, g2, g3, g5, ?_⟩
  rw [g4, g6, z1, e3, (hk _ hme).1, and_assoc]
  exact and_congr_right fun _ => and_congr_left fun _ => forall₂_congr fun j hj => by rw [(hk j hj).2]

end Refine.Stateless.Stored
