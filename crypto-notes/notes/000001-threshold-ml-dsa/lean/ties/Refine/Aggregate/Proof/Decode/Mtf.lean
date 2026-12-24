import Refine.Aggregate.Proof.Decode.Coef
open Refine.Aggregate.Packed aggregate_verify.table aggregate_verify.table.decode

namespace Refine.Aggregate.Load.Dec
open Aeneas Aeneas.Std Result Aeneas.Std.WP Refine.Aggregate.Packed.Dec aggregate_verify

def recI (x : I64 × I64 × I64) : Dec.Record := (x.1.val, x.2.1.val, x.2.2.val)

def keyW (a : Array U64 11#usize) : List ℕ := a.val.map (·.val)

def walkR (w : walk.Walk) : Dec.Walk := ⟨w.near.val.map recI, w.far.val.map recI, w.r0.val, w.off.val⟩

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]

theorem erase_step {α : Type} (l : List α) (i k : ℕ) (hk : k < l.length) :
    (l.take (k + 1)).eraseIdx i = (l.take k).eraseIdx i ++ if k = i then [] else [l[k]] := by
  rw [List.take_succ_eq_append_getElem hk]
  have hl : (l.take k).length = k := by simp; omega
  rcases Nat.lt_trichotomy k i with h | h | h
  · rw [List.eraseIdx_of_length_le (by simp; omega), List.eraseIdx_of_length_le (by omega), if_neg (by omega)]
  · subst h
    rw [List.eraseIdx_append_of_length_le (by omega), List.eraseIdx_of_length_le (l := l.take k) (by omega), hl]
    simp
  · rw [List.eraseIdx_append_of_lt_length (by omega), if_neg (by omega)]

@[step] theorem to_front_spec (list : Slice (I64 × I64 × I64)) (x : I64 × I64 × I64) (i : Usize) :
    rows.to_front list x i ⦃ out => out.val.map recI = toFront (list.val.map recI) (recI x) i.val ⦄ := by
  unfold rows.to_front rows.to_front_loop
  simp only [alloc.vec.Vec.with_capacity]
  step as ⟨o1, h1⟩
  have fin : ∀ o : List (I64 × I64 × I64), o = x :: (list.val.eraseIdx i.val).take 15 →
      o.map recI = toFront (list.val.map recI) (recI x) i.val := by
    rintro _ rfl
    simp [toFront, List.map_take, List.eraseIdx_map]
  refine loop.spec_decr_nat (fun s => list.length - s.2.val) (fun s => s.2.val ≤ list.length ∧
    s.1.val = x :: (list.val.take s.2.val).eraseIdx i.val ∧ s.1.val.length ≤ 16) _ _ _ ?_ ⟨by simp, by simpa using h1, by simp [h1]⟩
  rintro ⟨o, k⟩ ⟨a, b, c⟩
  dsimp only at a b c
  unfold rows.to_front_loop.body
  dsimp only
  split
  · have hk : k.val < list.val.length := by scalar_tac
    split
    · have ho : o.val.length < 16 := by scalar_tac
      apply spec_bind (Pₘ := fun o' : alloc.vec.Vec _ =>
        o'.val = x :: (list.val.take (k.val + 1)).eraseIdx i.val ∧ o'.val.length ≤ 16)
      · rw [erase_step _ _ _ hk]
        split
        · have : k.val ≠ i.val := by scalar_tac
          step as ⟨t, ht⟩
          step as ⟨o', h'⟩
          exact ⟨by rw [h', b, if_neg this, ht]; rfl, by simp [h']; omega⟩
        · have : k.val = i.val := by scalar_tac
          simp only [spec_ok]
          exact ⟨by rw [b, if_pos this, List.append_nil], c⟩
      · rintro o' ⟨d, e⟩
        step as ⟨k1, hk1⟩
        exact ⟨by scalar_tac, by rw [hk1]; exact d, e, by scalar_tac⟩
    · have ho : o.val.length = 16 := by scalar_tac
      simp only [spec_ok]
      refine fin _ ?_
      have p := List.prefix_iff_eq_take.1 ((List.take_prefix k.val list.val).eraseIdx i.val)
      rw [b] at ho ⊢
      rw [p, show ((list.val.take k.val).eraseIdx i.val).length = 15 by simpa using ho]
  · have hk : list.val.length ≤ k.val := by scalar_tac
    simp only [spec_ok]
    refine fin _ ?_
    rw [List.take_of_length_le hk] at b
    rw [b] at c ⊢
    rw [List.take_of_length_le (by simp only [List.length_cons] at c; omega)]

@[step] theorem new_record_spec (rd : Rd) (ch : Usize) (signed : Bool) (h : Good rd.s) (hc : ch.val ≤ 28) :
    rows.new_record CS rd ch signed ⦃ r rd' => IfOk r fun x =>
      Good rd'.s ∧ newRecord ch.val signed (cd rd.s) = (recI x, cd rd'.s) ⦄ := by
  unfold rows.new_record
  step as ⟨i1, e1⟩
  step as ⟨r, rd1, hr⟩
  refine tried hr fun a ⟨g1, f1⟩ => ?_
  dsimp only
  step as ⟨i2, e2⟩
  step as ⟨r, rd2, hr⟩
  refine tried hr fun b ⟨g2, f2⟩ => ?_
  dsimp only
  rw [e1] at f1
  rw [e2] at f2
  cases signed
  · simp only [Bool.false_eq_true, if_false]
    step as ⟨i3, e3⟩
    step as ⟨r, rd3, hr⟩
    refine tried hr fun c ⟨g3, f3⟩ => ?_
    rw [e3] at f3
    simp only [lift, bind_tc_ok]
    split
    · simp
    rename_i hle
    have m : (IScalar.hcast .U64 core.num.I64.MAX).val = 2 ^ 63 - 1 := by
      rw [IScalar.hcast_val_eq]; simp [I64.rMax]
    have hle : c.val ≤ 2 ^ 63 - 1 := by rw [← m]; scalar_tac
    have : (UScalar.hcast .I64 c).val = c.val := by
      rw [UScalar.hcast_val_eq]
      exact Int.bmod_eq_of_le (by simp) (by simp; omega)
    simp [g3, newRecord, f1, f2, f3, recI, this]
  · simp only [if_true]
    step as ⟨i3, e3⟩
    step as ⟨r, rd3, hr⟩
    refine tried hr fun c ⟨g3, f3⟩ => ?_
    rw [e3] at f3
    simp [g3, newRecord, f1, f2, f3, recI]

@[step] theorem mtf_spec (rd : Rd) (list : alloc.vec.Vec (I64 × I64 × I64)) (ch : Usize) (signed : Bool)
    (h : Good rd.s) (hc : ch.val ≤ 28) : rows.mtf CS rd list ch signed ⦃ r rd' list' => IfOk r fun x =>
      Good rd'.s ∧ mtf (list.val.map recI) ch.val signed (cd rd.s) = (recI x, list'.val.map recI, cd rd'.s) ⦄ := by
  unfold rows.mtf
  step as ⟨r, rd1, hr⟩
  refine tried hr fun a ⟨g1, f1⟩ => ?_
  dsimp only
  step as ⟨r, hr⟩
  refine tried hr fun i e => ?_
  dsimp only
  split
  · have h16 : a.val = 16 := by scalar_tac
    step as ⟨r, rd2, hr⟩
    refine tried hr fun x ⟨g2, f2⟩ => ?_
    dsimp only
    step as ⟨l, hl⟩
    simp only [ifOk_ok, mtf, f1, h16, if_true, f2, hl, e, g2, true_and, deref_val]
  · have h16 : ¬ a.val = 16 := by scalar_tac
    split
    swap
    · simp
    have hi : i.val < list.val.length := by scalar_tac
    step as ⟨x, hx⟩
    step as ⟨l, hl⟩
    have : (list.val.map recI).getD a.val (0, 0, 0) = recI x := by
      simp [← e, List.getD_eq_getElem?_getD, hi, hx]
    simp only [ifOk_ok, mtf, f1, h16, if_false, this, hl, e, g1, true_and, deref_val]

@[step] theorem add_spec (a b : I64) : walk.add a b ⦃ r => IfOk r fun x => x.val = a.val + b.val ⦄ := by
  unfold walk.add
  have := core.num.checked_add_IScalar_bv_spec a b
  simp only [lift, bind_tc_ok, I64.checked_add]
  cases h : core.num.checked_add_IScalar a b with
  | none => simp [core.option.Option.ok_or]
  | some z => rw [h] at this; simpa [core.option.Option.ok_or] using this.2.2.1

@[step] theorem read_start_spec (rd : Rd) (w : walk.Walk) (before : Slice (I64 × I64 × I64)) (k : Usize)
    (h : Good rd.s) : walk.read_start CS rd w before k ⦃ r rd' w' => IfOk r fun x => Good rd'.s ∧ w'.keys = w.keys ∧
      readStart (walkR w) (arr recI before.val) k.val (cd rd.s) = (recI x, walkR w', cd rd'.s) ⦄ := by
  unfold walk.read_start
  dsimp only
  split
  · have hk : k.val < before.val.length := by scalar_tac
    step as ⟨q, hq⟩
    step as ⟨r, rd1, l, hr⟩
    refine tried hr fun x ⟨g1, f1⟩ => ?_
    obtain ⟨q1, q2, q3⟩ := q
    obtain ⟨x1, x2, x3⟩ := x
    dsimp only
    step as ⟨r, hr⟩
    refine tried hr fun a e1 => ?_
    dsimp only
    step as ⟨r, hr⟩
    refine tried hr fun b e2 => ?_
    dsimp only
    step as ⟨r, hr⟩
    refine tried hr fun c e3 => ?_
    have f1 : mtf (walkR w).near 24 true (cd rd.s) = _ := f1
    simp only [spec_ok, ifOk_ok, readStart, arr_size, hk, if_true, arr_getD _ _ _ hk, ← hq, f1, uncurry'_pair]
    simp [g1, recI, e1, e2, e3, walkR]
  · have hk : ¬ k.val < before.val.length := by scalar_tac
    step as ⟨r, rd1, l, hr⟩
    refine tried hr fun x ⟨g1, f1⟩ => ?_
    obtain ⟨x1, x2, x3⟩ := x
    dsimp only
    step as ⟨r, hr⟩
    refine tried hr fun a e1 => ?_
    dsimp only
    step as ⟨r, hr⟩
    refine tried hr fun b e2 => ?_
    dsimp only
    step as ⟨r, hr⟩
    refine tried hr fun c e3 => ?_
    have f1 : mtf (walkR w).far 28 false (cd rd.s) = _ := f1
    simp only [spec_ok, ifOk_ok, readStart, arr_size, hk, if_false, f1, uncurry'_pair]
    simp [g1, recI, e1, e2, e3, walkR]

@[step] theorem read_strides_spec (rd : Rd) (kind : U64) (h : Good rd.s) :
    walk.read_strides CS rd kind ⦃ r rd' => IfOk r fun x =>
      Good rd'.s ∧ readStrides kind.val (cd rd.s) = ((x.1.val, x.2.val), cd rd'.s) ⦄ := by
  unfold walk.read_strides readStrides
  simp only [UScalar.eq_equiv]
  by_cases h0 : kind.val = 0
  · simp [h0, h]
  by_cases h1 : kind.val = 1
  · simp [h1, h]
  by_cases h2 : kind.val = 2
  · simp [h2, h]
  by_cases h3 : kind.val = 3
  · simp [h3, h]
  rw [if_neg (by simpa using h0), if_neg (by simpa using h1), if_neg (by simpa using h2), if_neg (by simpa using h3)]
  step as ⟨r, rd1, hr⟩
  refine tried hr fun a ⟨g1, f1⟩ => ?_
  dsimp only
  step as ⟨r, rd2, hr⟩
  refine tried hr fun b ⟨g2, f2⟩ => ?_
  have f1 : v 32 (cd rd.s) = _ := f1
  have f2 : v 32 (cd rd1.s) = _ := f2
  simp [h0, h1, h2, h3, f1, f2, g2]

@[step] theorem read_run_coef_spec (rd : Rd) (coefs : Slice (field.E 4#usize)) (given : Bool) (h : Good rd.s) :
    walk.read_run_coef CS rd coefs given ⦃ r rd' => IfOk r fun x =>
      Good rd'.s ∧ readRunCoef (arr lim coefs.val) given (cd rd.s) = (lim x, cd rd'.s) ⦄ := by
  unfold walk.read_run_coef readRunCoef
  cases given
  · simp only [Bool.false_eq_true, if_false]
    step with one_lim as ⟨e, he⟩
    simp [h, he]
  · simp only [if_true]
    step as ⟨r, rd1, hr⟩
    refine tried hr fun a ⟨g1, f1⟩ => ?_
    dsimp only
    split
    · simp
    step as ⟨r, hr⟩
    have f1 : v 33 (cd rd.s) = _ := f1
    exact hr.mono fun y hy => ⟨g1, by simp only [f1, hy, and_self]⟩

theorem list_four {α : Type} (l : List α) (h : l.length = 4) : l = [l[0], l[1], l[2], l[3]] := by
  rcases l with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩⟩ <;> first | rfl | (simp at h)

theorem four_spec (e : field.E 4#usize) : terms.four e ⦃ a => a.val = e.val ⦄ := by
  unfold terms.four
  have : e.val.length = 4 := by simp
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  rw [if_pos (by decide)]
  step as ⟨d, hd⟩
  rw [ha, hb, hc, hd]
  exact (list_four _ this).symm

theorem hcast_nat (x : I64) (h : ¬ x < 0#i64) : (IScalar.hcast .U64 x).val = x.val.toNat := by
  rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt (by scalar_tac) (by simp; scalar_tac)]

@[step] theorem read_run_spec (rd : Rd) (w : walk.Walk) (before : Slice (I64 × I64 × I64)) (k : Usize)
    (coefs : Slice (field.E 4#usize)) (h : Good rd.s) :
    walk.read_run CS rd w before k coefs ⦃ r rd' w' => IfOk r fun x => Good rd'.s ∧ w'.keys = w.keys ∧
      readRun (arr lim coefs.val) (walkR w) (arr recI before.val) k.val (cd rd.s) =
        ((keyW x.1, recI x.2), walkR w', cd rd'.s) ⦄ := by
  unfold walk.read_run
  step as ⟨r, rd1, hr⟩
  refine tried hr fun a ⟨g1, f1⟩ => ?_
  dsimp only
  split
  · simp
  step as ⟨i, _⟩
  split
  · simp
  step as ⟨kind, hk⟩
  step as ⟨r, rd2, w1, hr⟩
  refine tried hr fun ⟨r0, c0, len⟩ ⟨g2, k2, f2⟩ => ?_
  simp only [uncurry_apply_pair]
  split
  · simp
  rename_i p0
  split
  · simp
  rename_i p1
  split
  · simp
  rename_i p2
  step as ⟨r, rd3, hr⟩
  refine tried hr fun ⟨sr, sc⟩ ⟨g3, f3⟩ => ?_
  simp only [uncurry_apply_pair]
  split
  · simp
  step as ⟨r, rd4, hr⟩
  refine tried hr fun c ⟨g4, f4⟩ => ?_
  dsimp only
  step with four_spec as ⟨e, he⟩
  step as ⟨off, ho⟩
  simp only [lift, bind_tc_ok]
  step as ⟨e0, h0⟩
  step as ⟨e1, h1⟩
  step as ⟨e2, h2⟩
  step as ⟨e3, h3⟩
  have f1 : v 23 (cd rd.s) = _ := f1
  have d : decide (a ≥ 8#u64) = decide (8 ≤ a.val) := by simp only [decide_eq_decide]; scalar_tac
  have l : lim c = (e0.val, e1.val, e2.val, e3.val) := by
    refine lim_val ?_
    rw [← he, h0, h1, h2, h3]
    exact list_four _ (by simp)
  rw [hk] at f3
  rw [d] at f4
  refine ⟨g4, k2, ?_⟩
  simp only [readRun, f1, f2, f3, f4, l]
  simp [keyW, recI, walkR, ho, hcast_nat _ p0, hcast_nat _ p1, hcast_nat len (by scalar_tac)]

end Refine.Aggregate.Load.Dec
