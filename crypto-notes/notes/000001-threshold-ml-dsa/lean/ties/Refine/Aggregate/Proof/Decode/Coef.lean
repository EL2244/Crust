import Refine.Aggregate.Proof.Decode.Coder
import Refine.Aggregate.Proof.Decode.Val
open aggregate_verify.table aggregate_verify.table.decode

namespace Refine.Aggregate.Load.Dec
open Aeneas Aeneas.Std Result Aeneas.Std.WP Refine.Aggregate.Packed.Dec aggregate_verify Refine.Aggregate.Load.Form

def arr {α β : Type} (f : α → β) (l : List α) : _root_.Array β := (l.map f).toArray

theorem arr_push {α β : Type} (f : α → β) (l : List α) (x) : arr f (l ++ [x]) = (arr f l).push (f x) := by simp [arr]
@[simp] theorem arr_nil {α β : Type} (f : α → β) : arr f [] = #[] := rfl
@[simp] theorem nats_nil {ty : UScalarTy} : nats ([] : List (UScalar ty)) = #[] := rfl
@[simp] theorem arr_size {α β : Type} (f : α → β) (l : List α) : (arr f l).size = l.length := by simp [arr]
theorem arr_getD {α β : Type} (f : α → β) (l : List α) (i : ℕ) (h : i < l.length) (d) : (arr f l).getD i d = f l[i] := by
  simp [arr, h]

theorem cast_usize {ty : UScalarTy} (x : UScalar ty) (h : x.val < 2 ^ 32) : (UScalar.cast .Usize x).val = x.val :=
  UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega)
    (by rcases System.Platform.numBits_eq with h | h <;> simp [h])))

theorem nats_getD' {ty : UScalarTy} (l : List (UScalar ty)) (i j : ℕ) (hj : j < l.length) (h : i = j) :
    (nats l).getD i 0 = l[j].val := by
  subst h; exact nats_getD l i hj

abbrev more {α : Type} (f : Cd → α × Cd) (_ : ℕ) (t : _root_.Array α × Cd) : _root_.Array α × Cd :=
  (t.1.push (f t.2).1, (f t.2).2)
abbrev Rd := coder.Rd coder.Coded

def dim (d : terms.TypeDims) : ℕ × ℕ × ℕ := (d.mu.val, d.m.val, d.rb.val)

@[step] theorem read_types_spec (rd : Rd) (n : Usize) (h : Good rd.s) : sections.read_types CS rd n ⦃ r rd' =>
    IfOk r fun x => Good rd'.s ∧ many readType n.val (cd rd.s) = (arr dim x.val, cd rd'.s) ⦄ := by
  unfold sections.read_types sections.read_types_loop
  refine iter_loop (fun s : Rd × alloc.vec.Vec terms.TypeDims => (arr dim s.2.val, cd s.1.s)) (more readType)
    (fun i s => Good s.1.s ∧ s.2.val.length = i) (by simp) ⟨h, rfl⟩ ?_ ?_
  · rintro j it it' ⟨rd, a⟩ - hj e ⟨g, l⟩
    unfold sections.read_types_loop.body
    simp only [e, bind_tc_ok] at *
    step as ⟨r, rd1, hr⟩
    refine tried hr fun x ⟨g1, e1⟩ => ?_
    dsimp only
    step as ⟨r, rd2, hr⟩
    refine tried hr fun y ⟨g2, e2⟩ => ?_
    dsimp only
    step as ⟨r, rd3, hr⟩
    refine tried hr fun z ⟨g3, e3⟩ => ?_
    dsimp only
    step as ⟨b, hb⟩
    simp [hb, g3, l, arr_push, more, readType, e1, e2, e3, dim]
  · rintro it ⟨rd1, a⟩ e ⟨g, l⟩ h
    unfold sections.read_types_loop.body
    simp only [e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, g, h.symm⟩

@[step] theorem k_at_spec (kv : Slice U64) (i : U64) :
    sections.k_at kv i ⦃ r => IfOk r fun x => x.val = (nats kv.val).getD i.val 0 ⦄ := by
  unfold sections.k_at
  step as ⟨r, hr⟩
  refine tried hr fun x e => ?_
  dsimp only
  split
  · step as ⟨y, hy⟩
    rw [← e, nats_getD _ _ (by scalar_tac), hy]; rfl
  · simp

@[step] theorem read_limb_spec (rd : Rd) (kv : Slice U64) (h : Good rd.s) : sections.read_limb CS rd kv ⦃ r rd' =>
    IfOk r fun x => Good rd'.s ∧ readLimb (nats kv.val) (cd rd.s) = (x.val, cd rd'.s) ⦄ := by
  unfold sections.read_limb
  step as ⟨r, rd1, hr⟩
  refine tried hr fun x ⟨g1, e1⟩ => ?_
  dsimp only
  split
  · have : x.val = 0 := by scalar_tac
    simp [g1, readLimb, e1, this]
  · have : ¬ x.val = 0 := by scalar_tac
    step as ⟨i, hi⟩
    step as ⟨r1, h1⟩
    exact h1.mono fun y hy => ⟨g1, by simp only [readLimb, e1, this, hy, hi, if_false]⟩

@[step] theorem read_limbs_spec (rd : Rd) (kv : Slice U64) (h : Good rd.s) :
    sections.read_limbs 4#usize CS rd kv ⦃ r rd' =>
      IfOk r fun x => Good rd'.s ∧ readLimbs (nats kv.val) (cd rd.s) = (lim x, cd rd'.s) ⦄ := by
  unfold sections.read_limbs
  step as ⟨r, rd1, hr⟩
  refine tried hr fun x ⟨g1, e1⟩ => ?_
  dsimp only
  step as ⟨r, rd2, hr⟩
  refine tried hr fun y ⟨g2, e2⟩ => ?_
  dsimp only
  step as ⟨r, rd3, hr⟩
  refine tried hr fun z ⟨g3, e3⟩ => ?_
  dsimp only
  rw [if_pos (by decide)]
  step as ⟨r, rd4, hr⟩
  refine tried hr fun w ⟨g4, e4⟩ => ?_
  dsimp only
  step as ⟨b, hb⟩
  have : lim b = (x.val, y.val, z.val, w.val) := lim_val (by simp [hb])
  simp [g4, readLimbs, e1, e2, e3, e4, this]

@[step] theorem read_coef_spec (rd : Rd) (kv : Slice U64) (h : Good rd.s) :
    sections.read_coef 4#usize CS rd kv ⦃ r rd' =>
      IfOk r fun x => Good rd'.s ∧ readCoef (nats kv.val) (cd rd.s) = (lim x, cd rd'.s) ⦄ := by
  unfold sections.read_coef
  step as ⟨r, rd1, hr⟩
  refine tried hr fun l ⟨g1, e1⟩ => ?_
  dsimp only
  step as ⟨i, hi⟩
  have hi : i.val = 4 := by simp [hi]
  split
  · have hl : l.val < 4 := by scalar_tac
    step as ⟨z, _, hz⟩
    step as ⟨r, rd2, hr⟩
    refine tried hr fun y ⟨g2, e2⟩ => ?_
    dsimp only
    step as ⟨r, hr⟩
    refine tried hr fun k e3 => ?_
    dsimp only
    step as ⟨i1, h1⟩
    have h1 : i1.val = l.val := by rw [h1]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
    step as ⟨a, ha⟩
    have : readCoef (nats kv.val) (cd rd.s) = (lim a, cd rd2.s) := by
      simp only [readCoef, e1, e2, hl, if_true, ← e3, lim_set a z hz _ hl k (by simp [ha, h1])]
    step*
    all_goals simp only [ifOk_ok, ifOk_err, g2, this, and_self]
  · have hl : ¬ l.val < 4 := by scalar_tac
    step
    split
    · step as ⟨r, rd2, hr⟩
      refine tried hr fun y ⟨g2, e2⟩ => ?_
      dsimp only
      step*
      all_goals simp only [ifOk_ok, ifOk_err, g2, readCoef, e1, e2, hl, if_false, and_self]
    · simp

@[step] theorem read_coefs_spec (rd : Rd) (kv : Slice U64) (h : Good rd.s) :
    sections.read_coefs 4#usize CS rd kv ⦃ r rd' =>
      IfOk r fun x => Good rd'.s ∧ counted 3 (readCoef (nats kv.val)) (cd rd.s) = (arr lim x.val, cd rd'.s) ⦄ := by
  unfold sections.read_coefs sections.read_coefs_loop
  step as ⟨r, rd0, hr⟩
  refine tried hr fun n ⟨g0, e0⟩ => ?_
  dsimp only
  refine iter_loop (fun s : Rd × alloc.vec.Vec (field.E 4#usize) => (arr lim s.2.val, cd s.1.s))
    (more (readCoef (nats kv.val))) (fun i s => Good s.1.s ∧ s.2.val.length = i) (by simp) ⟨g0, rfl⟩ ?_ ?_
  · rintro j it it' ⟨rd, a⟩ - hj e ⟨g, l⟩
    unfold sections.read_coefs_loop.body
    simp only [e, bind_tc_ok] at *
    step as ⟨r, rd1, hr⟩
    refine tried hr fun x ⟨g1, e1⟩ => ?_
    dsimp only
    step as ⟨b, hb⟩
    simp [hb, g1, l, arr_push, more, e1]
  · rintro it ⟨rd1, a⟩ e ⟨g, l⟩ h
    unfold sections.read_coefs_loop.body
    simp only [e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, g, by rw [counted, e0]; exact h.symm⟩

@[step] theorem coef_at_spec (coefs : Slice (field.E 4#usize)) (i : U64) :
    sections.coef_at coefs i ⦃ r => IfOk r fun x => lim x = coefAt (arr lim coefs.val) i.val ⦄ := by
  unfold sections.coef_at
  split
  · step with one_lim as ⟨e, he⟩
    have : i.val = 0 := by scalar_tac
    simp [coefAt, this, he]
  · have : ¬ i.val = 0 := by scalar_tac
    step as ⟨r, hr⟩
    refine tried hr fun x e => ?_
    dsimp only
    step as ⟨j, hj⟩
    split
    · step as ⟨y, hy⟩
      rw [coefAt, if_neg this, ← e, ← hj, arr_getD _ _ _ (by scalar_tac), hy]; rfl
    · simp

@[step] theorem read_k_value_spec (rd : Rd) (ct : Array U64 64#usize) (h : Good rd.s) :
    sections.read_k_value CS rd ct ⦃ r rd' =>
      IfOk r fun x => Good rd'.s ∧ readK (nats ct.val) (cd rd.s) = (x.val, cd rd'.s) ⦄ := by
  unfold sections.read_k_value
  step as ⟨r, rd1, hr⟩
  refine tried hr fun f ⟨g1, e1⟩ => ?_
  dsimp only
  step as ⟨r, rd2, hr⟩
  refine tried hr fun x ⟨g2, e2⟩ => ?_
  dsimp only
  simp only [readK, e1, e2, g2, true_and, Prod.mk.injEq, and_true, UScalar.eq_equiv]
  by_cases h0 : f.val = 0
  · simp [h0, g2]
  by_cases h1 : f.val = 1
  · simp [h1]
    split
    · step as ⟨i, hi⟩
      rw [bit_word _ (by scalar_tac)] at hi
      simp [hi, g2]
    · simp
  by_cases h2 : f.val = 2
  · simp [h2]
    split
    · step as ⟨i, hi⟩
      have hi : i.val = x.val := by rw [hi]; exact cast_usize _ (by omega)
      step as ⟨y, hy⟩
      subst hy
      refine ⟨g2, ?_⟩
      rw [← Array.getD_eq_getD_getElem?]
      exact nats_getD' ct.val x.val i.val _ hi.symm
    · simp
  simp [h0, h1, h2]
  split
  swap
  · simp
  split
  swap
  · simp
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  rw [bit_word _ (by scalar_tac)] at h1
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  have h3 : i3.val = x.val % 64 := by rw [h3, ← h2]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by scalar_tac)
  step as ⟨y, hy⟩
  simp [hy, h1, h3, hi, g2]

@[step] theorem read_k_values_spec (rd : Rd) (h : Good rd.s) : sections.read_k_values CS rd ⦃ r rd' =>
    IfOk r fun x => Good rd'.s ∧ counted 3 (readK cantor) (cd rd.s) = (nats x.val, cd rd'.s) ⦄ := by
  unfold sections.read_k_values sections.read_k_values_loop
  step as ⟨ct, hct⟩
  step as ⟨r, rd0, hr⟩
  refine tried hr fun n ⟨g0, e0⟩ => ?_
  dsimp only
  refine iter_loop (fun s : Rd × alloc.vec.Vec U64 => (nats s.2.val, cd s.1.s))
    (more (readK cantor)) (fun i s => Good s.1.s ∧ s.2.val.length = i) (by simp) ⟨g0, rfl⟩ ?_ ?_
  · rintro j it it' ⟨rd, a⟩ - hj e ⟨g, l⟩
    unfold sections.read_k_values_loop.body
    simp only [e, bind_tc_ok] at *
    step as ⟨r, rd1, hr⟩
    refine tried hr fun x ⟨g1, e1⟩ => ?_
    dsimp only
    step as ⟨b, hb⟩
    rw [hct] at e1
    simp [hb, g1, l, nats_push, more, e1]
  · rintro it ⟨rd1, a⟩ e ⟨g, l⟩ h
    unfold sections.read_k_values_loop.body
    simp only [e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, g, by rw [counted, e0]; exact h.symm⟩

end Refine.Aggregate.Load.Dec
