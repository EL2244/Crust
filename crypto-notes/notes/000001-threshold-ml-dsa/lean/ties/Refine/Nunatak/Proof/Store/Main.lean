import Refine.Nunatak.Proof.Store.Held
import Refine.Nunatak.Proof.Keygen.Top
import Refine.Nunatak.Proof.Keygen.Imported
/-! # Encode, decode, and what the digest guards -/
noncomputable section
namespace Refine.Nunatak.Store
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Refine.Mldsa Classical
open nunatak
open nunatak.keygen (Share)

theorem shift_high {a r : U32} (h : r.val = a.val >>> 31) : (r != 0#u32) = true ↔ High a := by
  rw [bne_iff_ne, ne_eq, show r = 0#u32 ↔ r.val = 0 from ⟨congrArg _, fun c => UScalar.eq_of_val_eq c⟩, h, Nat.shiftRight_eq_div_pow, High]
  omega
/-- The lengths that sized tests. -/
def Sized (y : Share) : Prop := y.party.val ≤ 2 ∧ y.pk.val.length = 1952 ∧ y.t0.val.length = 1536 ∧
  ∀ k < 2, (y.s1.val[other y.party.val k]!).val.length = 1280 ∧ (y.s2.val[other y.party.val k]!).val.length = 1536
theorem two {P : ℕ → Prop} : (∀ k < 2, P k) ↔ P 0 ∧ P 1 := ⟨fun h => ⟨h 0 (by omega), h 1 (by omega)⟩, fun h k hk => by
  interval_cases k; exacts [h.1, h.2]⟩
theorem Fit.sized {y} (h : Fit y) : Sized y := ⟨h.1, h.2.1, h.2.2.1.1, fun k hk => ⟨(h.2.2.2 k hk).1.1, (h.2.2.2 k hk).2.1⟩⟩
theorem fit_iff {y} (h : Sized y) : Fit y ↔ ¬ ((Over y.t0.val ∨ Over (y.s1.val[other y.party.val 0]!).val ∨ Over (y.s2.val[other y.party.val 0]!).val) ∨
    Over (y.s1.val[other y.party.val 1]!).val ∨ Over (y.s2.val[other y.party.val 1]!).val) := by
  obtain ⟨a, b, c, d⟩ := h
  obtain ⟨⟨d1, d2⟩, d3, d4⟩ := two.1 d
  rw [Fit, two, values_iff c, values_iff d1, values_iff d2, values_iff d3, values_iff d4]
  tauto
theorem sized_spec (y : Share) : store.sized y ⦃ b => (b ↔ Sized y) ⦄ := by
  have := pk_val
  have no {P : Prop} (h : ¬ P) : (ok false : Result Bool) ⦃ b => (b ↔ P) ⦄ := (spec_ok _).2 (by simpa using h)
  unfold store.sized
  simp only [s1_eq, s2_eq, bind_tc_ok, Sized, two]
  split
  · exact no fun c => by scalar_tac
  split
  · exact no fun c => by scalar_tac
  split
  · exact no fun c => by scalar_tac
  step with other_spec y.party 0#usize (by decide) as ⟨a, ha⟩
  step with other_spec y.party 1#usize (by decide) as ⟨b, hb⟩
  have la : a.val < 3 := ha ▸ other_lt _ _ (by decide)
  have lb : b.val < 3 := hb ▸ other_lt _ _ (by decide)
  rw [show other y.party.val 0 = a.val from ha.symm, show other y.party.val 1 = b.val from hb.symm,
    getElem!_pos y.s1.val a.val (by simpa using la), getElem!_pos y.s1.val b.val (by simpa using lb),
    getElem!_pos y.s2.val a.val (by simpa using la), getElem!_pos y.s2.val b.val (by simpa using lb)]
  step as ⟨v, ev⟩
  rw [← ev]
  split
  swap
  · exact no fun c => by scalar_tac
  step as ⟨v1, ev1⟩
  rw [← ev1]
  split
  swap
  · exact no fun c => by scalar_tac
  step as ⟨v2, ev2⟩
  rw [← ev2]
  split
  swap
  · exact no fun c => by scalar_tac
  step as ⟨v3, ev3⟩
  rw [← ev3, decide_eq_true_eq]
  exact ⟨fun c => by scalar_tac, fun c => by scalar_tac⟩

theorem held_length {y : Share} {j} (l1 : (y.s1.val[j]!).val.length = 1280) (l2 : (y.s2.val[j]!).val.length = 1536) :
    (held y j).length = 8512 := by
  simp only [held, List.length_append, bytes_length, triples_length, l1, l2, Std.Array.length_eq]; rfl
theorem body_length {y} (h : Sized y) : (body y).length = 23650 := by
  obtain ⟨⟨a, b⟩, c, d⟩ := two.1 h.2.2.2
  simp [body, triples_length, held_length a b, held_length c d, h.2.1, h.2.2.1]

theorem writes : Writes := fun y => by
  have := usize_big
  unfold store.Share.encode
  step with sized_spec y as ⟨b, hb⟩
  split
  swap
  · exact (spec_ok _).2 (by rw [if_neg fun c => ‹¬ b = true› (hb.2 c.sized)]; rfl)
  have S := hb.1 ‹_›
  obtain ⟨⟨d1, d2⟩, d3, d4⟩ := two.1 S.2.2.2
  have lp := S.2.1
  have lt := S.2.2.1
  step with stored_spec as ⟨n, hn⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
    bind_tc_ok, lift, ct.open]
  have l0 : (alloc.vec.Vec.with_capacity U8 n).val.length = 0 := rfl
  step as ⟨v2, e2⟩
  have l2 : v2.val.length = 1 := by simp [e2]
  step as ⟨v4, e4⟩
  have l4 : v4.val.length = 2 := by simp [e4, l2]
  have lk : y.pk.deref.val.length = 1952 := by rw [deref_val, lp]
  step as ⟨v6, e6⟩
  have l6 : v6.val.length = 1954 := by rw [e6, List.length_append, l4, lk]
  step with put_values_spec y.t0.deref v6 (by rw [deref_val]; omega) as ⟨a0, v8, e8, h0⟩
  have l8 : v8.val.length = 6562 := by rw [← bytes_length, e8, List.length_append, bytes_length, triples_length, deref_val, lt, l6]
  step as ⟨v10, e10⟩
  have l10 : v10.val.length = 6626 := by simp [e10, l8]
  step with other_spec y.party 0#usize (by decide) as ⟨i, hi⟩
  have hi : i.val = other y.party.val 0 := hi
  step with put_held_spec y i v10 (hi ▸ other_lt _ _ (by decide)) (by omega) (hi ▸ d1) (hi ▸ d2) as ⟨a1, v12, e12, h1⟩
  have l12 : v12.val.length = 15138 := by rw [← bytes_length, e12, List.length_append, bytes_length, l10, hi, held_length d1 d2]
  step with other_spec y.party 1#usize (by decide) as ⟨j, hj⟩
  have hj : j.val = other y.party.val 1 := hj
  step with put_held_spec y j v12 (hj ▸ other_lt _ _ (by decide)) (by omega) (hj ▸ d3) (hj ▸ d4) as ⟨a2, v14, e14, h2⟩
  step as ⟨r, hr⟩
  have high := shift_high hr
  rw [high_or, high_or, h0, h1, h2, hi, hj, deref_val] at high
  have eb : bytes v14.val = body y := by
    have p : byte (UScalar.cast .U8 y.party) = .ofNat 256 y.party.val := Fin.ext (by simp [UScalar.cast_val_eq])
    have v : byte store.VERSION = 1 := by unfold store.VERSION; rfl
    rw [e14, e12, e10, bytes_append, e8, e6, e4, e2, hi, hj, body]
    simp [deref_val, p, v]
  split
  · exact (spec_ok _).2 (by rw [if_neg fun c => (fit_iff S).1 c (high.1 ‹_›)]; rfl)
  have l14 : v14.val.length = 23650 := by rw [← bytes_length, eb, body_length S]
  step with digest_spec v14.deref as ⟨c, ec⟩
  have lc : c.to_slice.length = 32 := by simp
  have lv : v14.length = 23650 := l14
  step as ⟨v17, e17⟩
  step
  rw [if_pos ((fit_iff S).2 fun c => ‹¬ _› (high.2 c)), Option.map_some, e17, bytes_append, to_slice_val, ec, deref_val, eb, stored]

theorem held_inj {y y' : Share} {j j'} (a : Wide 1280 (y.s1.val[j]!).val) (b : Wide 1536 (y.s2.val[j]!).val)
    (a' : Wide 1280 (y'.s1.val[j']!).val) (b' : Wide 1536 (y'.s2.val[j']!).val) (e : held y j = held y' j') :
    (y.keys.val[j]!).val = (y'.keys.val[j']!).val ∧ (y.salts.val[j]!).val = (y'.salts.val[j']!).val ∧
      (y.s1.val[j]!).val = (y'.s1.val[j']!).val ∧ (y.s2.val[j]!).val = (y'.s2.val[j']!).val := by
  obtain ⟨e, e4⟩ := List.append_inj' e (by rw [triples_length, triples_length, b.1, b'.1])
  obtain ⟨e, e3⟩ := List.append_inj' e (by rw [triples_length, triples_length, a.1, a'.1])
  obtain ⟨e1, e2⟩ := List.append_inj' e (by simp)
  exact ⟨bytes_injective e1, bytes_injective e2, triples_inj a a' e3, triples_inj b b' e4⟩
/-- Lengths as tested, and values under 2 ^ 24. -/
def Read (y : Share) : Prop := y.party.val ≤ 2 ∧ y.pk.val.length = 1952 ∧ Wide 1536 y.t0.val ∧
  ∀ k < 2, Wide 1280 (y.s1.val[other y.party.val k]!).val ∧ Wide 1536 (y.s2.val[other y.party.val k]!).val
theorem Fit.read {y} (h : Fit y) : Read y := ⟨h.1, h.2.1, h.2.2.1.wide, fun k hk => ⟨(h.2.2.2 k hk).1.wide, (h.2.2.2 k hk).2.wide⟩⟩
theorem Read.sized {y} (h : Read y) : Sized y := ⟨h.1, h.2.1, h.2.2.1.1, fun k hk => ⟨(h.2.2.2 k hk).1.1, (h.2.2.2 k hk).2.1⟩⟩
theorem body_inj {y y'} (h : Read y) (h' : Read y') (e : body y = body y') : y.party = y'.party ∧ y.pk.val = y'.pk.val ∧
    y.t0.val = y'.t0.val ∧ y.seal.val = y'.seal.val ∧ ∀ k < 2, let j := other y.party.val k
      (y.keys.val[j]!).val = (y'.keys.val[j]!).val ∧ (y.salts.val[j]!).val = (y'.salts.val[j]!).val ∧
      (y.s1.val[j]!).val = (y'.s1.val[j]!).val ∧ (y.s2.val[j]!).val = (y'.s2.val[j]!).val := by
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := two.1 h.2.2.2
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := two.1 h'.2.2.2
  obtain ⟨e, e6⟩ := List.append_inj' e (by rw [held_length a3.1 a4.1, held_length b3.1 b4.1])
  obtain ⟨e, e5⟩ := List.append_inj' e (by rw [held_length a1.1 a2.1, held_length b1.1 b2.1])
  obtain ⟨e, e4⟩ := List.append_inj' e (by simp)
  obtain ⟨e, e3⟩ := List.append_inj' e (by rw [triples_length, triples_length, h.2.2.1.1, h'.2.2.1.1])
  obtain ⟨e1, e2⟩ := List.append_inj e rfl
  have p : y.party = y'.party := UScalar.eq_of_val_eq (by
    have := congrArg Fin.val (List.cons.inj (List.cons.inj e1).2).1
    have := h.1; have := h'.1
    simp only [Fin.ofNat] at *; omega)
  rw [← p] at b1 b2 b3 b4 e5 e6
  exact ⟨p, bytes_injective e2, triples_inj h.2.2.1 h'.2.2.1 e3, bytes_injective e4,
    two.2 ⟨held_inj a1 a2 b1 b2 e5, held_inj a3 a4 b3 b4 e6⟩⟩
theorem Fit.of_body {y y'} (h : Fit y) (h' : Read y') (e : body y = body y') : Fit y' := by
  obtain ⟨p, -, t, -, k⟩ := body_inj h.read h' e
  exact ⟨h'.1, h'.2.1, t ▸ h.2.2.1, fun i hi => by rw [← p, ← (k i hi).2.2.1, ← (k i hi).2.2.2]; exact h.2.2.2 i hi⟩
theorem same {y y'} (h : Fit y) (h' : Fit y') (c : Clean y) (c' : Clean y') (e : body y = body y') : y = y' := by
  obtain ⟨p, pk, t, s, k⟩ := body_inj h.read h'.read e
  have all (i : ℕ) (hi : i < 3) : (y.keys.val[i]!).val = (y'.keys.val[i]!).val ∧ (y.salts.val[i]!).val = (y'.salts.val[i]!).val ∧
      (y.s1.val[i]!).val = (y'.s1.val[i]!).val ∧ (y.s2.val[i]!).val = (y'.s2.val[i]!).val := by
    by_cases o : i = y.party.val
    · rw [Clean, ← p, ← o] at c'
      rw [Clean, ← o] at c
      exact ⟨c.1.trans c'.1.symm, c.2.1.trans c'.2.1.symm, c.2.2.1.trans c'.2.2.1.symm, c.2.2.2.trans c'.2.2.2.symm⟩
    · have := h.1
      have : i = other y.party.val 0 ∨ i = other y.party.val 1 := by unfold other; split_ifs <;> omega
      exact this.elim (· ▸ k 0 (by omega)) (· ▸ k 1 (by omega))
  have arr {α : Type} [Inhabited α] (a b : Std.Array α 3#usize) (q : ∀ i < 3, a.val[i]! = b.val[i]!) : a = b :=
    Std.Array.ext _ _ (List.ext_getElem (by simp) fun i h1 h2 => by
      have := q i (by simpa using h1); rwa [getElem!_pos a.val i h1, getElem!_pos b.val i h2] at this)
  cases y; cases y'
  simp only [keygen.Share.mk.injEq]
  exact ⟨p, arr _ _ fun i hi => Std.Array.ext _ _ (all i hi).1, arr _ _ fun i hi => alloc.vec.Vec.ext _ _ (all i hi).2.2.1,
    arr _ _ fun i hi => alloc.vec.Vec.ext _ _ (all i hi).2.2.2, alloc.vec.Vec.ext _ _ pk, alloc.vec.Vec.ext _ _ t,
    arr _ _ fun i hi => Std.Array.ext _ _ (all i hi).2.1, Std.Array.ext _ _ s⟩

theorem decode_spec (x : Slice U8) : store.Share.decode x ⦃ r => match r with
    | some y => Fit y ∧ Clean y ∧ stored y = bytes x.val
    | none => ∀ y, Fit y → stored y ≠ bytes x.val ⦄ := by
  have := usize_big
  have := pk_val
  have := seal_val
  have parts (y) (h : Fit y) (e : stored y = bytes x.val) : x.val.length = 23682 ∧ bytes (x.val.take 23650) = body y ∧
      bytes (x.val.drop 23650) = digest (body y) := by
    have l := body_length h.sized
    refine ⟨by rw [← bytes_length, ← e, stored, List.length_append, l, digest_length], ?_, ?_⟩
    · rw [bytes_take, ← e, stored, List.take_left' l]
    · rw [bytes_drop, ← e, stored, List.drop_left' l]
  unfold store.Share.decode
  step with stored_spec as ⟨n, hn⟩
  split
  · exact (spec_ok _).2 fun y h e => by have := (parts y h e).1; scalar_tac
  have lx : x.val.length = 23682 := by scalar_tac
  step with closed_spec x lx as ⟨b, hb⟩
  split
  swap
  · exact (spec_ok _).2 fun y h e => ‹¬ b = true› (hb.2 (by rw [(parts y h e).2.1, (parts y h e).2.2]))
  have shut := hb.1 ‹_›
  simp only [ct.open, bind_tc_ok, lift, s2_eq, Array.to_slice_mut]
  step as ⟨x0, e0⟩
  step as ⟨x1, e1⟩
  have head : x.val.take 2 = [x0, x1] := by
    rw [e0, e1, List.take_add_one, List.take_add_one, List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]; rfl
  have heads (y) (h : Fit y) (e : stored y = bytes x.val) : x0.val = 1 ∧ x1.val = y.party.val := by
    have t := congrArg (List.take 2) e
    rw [← bytes_take, head, stored, body] at t
    simp only [List.append_assoc, List.cons_append, List.take_succ_cons, List.take_zero, bytes_cons, bytes_nil, List.cons.injEq, and_true] at t
    have a := congrArg Fin.val t.1
    have b := congrArg Fin.val t.2
    have := h.1
    simp only [byte_val, Fin.ofNat] at a b
    exact ⟨a.symm, by omega⟩
  have ver : store.VERSION.val = 1 := by unfold store.VERSION; rfl
  have cast : (UScalar.cast .Usize x1).val = x1.val := by scalar_tac
  generalize UScalar.cast .Usize x1 = p at cast ⊢
  split
  · exact (spec_ok _).2 fun y h e => by have := (heads y h e).1; scalar_tac
  split
  · exact (spec_ok _).2 fun y h e => by have := (heads y h e).2; have := h.1; scalar_tac
  have p2 : p.val ≤ 2 := by scalar_tac
  have x01 : x0.val = 1 := by scalar_tac
  step as ⟨i5, e5⟩
  step as ⟨s, es, ls⟩
  step as ⟨v, ev⟩
  step as ⟨i7, e7⟩
  step with get_values_spec x i7 1536#usize _ (by show _ + 3 * 1536 ≤ _; omega) (with_capacity_val 1536#usize) as ⟨a0, t0, w0, t0e, h0⟩
  step with pieces_spec as ⟨i9, e9⟩
  step as ⟨i10, e10⟩
  step with pieces_spec as ⟨i11, e11⟩
  step as ⟨s2, es2, ls2⟩
  have l64 : (Std.Array.repeat 64#usize 0#u8).to_slice.length = s2.length := by rw [ls2]; simp; omega
  step as ⟨s3, es3⟩
  step with other_spec p 0#usize (by decide) as ⟨i, hi⟩
  have hi : i.val = other p.val 0 := hi
  step with pieces_spec as ⟨i13, e13⟩
  step with get_held_spec x i13 i _ (hi ▸ other_lt _ _ (by decide)) (by omega) as ⟨a1, y1, f1, f2, f3, f4, k1, b1, w1, w2, h1⟩
  step with pieces_spec as ⟨i15, e15⟩
  step with held_spec as ⟨i16, e16⟩
  step as ⟨i17, e17⟩
  step with other_spec p 1#usize (by decide) as ⟨j, hj⟩
  have hj : j.val = other p.val 1 := hj
  step with get_held_spec x i17 j y1 (hj ▸ other_lt _ _ (by decide)) (by omega) as ⟨a2, y, g1, g2, g3, g4, k2, b2, w3, w4, h2⟩
  step as ⟨r, hr⟩
  have high := shift_high hr
  have ne : i.val ≠ j.val := by rw [hi, hj]; unfold other; split_ifs <;> omega
  have own : p.val ≠ i.val ∧ p.val ≠ j.val := by rw [hi, hj]; unfold other; split_ifs <;> omega
  obtain ⟨q1, q2, q3, q4⟩ := k2 i.val ne
  have yp : y.party = p := g1.trans f1
  have yt : y.t0 = t0 := g3.trans f3
  have R : Read y := ⟨yp ▸ p2, by rw [g2, f2, ev, ← Slice.length, ls]; omega, yt ▸ w0,
    two.2 (by rw [yp, ← hi, ← hj, q3, q4]; exact ⟨⟨w1, w2⟩, w3, w4⟩)⟩
  have eb : body y = bytes (x.val.take 23650) := by
    have hh : held y i.val = held y1 i.val := by rw [held, held, q1, q2, q3, q4]
    have b0 : byte x0 = 1 := Fin.ext x01
    have b1' : byte x1 = .ofNat 256 p.val := Fin.ext (by simp only [byte_val, Fin.ofNat]; omega)
    rw [body, yp, ← hi, ← hj, hh, b1, b2, yt, t0e, g2, f2, g4, f4, ev, es, ← b0, ← b1', show [byte x0, byte x1] = bytes [x0, x1] from rfl, ← head]
    rw [Array.from_slice_val _ _ (by rw [es3]; show s2.length = 64; omega), es3, es2, List.slice, List.slice, ← bytes_append, ← bytes_append,
      ← bytes_append, ← bytes_append, ← bytes_append, e17, e16, e15, e13, e11, e10, e9, e7, e5, pk_val, seal_val,
      show 23650 = 2 + 1952 + 3 * 1536 + 64 + 8512 + 8512 from rfl, List.take_add, List.take_add, List.take_add, List.take_add, List.take_add]
  rw [high_or, high_or, h0, h1, h2, ← yt, ← q3, ← q4, hi, hj, ← yp] at high
  split
  · exact (spec_ok _).2 fun z h e => (fit_iff R.sized).1 (h.of_body R ((parts z h e).2.1.symm.trans eb.symm)) (high.1 ‹_›)
  refine (spec_ok _).2 ⟨(fit_iff R.sized).2 fun c => ‹¬ _› (high.2 c), ?_, by rw [stored, eb, ← shut, ← bytes_append, List.take_append_drop]⟩
  obtain ⟨u1, u2, u3, u4⟩ := k2 p.val own.2
  obtain ⟨z1, z2, z3, z4⟩ := k1 p.val own.1
  rw [Clean, yp, u1, u2, u3, u4, z1, z2, z3, z4]
  have : p.val = 0 ∨ p.val = 1 ∨ p.val = 2 := by omega
  rcases this with c | c | c <;> rw [c] <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem loads : Loads := ⟨decode_spec, fun _ => rfl⟩
theorem returns : Returns := fun y x h c e => by
  obtain ⟨r, er, hr⟩ := spec_imp_exists (decode_spec x)
  rcases r with _ | z
  · exact absurd e.symm (hr y h)
  · rw [er, same hr.1 h hr.2.1 c (List.append_inj (hr.2.2.trans e) (by rw [body_length hr.1.sized, body_length h.sized])).1]
theorem moved : Moved := fun y z x h c => ⟨fun e d => by
  have hr := decode_spec x
  rw [d, spec_ok] at hr
  rw [← hr.2.2, stored, List.drop_left' (body_length hr.1.sized)] at e
  exact (Classical.em (body z = body y)).imp (same hr.1 h hr.2.1 c) fun n => ⟨n, e⟩, fun f e ne => by
  obtain ⟨r, er, hr⟩ := spec_imp_exists (decode_spec x)
  rcases r with _ | w
  · exact er
  · obtain ⟨e1, e2⟩ := List.append_inj (hr.2.2.trans e) (by rw [body_length hr.1.sized, body_length f.sized])
    exact absurd (e1 ▸ e2) ne⟩
theorem values_of {n l} {x : Fin n → ZMod q} (h : Below q l x) : Values n l := ⟨h.length, fun v m => by
  have : v.val ∈ nats l := List.mem_map_of_mem m
  rw [h, List.mem_ofFn] at this
  obtain ⟨i, e⟩ := this
  exact e ▸ ZMod.val_lt _⟩
theorem made : Made := fun H y st sh h => by
  have p := h.party
  have lt := st.me.2
  refine ⟨⟨by omega, by rw [← bytes_length, h.key.2.1]; simp [PK.encode_form, PK.of], values_of h.key.2.2, fun k hk => ?_⟩, fun z => ?_⟩
  · have := (h.pieces ⟨other y.party.val k, other_lt _ _ hk⟩ fun c => by
      have := congrArg Fin.val c; simp only [other] at this; split_ifs at this <;> omega).1
    exact ⟨values_of this.1, values_of this.2⟩
  · rw [Clean, p]
    exact ⟨p ▸ z, bytes_injective (h.missing.2.2.trans rfl), h.missing.1, h.missing.2.1⟩
theorem finishes : Finishes := fun W _ H R own x st incoming y h e => by
  have close {z : Keygen.State H} {sh} (S : Keygen.IsShare H y z sh) (k : z.keys = st.keys) (m : z.me = st.me)
      (u : Keygen.str32 (st.keys st.me) = List.replicate 32 0) : Fit y ∧ Clean y :=
    (made H y z sh S).imp_right fun c => c (bytes_injective (by rw [S.party, S.keys, k, m, u]; rfl))
  rcases h with h | ⟨K, h⟩
  · have f := (Keygen.generates W H R).2.1.finish own x st incoming h
    rw [e, spec_ok] at f
    by_cases nine : st.stage = 9
    swap
    · rw [if_neg nine] at f; exact f.elim
    rw [if_pos nine, Keygen.next] at f
    cases eo : Keygen.opened H own st (bytes incoming.val) with
    | error a => rw [eo] at f; exact f.elim
    | ok P =>
      obtain ⟨ρ, eρ, -, -, whole⟩ := h.rho (by split <;> omega)
      obtain ⟨t, et, -⟩ := whole nine
      have pieces (p) (ne : p ≠ st.me) := h.pieces p ne (by split_ifs <;> omega)
      choose! S eS bS using pieces
      obtain ⟨st₂, A, -, last⟩ := Keygen.run_last h nine P eρ et eS
      have es : st.step Keygen.noExt Keygen.expandA (Keygen.inbox H own st P) = st.last Keygen.noExt Keygen.expandA (Keygen.inbox H own st P) := by
        unfold Nunatak.Engine.Keygen.PState.step; rw [nine]; rfl
      rw [eo] at f
      change Gives _ (match Keygen.run H own (st.step Keygen.noExt Keygen.expandA (Keygen.inbox H own st P)) with
        | some o => pure o | none => throw (Keygen.refusal H own st (Keygen.early H x st) P)) _ at f
      rw [es, last] at f
      split_ifs at f
      · obtain ⟨sh, -, I⟩ := f
        exact close I A.keys A.me (((h.keys (by omega)).2 _).symm.trans h.unused)
      · exact f.elim
  · have f := (Keygen.imported W H R).1.finish own K x st incoming h
    rw [e, spec_ok] at f
    by_cases s4 : st.stage = 4
    swap
    · rw [if_neg s4] at f; exact f.elim
    rw [if_pos s4, Keygen.importNext] at f
    cases eo : Keygen.openWith H (fun _ _ _ => []) Keygen.importLength st (bytes incoming.val) with
    | error a => rw [eo] at f; exact f.elim
    | ok P =>
      rw [eo] at f
      change Gives _ (Keygen.importStep H own K st P) _ at f
      unfold Keygen.importStep at f
      simp only [s4] at f
      split_ifs at f <;> first | exact f.elim | skip
      obtain ⟨sh, -, I⟩ := f
      exact close I rfl rfl (((h.keys (by omega)).2 _).symm.trans h.unused)
theorem reads : Reads := fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem claim : Claim := ⟨writes, loads, returns, moved, made, finishes, reads⟩
end Refine.Nunatak.Store
