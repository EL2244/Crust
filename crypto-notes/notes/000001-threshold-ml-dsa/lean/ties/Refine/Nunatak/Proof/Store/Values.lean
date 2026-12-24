import Refine.Nunatak.Statement.Store
import Refine.Nunatak.Proof.Bodies
/-! # Values in three bytes, and the digest -/
noncomputable section
namespace Refine.Nunatak.Store
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust Refine.Mldsa Classical
open nunatak

theorem q_val : q = 8380417 := rfl
theorem Q_val : mldsa.ring.Q.val = 8380417 := by unfold mldsa.ring.Q; rfl
def High (x : U32) : Prop := 2 ^ 31 ≤ x.val
theorem high_bit (x : U32) : High x ↔ x.val.testBit 31 := by
  have := x.hBounds
  simp only [High, Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, UScalarTy.numBits] at *
  omega
theorem high_or (a b : U32) : High (a ||| b) ↔ High a ∨ High b := by
  simp only [high_bit, UScalar.val_or, Nat.testBit_or, Bool.or_eq_true]
theorem high_sub (m v : U32) (hm : m.val = 8380416) : High (core.num.U32.wrapping_sub m v) ↔ q ≤ v.val ∧ v.val ≤ 2 ^ 31 + 8380416 := by
  have := v.hBounds
  simp only [High, core.num.U32.wrapping_sub_val_eq, UScalar.size, UScalarTy.numBits, hm, q_val] at *
  omega
/-- Some value is q or more. -/
def Over (l : List U32) : Prop := ∃ v ∈ l, q ≤ v.val
theorem over_snoc (l : List U32) (v : U32) : Over (l ++ [v]) ↔ Over l ∨ q ≤ v.val := by simp [Over, or_and_right, exists_or]
theorem triples_snoc (l : List U32) (v : U32) : triples (l ++ [v]) = triples l ++ le 3 v.val := by simp [triples]
theorem triples_length (l : List U32) : (triples l).length = 3 * l.length := by
  induction l with
  | nil => rfl
  | cons a l h => rw [triples, List.flatMap_cons, List.length_append, le_length, ← triples, h, List.length_cons]; omega
theorem le_three (k : ℕ) : le 3 k = [.ofNat 256 k, .ofNat 256 (k / 256), .ofNat 256 (k / 65536)] := by
  rw [le_succ, le_succ, le_succ, Nat.div_div_eq_div_mul]; rfl
/-- n values under 2 ^ 24. -/
def Wide (n : ℕ) (l : List U32) : Prop := l.length = n ∧ ∀ v ∈ l, v.val < 2 ^ 24
theorem Values.wide {n l} (h : Values n l) : Wide n l := ⟨h.1, fun v m => (h.2 v m).trans (by decide)⟩
theorem values_iff {n l} (h : l.length = n) : Values n l ↔ ¬ Over l := by simp [Values, Over, h]
theorem triples_inj : ∀ {n l l'}, Wide n l → Wide n l' → triples l = triples l' → l = l'
  | _, [], [], _, _, _ => rfl
  | _, [], _ :: _, h, h', _ => absurd (h.1.trans h'.1.symm) (by simp)
  | _, _ :: _, [], h, h', _ => absurd (h.1.trans h'.1.symm) (by simp)
  | _, a :: l, b :: l', h, h', e => by
    obtain ⟨e1, e2⟩ := List.append_inj e (by simp)
    have := congrArg number e1
    rw [number_le, number_le, show 256 ^ 3 = 2 ^ 24 by norm_num, Nat.mod_eq_of_lt (h.2 a (by simp)), Nat.mod_eq_of_lt (h'.2 b (by simp))] at this
    rw [UScalar.eq_of_val_eq this, triples_inj (n := l.length) ⟨rfl, fun v m => h.2 v (by simp [m])⟩
      ⟨by have := h.1.trans h'.1.symm; simp at this; omega, fun v m => h'.2 v (by simp [m])⟩ e2]

theorem put_values_spec (x : Slice U32) (out : alloc.vec.Vec U8) (h : out.val.length + 3 * x.val.length ≤ Usize.max) :
    store.put_values x out ⦃ a o => bytes o.val = bytes out.val ++ triples x.val ∧ (High a ↔ Over x.val) ⦄ := by
  unfold store.put_values store.put_values_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec U8 × U32) => bytes s.1.val = bytes out.val ++ triples (x.val.take k) ∧
    (High s.2 ↔ Over (x.val.take k))) _ _ _ _ (by simp) (by simp [triples, High, Over]) ?_ ?_
  · rintro i it it' ⟨o, a⟩ hi e ⟨h1, h2⟩
    have hi' : i.val < x.val.length := by simpa using hi
    have lo : o.val.length = out.val.length + 3 * i.val := by
      rw [← bytes_length, h1, List.length_append, bytes_length, triples_length, List.length_take]; omega
    have hq := Q_val
    obtain ⟨v, ev, hv⟩ := spec_imp_exists (Slice.index_usize_spec x i hi')
    simp only [store.put_values_loop.body, e, bind_tc_ok, lift]
    step as ⟨m, hm⟩
    rw [ev]
    simp only [bind_tc_ok]
    step as ⟨o1, e1⟩
    have l1 : o1.val.length = o.val.length + 1 := by simp [e1]
    step as ⟨s8, e8⟩
    step as ⟨o2, e2⟩
    have l2 : o2.val.length = o1.val.length + 1 := by simp [e2]
    step as ⟨s16, e16⟩
    step as ⟨o3, e3⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · dsimp only
      rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, triples_snoc, ← List.append_assoc, ← h1, e3, e2, e1,
        le_three, ← hv]
      simp only [bytes_append, List.append_assoc, bytes_cons, bytes_nil, List.cons_append, List.nil_append]
      have c (w : U32) : byte (UScalar.cast .U8 w) = .ofNat 256 w.val := Fin.ext (by simp [UScalar.cast_val_eq])
      rw [c, c, c, e8, e16, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    · dsimp only
      rw [List.take_add_one, List.getElem?_eq_getElem hi', Option.toList_some, over_snoc, high_or, high_or, h2, high_sub _ _ (by omega), ← hv]
      simp only [High, q_val]
      exact or_congr_right (by omega)
  · rintro it it' ⟨o, a⟩ e h
    simp only [store.put_values_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

theorem get_values_spec (x : Slice U8) (at' n : Usize) (out : alloc.vec.Vec U32) (h : at'.val + 3 * n.val ≤ x.val.length)
    (ho : out.val = []) : store.get_values x at' n out ⦃ a o => Wide n.val o.val ∧
      triples o.val = bytes ((x.val.drop at'.val).take (3 * n.val)) ∧ (High a ↔ Over o.val) ⦄ := by
  have big : x.val.length ≤ Usize.max := x.property
  unfold store.get_values store.get_values_loop
  refine index_loop _ (fun k (s : alloc.vec.Vec U32 × U32) => Wide k s.1.val ∧
    triples s.1.val = bytes ((x.val.drop at'.val).take (3 * k)) ∧ (High s.2 ↔ Over s.1.val)) _ _ _ _ (by simp)
    (by simp [triples, High, Over, Wide, ho]) ?_ ?_
  · rintro i it it' ⟨o, a⟩ hi e ⟨h0, h1, h2⟩
    have hq := Q_val
    have lo : o.val.length = i.val := h0.1
    have sz : U32.size = 2 ^ 32 := by simp [U32.size, U32.numBits]
    simp only [store.get_values_loop.body, e, bind_tc_ok, lift]
    step as ⟨t, ht⟩
    step as ⟨f, hf⟩
    step as ⟨b0, e0⟩
    step as ⟨f1, hf1⟩
    step as ⟨b1, e1⟩
    step as ⟨w1, c1⟩
    step as ⟨f2, hf2⟩
    step as ⟨b2, e2⟩
    step as ⟨w2, c2⟩
    step as ⟨m, hm⟩
    step as ⟨o1, eo⟩
    have l0 : b0.val < 256 := by scalar_tac
    have l1 : b1.val < 256 := by scalar_tac
    have l2 : b2.val < 256 := by scalar_tac
    have cast (b : U8) : (UScalar.cast .U32 b).val = b.val := by scalar_tac
    generalize hv : (UScalar.cast .U32 b0 ||| w1 ||| w2 : U32) = v at *
    have val : v.val = b0.val + 256 * b1.val + 65536 * b2.val := by
      rw [← hv, UScalar.val_or, UScalar.val_or, c1, c2, cast, cast, cast, sz, Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega),
        Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.or_comm b0.val, ← Nat.shiftLeft_add_eq_or_of_lt (by omega), Nat.or_comm,
        ← Nat.shiftLeft_add_eq_or_of_lt (by rw [Nat.shiftLeft_eq]; omega), Nat.shiftLeft_eq, Nat.shiftLeft_eq]
      omega
    refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> dsimp only <;> rw [eo]
    · exact ⟨by simp [lo], fun u hu => (List.mem_append.1 hu).elim (h0.2 u) fun c => by rw [List.mem_singleton.1 c]; omega⟩
    · have at3 (j : ℕ) (hj : at'.val + j < x.val.length) : (x.val.drop at'.val)[j]? = some x.val[at'.val + j] := by
        rw [List.getElem?_drop, List.getElem?_eq_getElem hj]
      rw [triples_snoc, h1, le_three, show 3 * (i.val + 1) = 3 * i.val + 1 + 1 + 1 by omega, List.take_add_one, List.take_add_one,
        List.take_add_one, at3 _ (by omega), at3 _ (by omega), at3 _ (by omega)]
      simp only [bytes_append, List.append_assoc, Option.toList_some, bytes_cons, bytes_nil, List.cons_append, List.nil_append]
      have a0 : x.val[at'.val + 3 * i.val]'(by omega) = b0 := by rw [e0]; simp [hf, ht]
      have a1 : x.val[at'.val + (3 * i.val + 1)]'(by omega) = b1 := by rw [e1]; simp [hf1, hf, ht, Nat.add_assoc]
      have a2 : x.val[at'.val + (3 * i.val + 1 + 1)]'(by omega) = b2 := by rw [e2]; simp [hf2, hf, ht, Nat.add_assoc]
      rw [a0, a1, a2]
      congr 2
      · apply Fin.ext; simp only [Fin.ofNat, byte_val]; omega
      congr 1
      · apply Fin.ext; simp only [Fin.ofNat, byte_val]; omega
      congr 1
      apply Fin.ext; simp only [Fin.ofNat, byte_val]; omega
    · rw [over_snoc, high_or, h2, high_sub _ _ (by omega)]
      exact or_congr_right ⟨And.left, fun c => ⟨c, by omega⟩⟩
  · rintro it it' ⟨o, a⟩ e h
    simp only [store.get_values_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem digest_spec (x : Slice U8) : store.digest x ⦃ d => bytes d.val = digest (bytes x.val) ⦄ := by
  unfold store.digest
  simp only [Std.lift, bind_tc_ok]
  step as ⟨x0, h0⟩
  rw [to_slice_val, make_val] at h0
  replace h0 := relabel (P := fun S => Took x0 136 24 4 (cshakeHead [] S)) (ascii "nunatak/stored-share") h0 (by decide)
  step as ⟨x1, h1⟩
  step as ⟨r, hr⟩
  rwa [labelled_eq _ _ (by decide)] at hr
end Refine.Nunatak.Store
