import Refine.LargeEngine.Proof.Framed.Steps
import Refine.LargeEngine.Proof.Laws.Bit.Words
/-! # A basis in echelon form -/
noncomputable section
namespace Refine.LargeEngine.Proof.Frames
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof Calls
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Roots (set_same set_other sget vget vmut vget' vmut' push_last push_before bne_val eq_val)
open Gauss (aget aput bang_set)


/-- The first d bits of a row. -/
def bitsOn (d : ℕ) (r : List U64) : Fin d → ZMod 2 := fun u => see .Bit r u
/-- A row of W words with zeros from bit d on. -/
def Row (d W : ℕ) (r : List U64) : Prop := r.length = W ∧ ∀ u, d ≤ u → see .Bit r u = 0
/-- The rows are a basis of S in echelon form. -/
structure Echelon (d W : ℕ) (base : List (Usize × alloc.vec.Vec U64)) (S : Submodule (ZMod 2) (Fin d → ZMod 2)) : Prop where
  rows : ∀ a ∈ base, Row d W a.2.val ∧ a.1.val < 64 * W ∧ see .Bit a.2.val a.1.val = 1 ∧ bitsOn d a.2.val ∈ S
  later : base.Pairwise fun a b => see .Bit b.2.val a.1.val = 0
  kernel : ∀ x ∈ S, (∀ a ∈ base, ∀ u : Fin d, u.val = a.1.val → x u = 0) → x = 0
variable {d W : ℕ} {S : Submodule (ZMod 2) (Fin d → ZMod 2)}
theorem echelon_nil : Echelon d W [] ⊥ := ⟨by simp, .nil, fun _ h _ => h⟩
theorem one_one : (1 + 1 : ZMod (size .Bit)) = 0 := by show (1 + 1 : ZMod 2) = 0; decide
theorem one_ne : (1 : ZMod (size .Bit)) ≠ 0 := by show (1 : ZMod 2) ≠ 0; decide
theorem see_bit (r : List U64) (u : ℕ) : see .Bit r u = OnBit.val ((r[u / 64]!).val.testBit (u % 64)) := by
  rw [see, lane, nats_getD!]; rfl

theorem xor_spec (base : alloc.vec.Vec (Usize × alloc.vec.Vec U64)) (row : alloc.vec.Vec U64) (i : Usize) (hi : i.val < base.val.length)
    (hl : base.val[i.val]!.2.val.length = row.val.length) : supply.independent_loop0_loop0 ⟨0#usize, row.len⟩ base row i ⦃ r =>
      r.val.length = row.val.length ∧ ∀ u, see .Bit r.val u = see .Bit row.val u + see .Bit base.val[i.val]!.2.val u ⦄ := by
  unfold supply.independent_loop0_loop0
  refine spec_mono (Roots.rewrite_loop _ (fun k v => v = row.val[k]! ^^^ base.val[i.val]!.2.val[k]!) row.len row (by simp) ?_ ?_) ?_
  · intro k it it' x hk nx hx e
    have hk' : k.val < row.val.length := by simpa using hk
    simp only [supply.independent_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vget base i hi, unc,
      vget _ k (hl ▸ hk'), vmut x k (by omega), lift]
    exact (spec_ok _).2 ⟨_, by rw [e], rfl⟩
  · intro it it' x nx
    simp only [supply.independent_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  · rintro r ⟨h1, h2⟩
    have h1 : r.val.length = row.val.length := by simpa using h1
    refine ⟨h1, fun u => ?_⟩
    by_cases c : u / 64 < row.val.length
    · rw [see_bit, see_bit, see_bit, h2 _ (by simpa using c), UScalar.val_xor, Nat.testBit_xor, OnBit.val_xor]
    · rw [see_past (by simp only [per]; omega), see_past (by simp only [per]; omega), see_past (by simp only [per]; omega), add_zero]
theorem reduce_spec (base : alloc.vec.Vec (Usize × alloc.vec.Vec U64)) (row : alloc.vec.Vec U64) (h : Echelon d W base.val S)
    (hr : Row d W row.val) : supply.independent_loop0 ⟨0#usize, base.len⟩ base row ⦃ r =>
      Row d W r.val ∧ bitsOn d r.val - bitsOn d row.val ∈ S ∧ ∀ a ∈ base.val, see .Bit r.val a.1.val = 0 ⦄ := by
  unfold supply.independent_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec U64) => Row d W r.val ∧ bitsOn d r.val - bitsOn d row.val ∈ S ∧
    ∀ j < k, see .Bit r.val base.val[j]!.1.val = 0) _ _ _ _ (by simp) ⟨hr, by simp, by simp⟩ ?_ ?_
  · rintro i it it' r hi nx ⟨p1, p2, p3⟩
    have hi : i.val < base.val.length := by simpa using hi
    have mem : base.val[i.val]! ∈ base.val := by rw [bang hi]; exact List.getElem_mem hi
    obtain ⟨a1, a2, a3, a4⟩ := h.rows _ mem
    simp only [supply.independent_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vget base i hi, unc]
    step as ⟨k, hk⟩
    simp only [vget' r k (by rw [p1.1]; omega), bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨v, hv⟩
    simp only [lift, bind_tc_ok]
    have e : see .Bit r.val base.val[i.val]!.1.val = OnBit.val (v.val.testBit 0) := by
      rw [see_bit, hv, Nat.testBit_shiftRight, hk, hj, add_zero]
    have low := OnBit.low v
    split
    · rename_i c
      have c : v.val.testBit 0 = true := by rw [eq_val, low] at c; simpa using c
      refine spec_bind (xor_spec base r i hi (a1.1.trans p1.1.symm)) fun r' ⟨l, s⟩ => (spec_ok _).2 ⟨_, rfl, ⟨l.trans p1.1, fun u hu => ?_⟩, ?_,
        fun j hj => ?_⟩
      · rw [s, p1.2 u hu, a1.2 u hu, add_zero]
      · rw [show bitsOn d r'.val = bitsOn d r.val + bitsOn d base.val[i.val]!.2.val from funext fun u => s u]
        convert S.add_mem p2 a4 using 1
        abel
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c' | rfl
        · have := List.pairwise_iff_getElem.1 h.later j i.val (by omega) hi c'
          rw [s, p3 j c', bang hi, bang (show j < _ by omega), this, add_zero]
        · rw [s, e, c, a3]; exact one_one
    · rename_i c
      have c : v.val.testBit 0 = false := by rw [eq_val, low] at c; simp at c ⊢; omega
      refine (spec_ok _).2 ⟨_, rfl, p1, p2, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c' | rfl
      · exact p3 j c'
      · rw [e, c]; rfl
  · rintro it it' r nx ⟨p1, p2, p3⟩
    simp only [supply.independent_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, p1, p2, fun a ha => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    rw [← bang hj]
    exact p3 j (by simpa using hj)
theorem first_spec (row : alloc.vec.Vec U64) : supply.independent_loop1 row 0#usize ⦃ k => k.val ≤ row.val.length ∧
    (∀ j < k.val, row.val[j]!.val = 0) ∧ (k.val < row.val.length → row.val[k.val]!.val ≠ 0) ⦄ := by
  unfold supply.independent_loop1
  refine loop.spec_decr_nat (fun k => row.val.length - k.val) (fun k => k.val ≤ row.val.length ∧ ∀ j < k.val, row.val[j]!.val = 0) _ _ _ ?_
    ⟨by simp, by simp⟩
  rintro k ⟨h1, h2⟩
  unfold supply.independent_loop1.body
  dsimp only
  split
  · rename_i c
    have c : k.val < row.val.length := by simpa using c
    simp only [vget row k c, bind_tc_ok]
    split
    · rename_i z
      have := row.property
      step as ⟨k1, e⟩
      refine ⟨by omega, fun j hj => ?_, by omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 (e ▸ hj) with c' | rfl
      · exact h2 j c'
      · rw [z]; rfl
    · rename_i z
      exact (spec_ok _).2 ⟨h1, h2, fun _ e => z ((eq_val _ _).2 e)⟩
  · rename_i c
    exact (spec_ok _).2 ⟨h1, h2, fun e => absurd (by simpa using e) c⟩
theorem lowest_bit {x : ℕ} (h : x ≠ 0) (lt : x < 2 ^ 64) :
    (List.range 64).findIdx x.testBit < 64 ∧ x.testBit ((List.range 64).findIdx x.testBit) = true := by
  obtain ⟨i, hi⟩ := Nat.exists_testBit_of_ne_zero h
  have : i < 64 := by
    by_contra c
    rw [Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by omega) (by omega)))] at hi
    exact absurd hi (by simp)
  have l : (List.range 64).findIdx x.testBit < (List.range 64).length := List.findIdx_lt_length.2 ⟨i, List.mem_range.2 this, hi⟩
  refine ⟨by simpa using l, ?_⟩
  simpa using List.findIdx_getElem (w := l)

/-- **A row is added if it lies outside the span of the basis.** -/
theorem independent_spec [Fact Words64] (base : alloc.vec.Vec (Usize × alloc.vec.Vec U64)) (row : alloc.vec.Vec U64) (h : Echelon d W base.val S)
    (hr : Row d W row.val) (hW : W < 2 ^ 32) (hb : base.val.length < 2 ^ 32) : supply.independent base row ⦃ b base' =>
      (b = true ↔ bitsOn d row.val ∉ S) ∧ Echelon d W base'.val (S ⊔ Submodule.span (ZMod 2) {bitsOn d row.val}) ∧
      base'.val.length = base.val.length + b.toNat ⦄ := by
  have big := Calls.wide
  unfold supply.independent
  refine spec_bind (reduce_spec base row h hr) fun r ⟨p1, p2, p3⟩ => spec_bind (first_spec r) fun k ⟨k1, k2, k3⟩ => ?_
  dsimp only
  split
  · rename_i c
    have c : k.val = r.val.length := by simpa [eq_val] using c
    have z : bitsOn d r.val = 0 := funext fun u => by
      by_cases lt : u.val / 64 < r.val.length
      · rw [bitsOn, see_bit, k2 _ (by omega)]; simp [OnBit.val_false]; rfl
      · exact see_past (by simp only [per]; omega)
    have m : bitsOn d row.val ∈ S := by simpa [z] using p2
    refine (spec_ok _).2 ⟨by simp [m], ?_, by simp⟩
    rwa [sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 m)]
  · rename_i c
    have c : k.val < r.val.length := by simp [eq_val] at c; omega
    have lr := p1.1
    step as ⟨i2, h2⟩
    simp only [vget' r k c, bind_tc_ok]
    step as ⟨i4, h4⟩
    obtain ⟨b1, b2⟩ := lowest_bit (k3 c) r.val[k.val]!.hBounds
    rw [← h4] at b1 b2
    simp only [lift, bind_tc_ok]
    have h5 : (UScalar.cast .Usize i4).val = i4.val := by scalar_tac
    step as ⟨i6, h6⟩
    step as ⟨base', e⟩
    have one : see .Bit r.val i6.val = 1 := by
      rw [see_bit, show i6.val / 64 = k.val by omega, show i6.val % 64 = i4.val by omega, b2]; rfl
    have lt : i6.val < d := by
      by_contra c'
      exact one_ne (one ▸ p1.2 _ (by omega))
    have out : bitsOn d r.val ∉ S := fun m => one_ne (one ▸ congrFun (h.kernel _ m fun a ha u hu => by rw [bitsOn, hu]; exact p3 a ha) ⟨_, lt⟩)
    have inn : bitsOn d r.val ∈ S ⊔ Submodule.span (ZMod 2) {bitsOn d row.val} := by
      simpa using Submodule.add_mem_sup p2 (Submodule.mem_span_singleton_self (bitsOn d row.val))
    refine ⟨by simpa using fun m => out (by simpa using S.add_mem p2 m), ⟨fun a ha => ?_, ?_, fun x hx z => ?_⟩, by simp [e]⟩
    · rw [e, List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · obtain ⟨a1, a2, a3, a4⟩ := h.rows a ha
        exact ⟨a1, a2, a3, Submodule.mem_sup_left a4⟩
      · exact ⟨p1, by dsimp only; omega, one, inn⟩
    · rw [e, List.pairwise_append]
      exact ⟨h.later, by simp, fun a ha b hb => by rw [List.mem_singleton.1 hb]; exact p3 a ha⟩
    · obtain ⟨s, hs, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hy
      have m : s + a • bitsOn d row.val - a • bitsOn d r.val ∈ S := by
        convert S.sub_mem hs (S.smul_mem a p2) using 1
        rw [smul_sub]; ring
      have z0 := h.kernel _ m fun b hb u hu => by
        have : bitsOn d r.val u = 0 := by rw [bitsOn, hu]; exact p3 b hb
        rw [Pi.sub_apply, z b (by simp [e, hb]) u hu, Pi.smul_apply, this, smul_zero, sub_zero]
      rw [sub_eq_zero] at z0
      have := z (i6, r) (by simp [e]) ⟨_, lt⟩ rfl
      rw [z0, Pi.smul_apply, show bitsOn d r.val ⟨_, lt⟩ = 1 from one, smul_eq_mul, mul_one] at this
      rw [z0, this, zero_smul]

/-- The basis spans the rows of the items that were taken. -/
def Spans {α : Type} (d W : ℕ) (row : α → ℕ → ℤ) (base : List (Usize × alloc.vec.Vec U64)) (taken : List α) : Prop :=
  Echelon d W base (Submodule.span (ZMod 2) ((fun x (u : Fin d) => (row x u : ZMod 2)) '' {y | y ∈ taken})) ∧ base.length = taken.length
theorem spans_nil {α : Type} (row : α → ℕ → ℤ) : Spans d W row [] [] := ⟨by simpa using echelon_nil, rfl⟩
/-- The turn of independentOf on the item x. -/
def turnOf {α : Type} (p d : ℕ) (row : α → ℕ → ℤ) (taken : List α) (x : α) : List α :=
  if taken.length < d ∧ (fun u : Fin d => (row x u : ZMod p)) ∉ Submodule.span (ZMod p) ((fun x (u : Fin d) => (row x u : ZMod p)) '' {y | y ∈ taken})
  then taken ++ [x] else taken
theorem independentOf_eq {α : Type} (p d : ℕ) (row : α → ℕ → ℤ) (l : List α) : independentOf p d row l = l.foldl (turnOf p d row) [] := rfl
theorem turnOf_full {α : Type} {p : ℕ} {row : α → ℕ → ℤ} {taken : List α} (h : ¬ taken.length < d) (x : α) : turnOf p d row taken x = taken :=
  if_neg fun c => h c.1
/-- **The call is one turn of independentOf,** while fewer than d items are taken. -/
theorem independent_turn [Fact Words64] {α : Type} {row : α → ℕ → ℤ} {taken : List α} (base : alloc.vec.Vec (Usize × alloc.vec.Vec U64))
    (r : alloc.vec.Vec U64) (x : α) (h : Spans d W row base.val taken) (hr : Row d W r.val) (e : ∀ u < d, see .Bit r.val u = row x u)
    (lt : taken.length < d) (hd : d ≤ 2 ^ 32) (hW : W < 2 ^ 32) : supply.independent base r ⦃ b base' =>
      turnOf 2 d row taken x = (if b then taken ++ [x] else taken) ∧ Spans d W row base'.val (turnOf 2 d row taken x) ⦄ := by
  have e' : bitsOn d r.val = fun u : Fin d => (row x u : ZMod 2) := funext fun u => e u u.2
  refine spec_mono (independent_spec base r h.1 hr hW (by rw [h.2]; omega)) ?_
  rintro ⟨b, base'⟩ ⟨h1, h2, h3⟩
  rw [e'] at h1 h2
  cases b
  · have m := not_not.1 (mt h1.2 (by simp))
    have t : turnOf 2 d row taken x = taken := if_neg fun c => c.2 m
    rw [sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 m)] at h2
    exact ⟨t, t.symm ▸ ⟨h2, by simpa [h.2] using h3⟩⟩
  · have t : turnOf 2 d row taken x = taken ++ [x] := if_pos ⟨lt, h1.1 rfl⟩
    refine ⟨t, t.symm ▸ ⟨?_, by simpa [h.2] using h3⟩⟩
    rwa [show {y | y ∈ taken ++ [x]} = {y | y ∈ taken} ∪ {x} by ext; simp [or_comm], Set.image_union, Set.image_singleton, Submodule.span_union]

end Refine.LargeEngine.Proof.Frames
