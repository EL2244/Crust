import Refine.Mldsa.Proof.Keccak
import Rust.GlazeJoined.Funs.Tree
/-! # Four states of Keccak side by side -/
noncomputable section
namespace Refine.GlazeJoined.Tree
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined
open Common (Bytes)
open Fips204 Fips204.Keccak Mldsa Mldsa.Round

abbrev Four := Std.Array U64 100#usize
/-- Word i of an array, and state l of the four. -/
def W {n : Usize} (a : Std.Array U64 n) (i : ℕ) : Lane := (a.val[i]!).bv
def quad (a : Four) (l : ℕ) : State := Vector.ofFn fun w => W a (4 * w.val + l)
theorem lane_quad (a : Four) (l w : ℕ) (h : w < 25) : lane (quad a l) w = W a (4 * w + l) := by simp [lane, quad, h]
theorem W_set {n : Usize} (a : Std.Array U64 n) (i : Usize) (v : U64) (hi : i.val < n.val) (m : ℕ) :
    W (a.set i v) m = if m = i.val then v.bv else W a m := by
  unfold W
  rw [Array.set_val_eq]
  by_cases h : m = i.val
  · subst h; rw [if_pos rfl, getElem!_pos _ _ (by simpa using hi)]; simp
  · rw [if_neg h]; simp [List.getElem!_eq_getElem?_getD, Ne.symm h]
theorem get_W {n : Usize} (a : Std.Array U64 n) (i : Usize) (h : i.val < n.val) : Array.index_usize a i ⦃ x => x.bv = W a i.val ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, W, getElem!_pos _ _ (by simpa using h)]
theorem put_W {n : Usize} (a : Std.Array U64 n) (i : Usize) (v : U64) (h : i.val < n.val) :
    Array.update a i v ⦃ r => ∀ m, W r m = if m = i.val then v.bv else W a m ⦄ := by
  step as ⟨x, hx⟩
  rw [hx]; exact W_set a i v h _
theorem turn_get (i : Usize) (h : i.val < 25) : Array.index_usize tree.TURNS i ⦃ x => x.val = offset (i.val % 5) (i.val / 5) % 64 ⦄ := by
  have e : ∀ i < 25, (tree.TURNS.val.getD i 0#u32).val = offset (i % 5) (i / 5) % 64 := by unfold tree.TURNS; decide +kernel
  step as ⟨x, hx⟩
  rw [hx, ← e i.val h, List.getD_eq_getElem _ _ (by simpa using h)]
theorem five_get {T : Type} [Inhabited T] (x0 x1 x2 x3 x4 : T) (i : Usize) (k : ℕ) (h : i.val = k) (hk : k < 5) :
    Array.index_usize (Array.make 5#usize [x0, x1, x2, x3, x4]) i ⦃ x => x = [x0, x1, x2, x3, x4][k]! ⦄ := by
  subst h
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos _ _ (by simpa using hk)]; rfl

/-- One entry of b. -/
theorem b_part {β : Type} (a : Four) (d : Std.Array U64 5#usize) (l f : Usize) (x y : ℕ) (hl : l.val < 4) (hx : x < 5) (hy : y < 5)
    (hf : f.val = (x + 3 * y) % 5 + 5 * x) (hd : ∀ k < 5, W d k = dcol (quad a l.val) k) (k : U64 → Result β) (post : β → Prop)
    (hk : ∀ v : U64, v.bv = lane (pi (rho (theta (quad a l.val)))) (x + 5 * y) → k v ⦃ post ⦄) :
    (do let i26 ← 4#usize * f
        let i27 ← i26 + l
        let i28 ← Array.index_usize a i27
        let i30 ← f % 5#usize
        let i31 ← Array.index_usize d i30
        let i32 ← lift (i28 ^^^ i31)
        let i34 ← Array.index_usize tree.TURNS f
        let i35 ← lift (core.num.U64.rotate_left i32 i34)
        k i35) ⦃ post ⦄ := by
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  step with get_W a j (by simp; omega) as ⟨u, hu⟩
  step as ⟨m, hm⟩
  step with get_W d m (by simp; omega) as ⟨v, hv⟩
  step as ⟨z, _, hz⟩
  step with turn_get f (by omega) as ⟨t, ht⟩
  simp only [lift, bind_tc_ok]
  refine hk _ ?_
  replace hz : U64.bv z = U64.bv u ^^^ U64.bv v := hz
  show (U64.bv z).rotateLeft t.val = _
  rw [prt_at _ _ _ _ hx hy rfl, ht, rotateLeft_mod, hz, lane_quad _ _ _ (by omega), ← hd _ (by omega), ← hf, hu, hv, hj, hi, hm,
    show f.val % 5 = (x + 3 * y) % 5 by omega, show f.val / 5 = x by omega]

theorem idx0 {T : Type} (x0 x1 x2 x3 x4 : T) : Array.index_usize (Array.make 5#usize [x0, x1, x2, x3, x4]) 0#usize = ok x0 := rfl
theorem idx1 {T : Type} (x0 x1 x2 x3 x4 : T) : Array.index_usize (Array.make 5#usize [x0, x1, x2, x3, x4]) 1#usize = ok x1 := rfl
theorem idx2 {T : Type} (x0 x1 x2 x3 x4 : T) : Array.index_usize (Array.make 5#usize [x0, x1, x2, x3, x4]) 2#usize = ok x2 := rfl
theorem idx3 {T : Type} (x0 x1 x2 x3 x4 : T) : Array.index_usize (Array.make 5#usize [x0, x1, x2, x3, x4]) 3#usize = ok x3 := rfl
theorem idx4 {T : Type} (x0 x1 x2 x3 x4 : T) : Array.index_usize (Array.make 5#usize [x0, x1, x2, x3, x4]) 4#usize = ok x4 := rfl

/-- The place of a source lane. -/
theorem from_part {β : Type} (c y : Usize) (hc : c.val < 5) (hy : y.val < 5) (k : Usize → Result β) (post : β → Prop)
    (hk : ∀ f : Usize, f.val = (c.val + 3 * y.val) % 5 + 5 * c.val → k f ⦃ post ⦄) :
    (do let i ← 3#usize * y
        let i1 ← c + i
        let i2 ← i1 % 5#usize
        let i3 ← 5#usize * c
        let i4 ← i2 + i3
        k i4) ⦃ post ⦄ := by
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  exact hk _ (by omega)
/-- One word of a row after chi. -/
theorem chi_part {β : Type} (B : State) (b0 b1 b2 b3 b4 bx : U64) (c l y : Usize) (hc : c.val < 5) (hy : y.val < 5) (hl : l.val < 4)
    (hb : ∀ x < 5, ([b0, b1, b2, b3, b4][x]!).bv = lane B (x + 5 * y.val)) (hx : bx = [b0, b1, b2, b3, b4][c.val]!)
    (k : Usize → U64 → Result β) (post : β → Prop)
    (hk : ∀ (i : Usize) (v : U64), i.val = 4 * (c.val + 5 * y.val) + l.val → v.bv = lane (chi B) (c.val + 5 * y.val) → k i v ⦃ post ⦄) :
    (do let i81 ← c + 1#usize
        let i82 ← i81 % 5#usize
        let i83 ← Array.index_usize (Array.make 5#usize [b0, b1, b2, b3, b4]) i82
        let i84 ← lift (~~~ i83)
        let i85 ← c + 2#usize
        let i86 ← i85 % 5#usize
        let i87 ← Array.index_usize (Array.make 5#usize [b0, b1, b2, b3, b4]) i86
        let i88 ← lift (i84 &&& i87)
        let i89 ← 5#usize * y
        let i90 ← c + i89
        let i91 ← 4#usize * i90
        let i92 ← i91 + l
        let i93 ← lift (bx ^^^ i88)
        k i92 i93) ⦃ post ⦄ := by
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step with five_get b0 b1 b2 b3 b4 i2 ((c.val + 1) % 5) (by omega) (by omega) as ⟨u, hu⟩
  simp only [lift, bind_tc_ok]
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  step with five_get b0 b1 b2 b3 b4 i6 ((c.val + 2) % 5) (by omega) (by omega) as ⟨v, hv⟩
  step as ⟨i9, h9⟩
  step as ⟨i10, h10⟩
  step as ⟨i11, h11⟩
  step as ⟨i12, h12⟩
  refine hk _ _ (by omega) ?_
  rw [chi_at _ _ _ hc hy, ← hb _ hc, ← hb _ (by omega), ← hb _ (by omega), ← hx, ← hu, ← hv]
  rfl

set_option maxRecDepth 20000 in
theorem row_spec (a next : Four) (d : Std.Array U64 5#usize) (l y : Usize) (hl : l.val < 4) (hy : y.val < 5)
    (hd : ∀ k < 5, W d k = dcol (quad a l.val) k) : tree.row a d next l y ⦃ r => ∀ m, W r m =
      if m % 4 = l.val ∧ m / 20 = y.val then lane (chi (pi (rho (theta (quad a l.val))))) (m / 4) else W next m ⦄ := by
  unfold tree.row
  refine from_part 0#usize y (by simp) hy _ _ fun f0 e0 => ?_
  refine from_part 1#usize y (by simp) hy _ _ fun f1 e1 => ?_
  refine from_part 2#usize y (by simp) hy _ _ fun f2 e2 => ?_
  refine from_part 3#usize y (by simp) hy _ _ fun f3 e3 => ?_
  refine from_part 4#usize y (by simp) hy _ _ fun f4 e4 => ?_
  simp only [idx0, idx1, idx2, idx3, idx4, bind_tc_ok]
  refine b_part a d l f0 0 y.val hl (by omega) hy e0 hd _ _ fun b0 h0 => ?_
  refine b_part a d l f1 1 y.val hl (by omega) hy e1 hd _ _ fun b1 h1 => ?_
  refine b_part a d l f2 2 y.val hl (by omega) hy e2 hd _ _ fun b2 h2 => ?_
  refine b_part a d l f3 3 y.val hl (by omega) hy e3 hd _ _ fun b3 h3 => ?_
  refine b_part a d l f4 4 y.val hl (by omega) hy e4 hd _ _ fun b4 h4 => ?_
  generalize pi (rho (theta (quad a l.val))) = B at *
  have hb : ∀ x < 5, ([b0, b1, b2, b3, b4][x]!).bv = lane B (x + 5 * y.val) := by
    intro x hx; interval_cases x <;> assumption
  refine chi_part B b0 b1 b2 b3 b4 b0 0#usize l y (by simp) hy hl hb rfl _ _ fun p0 v0 q0 w0 => ?_
  step with put_W next p0 v0 (by simp at q0 ⊢; omega) as ⟨n0, s0⟩
  refine chi_part B b0 b1 b2 b3 b4 b1 1#usize l y (by simp) hy hl hb rfl _ _ fun p1 v1 q1 w1 => ?_
  step with put_W n0 p1 v1 (by simp at q1 ⊢; omega) as ⟨n1, s1⟩
  refine chi_part B b0 b1 b2 b3 b4 b2 2#usize l y (by simp) hy hl hb rfl _ _ fun p2 v2 q2 w2 => ?_
  step with put_W n1 p2 v2 (by simp at q2 ⊢; omega) as ⟨n2, s2⟩
  refine chi_part B b0 b1 b2 b3 b4 b3 3#usize l y (by simp) hy hl hb rfl _ _ fun p3 v3 q3 w3 => ?_
  step with put_W n2 p3 v3 (by simp at q3 ⊢; omega) as ⟨n3, s3⟩
  refine chi_part B b0 b1 b2 b3 b4 b4 4#usize l y (by simp) hy hl hb rfl _ _ fun p4 v4 q4 w4 => ?_
  refine spec_mono (put_W n3 p4 v4 (by simp at q4 ⊢; omega)) fun r s4 m => ?_
  simp only [UScalar.ofNatCore_val_eq] at q0 q1 q2 q3 q4 w0 w1 w2 w3 w4
  rw [s4, s3, s2, s1, s0, w0, w1, w2, w3, w4, q0, q1, q2, q3, q4]
  split_ifs <;> first | rfl | omega | (congr 1; omega)

end Refine.GlazeJoined.Tree
