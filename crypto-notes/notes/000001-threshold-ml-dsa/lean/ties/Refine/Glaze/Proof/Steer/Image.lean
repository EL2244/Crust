import Refine.Glaze.Proof.Steer.Base
/-! # The image, its shift and its parts -/
noncomputable section
namespace Refine.Glaze.Steer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical ControlFlow Finset Steering
open Common (Bytes Fq q)
open Fips204 (R Rq real toRq decompose w1Encode)
open Mldsa (par ri rq vi used Red AllRed AllUnder IsMatrix ballLoop centre1 Poly intProduct)
open Ans (q_eq get_set)
open Comb (vec_read format_set)

theorem slice_read {T : Type} [Inhabited T] (s : Slice T) (i : Usize) (h : i.val < s.val.length) :
    Slice.index_usize s i ⦃ x => x = s.val[i.val]! ⦄ := by
  step as ⟨x, ex⟩
  rw [ex, getElem!_pos]
theorem cells_get (x : List (Std.Array U16 256#usize)) (k i : ℕ) (hk : k < x.length) (hi : i < 256) :
    (cellsOf x)[k * 256 + i]! = ((x[k]!).val[i]!).val := by
  induction x generalizing k with
  | nil => simp at hk
  | cons a x ih =>
    have la : (nats a.val).length = 256 := by simp
    rw [cellsOf, List.flatMap_cons]
    cases k with
    | zero =>
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem!_cons_zero]
      rw [getElem!_pos _ i (by omega), getElem!_pos a.val i (by simpa using hi)]; simp [nats]
    | succ k =>
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), ← List.getElem!_eq_getElem?_getD, la,
        show (k + 1) * 256 + i - 256 = k * 256 + i by omega, List.getElem!_cons_succ]
      exact ih k (by simpa using hk)
theorem cells_length (x : List (Std.Array U16 256#usize)) : (cellsOf x).length = x.length * 256 := by
  induction x with
  | nil => rfl
  | cons a x ih => rw [cellsOf, List.flatMap_cons, List.length_append, ← cellsOf, ih]; simp; omega

/-- An inner loop that fills row k of v with words of values f, and leaves the other rows. -/
theorem row_loop {ty β : Type} [Inhabited ty] (val : ty → ℤ) (f : ℕ → ℤ) (k : ℕ) (v : Vec (Std.Array ty 256#usize))
    (body : Span × Vec (Std.Array ty 256#usize) → Result (ControlFlow (Span × Vec (Std.Array ty 256#usize)) β))
    (out : Vec (Std.Array ty 256#usize) → β) (hk : k < v.val.length)
    (hs : ∀ (i : Usize) it it' (u : Vec (Std.Array ty 256#usize)) (hu : k < u.val.length), i.val < 256 → nextOf it = ok (some i, it') →
      body (it, u) ⦃ r => ∃ (u' : Vec _) (x : ty), r = cont (it', u') ∧ u'.val = u.val.set k (u.val[k].set i x) ∧ val x = f i.val ⦄)
    (hd : ∀ it it' u, nextOf it = ok (none, it') → body (it, u) = ok (done (out u))) :
    loop body (⟨0#usize, 256#usize⟩, v) ⦃ r => ∃ u, r = out u ∧ u.val.length = v.val.length ∧
      (∀ i < 256, val (u.val[k]!).val[i]! = f i) ∧ ∀ k' ≠ k, ∀ i : ℕ, (u.val[k']!).val[i]! = (v.val[k']!).val[i]! ⦄ := by
  refine index_loop _ (fun n (u : Vec _) => u.val.length = v.val.length ∧ (∀ i < n, val (u.val[k]!).val[i]! = f i) ∧
    ∀ k' ≠ k, ∀ i : ℕ, (u.val[k']!).val[i]! = (v.val[k']!).val[i]!) _ _ _ _ (by simp) ⟨rfl, nofun, fun _ _ _ => rfl⟩ ?_ ?_
  · rintro i it it' u hi e ⟨a1, a2, a3⟩
    have hi : i.val < 256 := hi
    refine spec_mono (hs i it it' u (a1 ▸ hk) hi e) ?_
    rintro _ ⟨u', x, rfl, eu, ex⟩
    refine ⟨_, rfl, by rw [eu, List.length_set, a1], fun j hj => ?_, fun k' c j => ?_⟩
    · rw [eu, row_set _ _ _ _ hi]
      by_cases c : j = i.val
      · rw [if_pos ⟨rfl, c⟩, ex, c]
      · rw [if_neg (fun h => c h.2)]; exact a2 j (by omega)
    · rw [eu, row_set _ _ _ _ hi, if_neg (fun h => c h.1)]; exact a3 k' c j
  · rintro it it' u e ⟨a1, a2, a3⟩
    rw [hd it it' u e]
    exact (spec_ok _).2 ⟨_, rfl, u, rfl, a1, a2, a3⟩
/-- The rows below k hold f. -/
def Upto {ty : Type} [Inhabited ty] (val : ty → ℤ) (n : ℕ) (f : ℕ → ℕ → ℤ) (k : ℕ) (v : List (Std.Array ty 256#usize)) : Prop :=
  v.length = n ∧ ∀ k' < k, ∀ i < 256, val (v[k']!).val[i]! = f k' i
theorem Upto.next {ty : Type} [Inhabited ty] {val : ty → ℤ} {n f k} {v u : List (Std.Array ty 256#usize)} (h : Upto val n f k v)
    (h1 : u.length = v.length) (h2 : ∀ i < 256, val (u[k]!).val[i]! = f k i)
    (h3 : ∀ k' ≠ k, ∀ i : ℕ, (u[k']!).val[i]! = (v[k']!).val[i]!) : Upto val n f (k + 1) u :=
  ⟨h1.trans h.1, fun k' hk i hi => by
    by_cases c : k' = k
    · rw [c]; exact h2 i hi
    · rw [h3 k' c]; exact h.2 k' (by omega) i hi⟩

theorem image_range (S : Steering.Key) (x T k i) : 0 ≤ image S x T k i ∧ image S x T k i < q :=
  ⟨Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide)⟩
theorem summed_spec (S : Steering.Key) (cell : I64) (hc : cell.val = S.cell ∧ 0 ≤ S.cell ∧ S.cell < 2 ^ 14)
    (x : Slice (Std.Array U16 256#usize)) (T : Usize) (hT : T.val < 2 ^ 16) :
    steer.summed cell x T ⦃ w => Has u32 w.val x.val.length (image S (cellsOf x.val) T.val) ⦄ := by
  have hQ := Q_val
  unfold steer.summed
  step with rows_spec core.clone.CloneU32 (fun _ => rfl) 0#u32 x.len as ⟨out, lo, _⟩
  unfold steer.summed_loop0
  refine index_loop _ (fun k (v : Vec Poly) => Upto u32 x.val.length (image S (cellsOf x.val) T.val) k v.val) _ _ _ _ (by simp)
    ⟨by simpa using lo, nofun⟩ ?_ ?_
  · rintro k it it' v hk e a
    have hk : k.val < x.val.length := by simpa using hk
    simp only [steer.summed_loop0.body, e, bind_tc_ok]
    refine spec_bind (row_loop u32 (image S (cellsOf x.val) T.val k.val) k.val v _ id (a.1 ▸ hk) ?_ ?_) ?_
    · intro i it it' u hu hi e
      simp only [steer.summed_loop0_loop0.body, e, bind_tc_ok, lift]
      step with slice_read x k hk as ⟨a1, e1⟩
      step with Mldsa.read_spec a1 i hi as ⟨c, ec⟩
      have c1 : (UScalar.hcast IScalarTy.I64 c).val = c.val := by
        have := c.hBounds
        rw [UScalar.hcast_val_eq]
        exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp only [IScalarTy.numBits, UScalarTy.numBits] at *; omega)
      have c2 : (UScalar.hcast IScalarTy.I64 T).val = T.val := by
        rw [UScalar.hcast_val_eq]
        exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp only [IScalarTy.numBits]; omega)
      have cb : (c.val : ℤ) < 2 ^ 16 := by have := c.hBounds; simp only [UScalarTy.numBits] at this; exact_mod_cast this
      have p1 : 0 ≤ (c.val : ℤ) * cell.val ∧ (c.val : ℤ) * cell.val ≤ 2 ^ 16 * 2 ^ 14 :=
        ⟨mul_nonneg (by positivity) (by omega), mul_le_mul cb.le (by omega) (by omega) (by positivity)⟩
      have p2 : 0 ≤ (T.val : ℤ) * cell.val ∧ (T.val : ℤ) * cell.val ≤ 2 ^ 16 * 2 ^ 14 :=
        ⟨mul_nonneg (by positivity) (by omega), mul_le_mul (by exact_mod_cast hT.le) (by omega) (by omega) (by positivity)⟩
      generalize UScalar.hcast IScalarTy.I64 c = c' at c1 ⊢
      generalize UScalar.hcast IScalarTy.I64 T = T' at c2 ⊢
      rw [← c1] at p1; rw [← c2] at p2
      step as ⟨i3, e3⟩
      step as ⟨i5, e5⟩
      step as ⟨i6, e6⟩
      rw [c1] at e3 p1; rw [c2] at e5 p2
      have e6' : i6.val = i5.val / 2 := by rw [e6]; exact Int.tdiv_eq_ediv_of_nonneg (by omega)
      step as ⟨i7, e7⟩
      step as ⟨i8, e8⟩
      have e8' : i8.val = i7.val % 8380417 := by rw [e8, hQ]; exact Int.tmod_eq_emod_of_nonneg (by omega)
      step as ⟨a2, back, ea, eb⟩
      step as ⟨a3, e9⟩
      refine ⟨_, _, rfl, by rw [eb, e9, ea, alloc.vec.Vec.set_val_eq], ?_⟩
      have : ((IScalar.hcast UScalarTy.U32 i8).val : ℤ) = i8.val := by
        rw [IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
      rw [u32, this, e8', e7, e3, e6', e5, Steering.image, cells_get _ _ _ hk hi, ← e1, ← ec, hc.1, q_eq]; rfl
    · intro it it' u e; simp only [steer.summed_loop0_loop0.body, e, bind_tc_ok, id]; rfl
    · rintro _ ⟨u, rfl, b1, b2, b3⟩
      exact (spec_ok _).2 ⟨_, rfl, a.next b1 b2 b3⟩
  · rintro it it' v e a
    simp only [steer.summed_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [Has, Upto] using a⟩

theorem hcast32 (x : U32) : (UScalar.hcast IScalarTy.I64 x).val = x.val := by
  have := x.hBounds
  rw [UScalar.hcast_val_eq]
  exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp only [IScalarTy.numBits, UScalarTy.numBits] at *; omega)
/-- The read of X^e f at place i, from a row a that holds f. -/
theorem turn_spec (a : Ints) (f : ℕ → ℤ) (i e : Usize) (hi : i.val < 256) (he : e.val < 256)
    (ha : ∀ j < 256, (a.val[j]!).val = f j ∧ 0 ≤ f j ∧ f j < q) {β} (k : I64 → Result β) (P : β → Prop)
    (hk : ∀ y : I64, y.val = turn f e.val i.val → |y.val| < q → k y ⦃ P ⦄) :
    (do let i2 ← i + 256#usize
        let i3 ← i2 - e
        let i4 ← i3 % 256#usize
        let a2 ← Array.index_usize a i4
        let a3 ← if i >= e then ok a2 else -. a2
        k a3) ⦃ P ⦄ := by
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step with Mldsa.read_spec a i4 (by show i4.val < 256; omega) as ⟨y, ey⟩
  obtain ⟨b1, b2, b3⟩ := ha i4.val (by omega)
  rw [← ey] at b1
  rw [q_eq] at b3
  split
  · rename_i c
    have c : e.val ≤ i.val := c
    simp only [bind_tc_ok]
    refine hk y ?_ (by rw [q_eq, abs_lt]; omega)
    rw [b1, turn, if_pos c]; congr 1; omega
  · rename_i c
    have c : ¬ e.val ≤ i.val := c
    step as ⟨z, ez⟩
    refine hk z ?_ (by rw [q_eq, abs_lt]; omega)
    rw [ez, b1, turn, if_neg c]; congr 2; omega

theorem shifted_spec {T S} (h : TableIs T S) (w : Slice Poly) (W : ℕ → ℕ → ℤ) (hw : Has u32 w.val S.P.k W) (b e : Usize)
    (hb : b.val < 8) (he : e.val < 512) :
    steer.Table.shifted T w b e ⦃ v => Has i64 v.val S.P.k (moved S W (b.val, e.val)) ⦄ := by
  have hQ := Q_val
  unfold steer.Table.shifted
  refine spec_bind (?_ : WP.spec _ fun p : I64 × Usize => p.1.val = sign e.val ∧ p.2.val = e.val % 256) ?_
  · split
    · rename_i c
      have c : 256 ≤ e.val := c
      step as ⟨i, ei⟩
      exact ⟨by rw [sign, if_neg (by omega)]; rfl, by omega⟩
    · rename_i c
      have c : ¬ 256 ≤ e.val := c
      exact (spec_ok _).2 ⟨by rw [sign, if_pos (by omega)]; rfl, by show e.val = _; omega⟩
  rintro ⟨sg, ex⟩ ⟨es, ee⟩
  dsimp only at es ee ⊢
  have sg1 : sg.val = 1 ∨ sg.val = -1 := by rw [es, sign]; split <;> simp
  step with rows_spec core.clone.CloneI64 (fun _ => rfl) 0#i64 w.len as ⟨out, lo, _⟩
  unfold steer.Table.shifted_loop0
  have lw := hw.1
  refine index_loop _ (fun k (v : steer.Table × Vec Ints) => v.1 = T ∧ Upto i64 S.P.k (moved S W (b.val, e.val)) k v.2.val) _ _ _ _
    (by simp) ⟨rfl, by simpa [lw] using lo, nofun⟩ ?_ ?_
  · rintro k it it' ⟨T', v⟩ hk e' ⟨hT, a⟩
    obtain rfl : T = T' := hT.symm
    dsimp only at a
    have hk : k.val < S.P.k := by simpa [lw] using hk
    simp only [steer.Table.shifted_loop0.body, e', bind_tc_ok]
    refine spec_bind (row_loop i64 (moved S W (b.val, e.val) k.val) k.val v _ (fun u => (T, u)) (a.1 ▸ hk) ?_ ?_) ?_
    · intro i it it' u hu hi e''
      simp only [steer.Table.shifted_loop0_loop0.body, e'', bind_tc_ok, lift]
      step with slice_read w k (by omega) as ⟨a1, e1⟩
      step with Mldsa.read_spec a1 i hi as ⟨c, ec⟩
      have c1 := hcast32 c
      have cb : (c.val : ℤ) < 2 ^ 32 := by have := c.hBounds; simp only [UScalarTy.numBits] at this; exact_mod_cast this
      step with Mldsa.read_spec T.cols 0#usize (by decide) as ⟨v1, ev1⟩
      step with vec_read v1 k (by rw [ev1]; exact (h.lens.2.2.2 0 (by decide)) ▸ hk) as ⟨r0, er0⟩
      refine turn_spec r0 (S.col 0 k.val) i ex hi (by omega) (fun j hj => by rw [er0, ev1]; exact h.cols 0 (by decide) _ hk j hj) _ _
        fun y ey yb => ?_
      rw [q_eq, abs_lt] at yb
      have : -8380417 < sg.val * y.val ∧ sg.val * y.val < 8380417 := by rcases sg1 with s | s <;> rw [s] <;> omega
      step as ⟨i5, e5⟩
      step as ⟨v2, e2⟩
      step with Mldsa.read_spec T.cols 1#usize (by decide) as ⟨v3, ev3⟩
      step with vec_read v3 k (by rw [ev3]; exact (h.lens.2.2.2 1 (by decide)) ▸ hk) as ⟨r1, er1⟩
      refine turn_spec r1 (S.col 1 k.val) i b hi (by omega) (fun j hj => by rw [er1, ev3]; exact h.cols 1 (by decide) _ hk j hj) _ _
        fun z ez zb => ?_
      rw [q_eq, abs_lt] at zb
      step as ⟨v4, e4⟩
      step with rem_euclid_spec v4 params.Q (by omega) as ⟨i9, e9⟩
      step as ⟨a7, back, ea, eb⟩
      step as ⟨a8, e8⟩
      refine ⟨_, _, rfl, by rw [eb, e8, ea, alloc.vec.Vec.set_val_eq], ?_⟩
      rw [i64, e9, e4, e2, e5, c1, hQ, moved, ← hw.2 _ hk _ hi, ← e1, ← ec, ey, ez, es, ee, q_eq]; rfl
    · intro it it' u e; simp only [steer.Table.shifted_loop0_loop0.body, e, bind_tc_ok]; rfl
    · rintro _ ⟨u, rfl, b1, b2, b3⟩
      exact (spec_ok _).2 ⟨_, rfl, rfl, a.next b1 b2 b3⟩
  · rintro it it' ⟨_, v⟩ e' ⟨rfl, a⟩
    simp only [steer.Table.shifted_loop0.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa [Has, Upto, lw] using a⟩

theorem parts_spec (f : params.Format) (wd : Slice Ints) (hi : Vec Poly) (lo : Vec Ints) (n : Usize) (D : ℕ → ℕ → ℤ)
    (hw : Has i64 wd.val n.val D) (hD : ∀ k i, 0 ≤ D k i ∧ D k i < q) (h1 : hi.val.length = n.val) (h2 : lo.val.length = n.val) :
    steer.choose_loop0 ⟨0#usize, n⟩ f wd hi lo ⦃ hi' lo' =>
      Has u32 hi'.val n.val (fun k i => (decompose (par (setOf f)) (D k i : Fq)).1) ∧
      Has i64 lo'.val n.val (fun k i => (decompose (par (setOf f)) (D k i : Fq)).2) ⦄ := by
  unfold steer.choose_loop0
  refine index_loop _ (fun k (v : Vec Poly × Vec Ints) =>
    Upto u32 n.val (fun k i => (decompose (par (setOf f)) (D k i : Fq)).1) k v.1.val ∧
    Upto i64 n.val (fun k i => (decompose (par (setOf f)) (D k i : Fq)).2) k v.2.val) _ _ _ _
    (by simp) ⟨⟨h1, nofun⟩, h2, nofun⟩ ?_ ?_
  · rintro k it it' ⟨u, v⟩ hk e ⟨a, b⟩
    dsimp only at a b
    simp only [steer.choose_loop0.body, e, bind_tc_ok]
    refine spec_bind (?_ : WP.spec _ fun p : Vec Poly × Vec Ints => Upto u32 n.val _ (k.val + 1) p.1.val ∧ Upto i64 n.val _ (k.val + 1) p.2.val)
      fun p hp => (spec_ok _).2 ⟨_, rfl, hp⟩
    unfold steer.choose_loop0_loop0
    refine index_loop _ (fun m (p : Vec Poly × Vec Ints) =>
      (p.1.val.length = u.val.length ∧ (∀ i < m, u32 (p.1.val[k.val]!).val[i]! = (decompose (par (setOf f)) (D k.val i : Fq)).1) ∧
        ∀ k' ≠ k.val, ∀ i : ℕ, (p.1.val[k']!).val[i]! = (u.val[k']!).val[i]!) ∧
      (p.2.val.length = v.val.length ∧ (∀ i < m, i64 (p.2.val[k.val]!).val[i]! = (decompose (par (setOf f)) (D k.val i : Fq)).2) ∧
        ∀ k' ≠ k.val, ∀ i : ℕ, (p.2.val[k']!).val[i]! = (v.val[k']!).val[i]!)) _ _ _ _ (by simp)
      ⟨⟨rfl, nofun, fun _ _ _ => rfl⟩, rfl, nofun, fun _ _ _ => rfl⟩ ?_ ?_
    · rintro i it it' ⟨s, t⟩ hi e ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩
      dsimp only at a1 a2 a3 b1 b2 b3
      have hi : i.val < 256 := hi
      have l1 : k.val < s.val.length := by rw [a1, a.1]; exact hk
      have l2 : k.val < t.val.length := by rw [b1, b.1]; exact hk
      simp only [steer.choose_loop0_loop0.body, e, bind_tc_ok, lift, format_set]
      step with slice_read wd k (hw.1 ▸ hk) as ⟨r, er⟩
      step with Mldsa.read_spec r i hi as ⟨x, ex⟩
      have xv : x.val = D k.val i.val := by rw [ex, er]; exact hw.2 _ hk _ hi
      have xr := hD k.val i.val
      rw [q_eq] at xr
      have c : ((IScalar.hcast UScalarTy.U32 x).val : ℤ) = x.val := by
        rw [IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
      step with Mldsa.decompose_spec (setOf f) (IScalar.hcast UScalarTy.U32 x) (by rw [q_eq]; omega) as ⟨y, z, ed⟩
      rw [show ((IScalar.hcast UScalarTy.U32 x).val : Fq) = (D k.val i.val : Fq) by rw [← xv, ← c, Int.cast_natCast]] at ed
      step as ⟨a2', back, ea, eb⟩
      step as ⟨a3', e3⟩
      step as ⟨a4, back1, ea1, eb1⟩
      step as ⟨a5, e5⟩
      have z' : (IScalar.cast IScalarTy.I64 z).val = z.val := by scalar_tac
      have s' : (back a3').val = s.val.set k.val (s.val[k.val].set i y) := by rw [eb, e3, ea, alloc.vec.Vec.set_val_eq]
      have t' : (back1 a5).val = t.val.set k.val (t.val[k.val].set i (IScalar.cast .I64 z)) := by rw [eb1, e5, ea1, alloc.vec.Vec.set_val_eq]
      refine ⟨_, rfl, by simp [s', a1], fun j hj => ?_, fun k' d j => ?_, by simp [t', b1], fun j hj => ?_, fun k' d j => ?_⟩ <;>
        dsimp only
      · rw [s', row_set _ _ _ _ hi]
        by_cases d : j = i.val
        · rw [if_pos ⟨rfl, d⟩, d, ← ed]
        · rw [if_neg (fun h => d h.2)]; exact a2 j (by omega)
      · rw [s', row_set _ _ _ _ hi, if_neg (fun h => d h.1)]; exact a3 k' d j
      · rw [t', row_set _ _ _ _ hi]
        by_cases d : j = i.val
        · rw [if_pos ⟨rfl, d⟩, d, ← ed]; exact z'
        · rw [if_neg (fun h => d h.2)]; exact b2 j (by omega)
      · rw [t', row_set _ _ _ _ hi, if_neg (fun h => d h.1)]; exact b3 k' d j
    · rintro it it' ⟨s, t⟩ e ⟨⟨a1, a2, a3⟩, b1, b2, b3⟩
      simp only [steer.choose_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, a.next a1 a2 a3, b.next b1 b2 b3⟩
  · rintro it it' ⟨u, v⟩ e a
    simp only [steer.choose_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a⟩

end Refine.Glaze.Steer
