import Refine.GraupelKeygen.Proof.Program.Defs
/-! # The inverse of a matrix by Gauss-Jordan elimination -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.GraupelKeygen.Program.Inverse
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc Finset
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog graupel_keygen
variable {n k r : ℕ} {A B M : ℕ → ℕ → Fp}

/-! ## The elimination on numbers -/
/-- B M = A, A kills no vector but 0, and the first k columns of A are those of the unit matrix. -/
structure Part (n k : ℕ) (M A B : ℕ → ℕ → Fp) : Prop where
  times : ∀ i < n, ∀ j < n, ∑ l ∈ range n, B i l * M l j = A i j
  kills : ∀ x : ℕ → Fp, (∀ i < n, ∑ j ∈ range n, A i j * x j = 0) → ∀ j < n, x j = 0
  unit : ∀ i < n, ∀ j < k, A i j = if i = j then 1 else 0
/-- One step on the rows of C, with the factors of A. -/
def moved (k r : ℕ) (A C : ℕ → ℕ → Fp) (i j : ℕ) : Fp :=
  if i = k then C r j * (A r k)⁻¹ else C (Equiv.swap k r i) j - A (Equiv.swap k r i) k * (C r j * (A r k)⁻¹)
theorem swap_lt {i : ℕ} (hk : k < n) (hr : r < n) (hi : i < n) : Equiv.swap k r i < n := by
  rw [Equiv.swap_apply_def]; split_ifs <;> assumption
theorem Part.pivot (h : Part n k M A B) (hk : k < n) : ∃ r, k ≤ r ∧ r < n ∧ A r k ≠ 0 := by
  by_contra c
  push Not at c
  have := h.kills (fun j => if j < k then -A j k else if j = k then 1 else 0) (fun i hi => ?_) k hk
  · simp at this
  rw [sum_congr rfl (g := fun j => (if j = i ∧ i < k then -A i k else 0) + if j = k then A i k else 0) fun j _ => ?_, sum_add_distrib]
  · by_cases q : i < k
    · simp [q, hi, hk]
    · simp [q, c i (by omega) hi]
  · by_cases q : j < k
    · rw [if_pos q, h.unit i hi j q, if_neg (show j ≠ k by omega)]
      by_cases e : i = j
      · subst e; simp [q]
      · simp [e, Ne.symm e]
    · rw [if_neg q, if_neg (show ¬ (j = i ∧ i < k) by omega)]; split_ifs <;> simp_all
theorem Part.step (h : Part n k M A B) (hk : k ≤ r) (hr : r < n) (ne : A r k ≠ 0) :
    Part n (k + 1) M (moved k r A A) (moved k r A B) := by
  have kn : k < n := by omega
  refine ⟨fun i hi j hj => ?_, fun x hx => h.kills x fun i hi => ?_, fun i hi j hj => ?_⟩
  · unfold moved
    split_ifs
    · rw [← h.times r hr j hj, sum_mul]; exact sum_congr rfl fun _ _ => by ring
    · rw [← h.times r hr j hj, ← h.times _ (swap_lt kn hr hi) j hj, sum_mul, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun _ _ => by ring
  · have row : ∑ j ∈ range n, A r j * x j = 0 := by
      have := hx k kn
      simp only [moved, if_true] at this
      rw [sum_congr rfl (g := fun j => (A r k)⁻¹ * (A r j * x j)) fun _ _ => by ring, ← mul_sum] at this
      exact (mul_eq_zero.1 this).resolve_left (inv_ne_zero ne)
    by_cases e : i = r
    · exact e ▸ row
    have := hx (Equiv.swap k r i) (swap_lt kn hr hi)
    have d : Equiv.swap k r i ≠ k := fun q => e (by rw [← Equiv.swap_apply_self k r i, q, Equiv.swap_apply_left])
    simp only [moved, if_neg d, Equiv.swap_apply_self] at this
    rw [sum_congr rfl (g := fun j => A i j * x j - A i k * (A r k)⁻¹ * (A r j * x j)) fun _ _ => by ring, sum_sub_distrib,
      ← mul_sum, row] at this
    simpa using this
  · unfold moved
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with q | rfl
    · rw [h.unit r hr j q, if_neg (show r ≠ j by omega), h.unit _ (swap_lt kn hr hi) j q, Equiv.swap_apply_def]
      split_ifs <;> first | omega | simp
    · rw [mul_inv_cancel₀ ne]; split_ifs <;> simp

/-! ## The code -/
def Grid (v : List (alloc.vec.Vec U64)) (n : ℕ) (A : ℕ → ℕ → Fp) : Prop := v.length = n ∧ ∀ i < n, Fps v[i]!.val n (A i)
variable {v : List (alloc.vec.Vec U64)}
theorem Grid.congr (h : Grid v n A) (e : ∀ i < n, ∀ j < n, A i j = B i j) : Grid v n B :=
  ⟨h.1, fun i hi => (h.2 i hi).congr (e i hi)⟩
theorem Grid.put (h : Grid v n A) {j : ℕ} (hr : r < n) (hj : j < n) {w : alloc.vec.Vec U64} {a y} (hw : w.val = v[r]!.val.set j a)
    (ha : Word a y) : Grid (v.set r w) n fun i l => if i = r ∧ l = j then y else A i l := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  rw [Pl.bang_set (h.1 ▸ hr)]
  split_ifs with e
  · subst e; rw [hw]; exact ((h.2 i hi).set hj ha).congr fun l _ => by simp [Function.update_apply]
  · exact (h.2 i hi).congr fun l _ => by simp [e]
variable [graupel_keygen.Ext] {s t : Slice (alloc.vec.Vec U64)} {R C : Usize}
/-- Reads entry (R, C), and then runs f. -/
theorem read {β : Type} {f : U64 → Result β} {Q : β → Prop} (h : Grid s.val n A) (hR : R.val < n) (hC : C.val < n)
    (hf : ∀ a, Word a (A R C) → f a ⦃ y => Q y ⦄) : (do
      let v ← Slice.index_usize s R
      alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) v C >>= f) ⦃ y => Q y ⦄ := by
  refine spec_bind (slice_read s (h.1 ▸ hR)) ?_
  rintro _ rfl
  refine spec_bind (vec_read _ ((h.2 _ hR).1 ▸ hC)) ?_
  rintro _ rfl
  exact hf _ ((h.2 _ hR).2 _ hC)
/-- Writes entry (R, C), and goes on with the loop. -/
theorem write {σ : Type} (it : σ) (h : Grid s.val n A) (hR : R.val < n) (hC : C.val < n) {a y} (ha : Word a y) : (do
      let (v, back) ← Slice.index_mut_usize s R
      let (_, back1) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) v C
      ok (ControlFlow.cont (it, back (back1 a)) : ControlFlow _ (Slice (alloc.vec.Vec U64)))) ⦃ z => ∃ s', z = .cont (it, s') ∧
        Grid s'.val n fun i l => if i = R.val ∧ l = C.val then y else A i l ⦄ := by
  refine spec_bind (Slice.index_mut_usize_spec s R (show _ < s.val.length from h.1 ▸ hR)) ?_
  rintro ⟨x, back⟩ ⟨rfl, rfl⟩
  have e : s.val[R.val]! = s.val[R.val]'(h.1 ▸ hR) := getElem!_pos ..
  refine spec_bind (vec_cell _ (by rw [← e, (h.2 _ hR).1]; exact hC)) ?_
  rintro ⟨_, b⟩ ⟨-, hb⟩
  exact spec.ret ⟨_, rfl, by simpa using h.put hR hC (by rw [hb, e]) ha⟩
theorem scale_row_spec (h : Grid s.val n A) (hR : R.val < n) {f y} (hf : Word f y) :
    slots.scale_row s R f ⦃ s' => Grid s'.val n fun i j => if i = R.val then A i j * y else A i j ⦄ := by
  unfold slots.scale_row slots.scale_row_loop
  refine index_loop _ (fun c (x : Slice _) => Grid x.val n fun i j => if i = R.val ∧ j < c then A i j * y else A i j) _ _ _ _
    (by simp) (by simpa using h) (fun j it it' x hj e hx => ?_) fun it it' x e hx => ?_
  · have hj : j.val < n := by simpa [h.1] using hj
    simp only [slots.scale_row_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine read hx hR hj fun a ha => spec_bind (fp_mul ha hf) fun b hb => spec_mono (write _ hx hR hj hb) ?_
    rintro _ ⟨s', rfl, g⟩
    exact ⟨s', rfl, g.congr fun i _ l _ => by split_ifs <;> first | rfl | omega | simp_all⟩
  · simp only [slots.scale_row_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, hx.congr fun i _ l hl => by simp [h.1, hl]⟩
theorem take_row_spec (h : Grid s.val n A) (hR : R.val < n) (hC : C.val < n) (_ne : R.val ≠ C.val) {f y} (hf : Word f y) :
    slots.take_row s R f C ⦃ s' => Grid s'.val n fun i j => if i = R.val then A i j - y * A C j else A i j ⦄ := by
  unfold slots.take_row slots.take_row_loop
  refine index_loop _ (fun c (x : Slice _) => Grid x.val n fun i j => if i = R.val ∧ j < c then A i j - y * A C j else A i j) _ _ _ _
    (by simp) (by simpa using h) (fun j it it' x hj e hx => ?_) fun it it' x e hx => ?_
  · have hj : j.val < n := by simpa [h.1] using hj
    simp only [slots.take_row_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine read hx hR hj fun a ha => read hx hC hj fun b hb => spec_bind (fp_mul hf hb) fun c hc =>
      spec_bind (fp_sub ha hc) fun d hd => spec_mono (write _ hx hR hj hd) ?_
    rintro _ ⟨s', rfl, g⟩
    exact ⟨s', rfl, g.congr fun i _ l _ => by split_ifs <;> first | rfl | omega | simp_all⟩
  · simp only [slots.take_row_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, hx.congr fun i _ l hl => by simp [h.1, hl]⟩
theorem clear_spec (ha : Grid s.val n A) (hb : Grid t.val n B) (hC : C.val < n) :
    slots.clear s t C ⦃ y => Grid y.1.val n (fun i j => if i = C.val then A i j else A i j - A i C * A C j) ∧
      Grid y.2.val n fun i j => if i = C.val then B i j else B i j - A i C * B C j ⦄ := by
  unfold slots.clear slots.clear_loop
  refine index_loop _ (fun c (x : Slice _ × Slice _) =>
      Grid x.1.val n (fun i j => if i ≠ C.val ∧ i < c then A i j - A i C * A C j else A i j) ∧
      Grid x.2.val n fun i j => if i ≠ C.val ∧ i < c then B i j - A i C * B C j else B i j) _ _ _ _
    (by simp) ⟨by simpa using ha, by simpa using hb⟩ ?_ ?_
  · rintro i it it' ⟨x, z⟩ hi e ⟨hx, hz⟩
    have hi : i.val < n := by simpa [ha.1] using hi
    simp only [slots.clear_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine read hx hi hC fun f hf => ?_
    simp only [lt_self_iff_false, and_false, if_false] at hf
    split
    · have ne : i.val ≠ C.val := by scalar_tac
      refine spec_bind (take_row_spec hx hi hC ne hf) fun x' h1 => spec_bind (take_row_spec hz hi hC ne hf) fun z' h2 =>
        spec.ret ⟨(x', z'), rfl, h1.congr fun a _ l _ => ?_, h2.congr fun a _ l _ => ?_⟩ <;>
        split_ifs <;> first | rfl | omega | simp_all
    · have q : i.val = C.val := by scalar_tac
      refine spec.ret ⟨(x, z), rfl, hx.congr fun a _ l _ => ?_, hz.congr fun a _ l _ => ?_⟩ <;>
        split_ifs <;> first | rfl | omega
  · rintro it it' ⟨x, z⟩ e ⟨hx, hz⟩
    simp only [slots.clear_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec.ret ⟨_, rfl, hx.congr fun i hi l _ => ?_, hz.congr fun i hi l _ => ?_⟩ <;> simp [ha.1, hi]
theorem pivot_spec (h : Grid s.val n A) (hn : n ≤ 119) (hC : C.val < n) {r₀ : ℕ} (lo : C.val ≤ r₀) (hi : r₀ < n) (ne : A r₀ C ≠ 0) :
    slots.pivot s C ⦃ r => C.val ≤ r.val ∧ r.val < n ∧ A r C ≠ 0 ⦄ := by
  unfold slots.pivot slots.pivot_loop
  refine loop.spec_decr_nat (fun r => n - r.val) (fun r => C.val ≤ r.val ∧ r.val ≤ r₀) _ _ _ (fun r ⟨h1, h2⟩ => ?_) ⟨le_rfl, lo⟩
  have lt : r < s.len := by have := h.1; scalar_tac
  simp only [slots.pivot_loop.body, if_pos lt]
  refine read h (by omega) hC fun f hf => ?_
  have b : moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq f moulin_core.field.Fp.ZERO ⦃ b => b = true ↔ A r C = 0 ⦄ := by
    unfold moulin_core.field.Fp.Insts.CoreCmpPartialEqFp.eq moulin_core.field.Fp.ZERO
    refine spec.ret ?_
    rw [decide_eq_true_eq, ← ZMod.val_eq_zero, ← show f.val = _ from hf]
    exact ⟨fun e => by rw [e]; rfl, fun e => UScalar.eq_of_val_eq e⟩
  refine spec_bind b fun b hb => ?_
  split
  · have z := hb.1 ‹_›
    have : r.val ≠ r₀ := fun e => ne (e ▸ z)
    refine spec_bind (Pl.add_is (n := r.val + 1) rfl (by omega)) fun r' e => spec.ret ?_
    dsimp only; omega
  · exact spec.ret ⟨h1, by omega, fun z => ‹¬ _› (hb.2 z)⟩
theorem swap_rows (h : Grid s.val n A) (hC : C.val < n) (hR : R.val < n) :
    core.slice.Slice.swap s C R ⦃ s' => Grid s'.val n fun i => A (Equiv.swap C.val R.val i) ⦄ := by
  refine spec_mono (core.slice.Slice.swap_spec s C R (show _ < s.val.length from h.1 ▸ hC) (show _ < s.val.length from h.1 ▸ hR))
    fun s' ⟨l, a, b, c⟩ => ⟨l.trans h.1, fun i hi => ?_⟩
  beta_reduce
  rw [Equiv.swap_apply_def]
  split_ifs with e e'
  · subst e; rw [a]; exact h.2 _ hR
  · subst e'; rw [b]; exact h.2 _ hC
  · rw [c i e e']; exact h.2 i hi
theorem inv_word {a : U64} {x : Fp} (ha : Word a x) : moulin_core.field.Fp.inv a ⦃ r => Word r x⁻¹ ⦄ := by
  have p : moulin_core.field.P ⦃ i => i.val = Moulin.P ⦄ := by
    have q : moulin_core.field.Q.val = 8380417 := by unfold moulin_core.field.Q; rfl
    unfold moulin_core.field.P
    step*
  unfold moulin_core.field.Fp.inv
  refine spec_bind p fun i hi => spec_bind (U64.sub_spec (by rw [hi]; decide)) fun e he => spec_mono (fp_pow ha e) fun r hr => ?_
  have : x ^ e.val = x⁻¹ := by
    rw [he.1, hi]
    by_cases z : x = 0
    · rw [z, inv_zero]; exact zero_pow (by decide)
    · exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ]; exact ZMod.pow_card_sub_one_eq_one z)
  exact this ▸ hr
end Inverse
open Aeneas Aeneas.Std Aeneas.Std.WP Result _root_.Moulin Rust moulin_mpc Finset Refine.MoulinUnaided Refine.MoulinUnaided.Prog graupel_keygen Inverse
theorem inverse_spec [graupel_keygen.Ext] {n : ℕ} {M : Matrix (Fin n) (Fin n) Fp} (hn : n ≤ 119) (hM : IsUnit M.det)
    {a : alloc.vec.Vec (alloc.vec.Vec U64)} (h : Mat a.val M) : slots.inverse a ⦃ b => Mat b.val M⁻¹ ⦄ := by
  have sums (f : ℕ → Fp) : ∑ l ∈ range n, f l = ∑ l : Fin n, f l := (Fin.sum_univ_eq_sum_range f n).symm
  have at' (N : Matrix (Fin n) (Fin n) Fp) (i j : Fin n) : entry N i j = N i j := dif_pos ⟨i.2, j.2⟩
  have len : a.len.val = n := by simpa using h.1
  unfold slots.inverse
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v ⟨hv, _⟩ => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (Prog.clone_vec _ v fun _ => rfl)) fun b ⟨hb, _⟩ => ?_
  unfold slots.inverse_loop0 slots.inverse_loop1
  refine spec_bind (index_loop _ (fun c (x : alloc.vec.Vec _) => Grid x.val n fun i j => if i = j ∧ i < c then 1 else 0)
    (fun x => Grid x.val n fun i j => if i = j then 1 else 0) _ _ _ (by simp) ⟨by simp [hb, len], fun i hi => ?_⟩
    (fun i it it' x hi e hx => ?_) fun it it' x e hx => ?_) fun b hb => ?_
  · rw [hb, len, getElem!_pos _ _ (by simpa using hi), List.getElem_replicate, hv, len]
    exact ⟨by simp, fun j hj => by rw [getElem!_pos _ _ (by simpa using hj), List.getElem_replicate]; simpa using fp_zero⟩
  · have hi : i.val < n := len ▸ hi
    simp only [slots.inverse_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (vec_cell x (hx.1 ▸ hi)) ?_
    rintro ⟨_, back⟩ ⟨rfl, h1⟩
    refine spec_bind (vec_cell _ ((hx.2 _ hi).1 ▸ hi)) ?_
    rintro ⟨_, back'⟩ ⟨-, h2⟩
    refine spec.ret ⟨_, rfl, ?_⟩
    rw [h1]
    exact (hx.put hi hi (h2 _) fp_one).congr fun a _ l _ => by split_ifs <;> first | rfl | omega
  · simp only [slots.inverse_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, hx.congr fun i hi l _ => by simp [len, hi]⟩
  refine index_loop _ (fun k (x : alloc.vec.Vec _ × alloc.vec.Vec _) => ∃ A B, Grid x.1.val n A ∧ Grid x.2.val n B ∧
    Part n k (entry M) A B) _ _ _ _ (by simp) ⟨entry M, _, h, hb, fun i hi j _ => by simp [hi], fun x hx j hj => ?_, nofun⟩ ?_ ?_
  · have z : M.mulVec (fun l : Fin n => x l) = 0 := funext fun i => by
      have := hx i i.2; rw [sums] at this; simp only [at'] at this; exact this
    exact congrFun (Matrix.eq_zero_of_mulVec_eq_zero hM.ne_zero z) ⟨j, hj⟩
  · rintro k it it' ⟨x, z⟩ hk e ⟨A, B, hx, hz, P⟩
    have hk : k.val < n := len ▸ hk
    obtain ⟨r₀, lo, hi, ne⟩ := P.pivot hk
    simp only [slots.inverse_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, alloc.vec.Vec.deref_mut, Std.lift]
    refine spec_bind (pivot_spec (s := x.deref) (by simpa using hx) hn hk lo hi ne) fun r ⟨r1, r2, r3⟩ => ?_
    refine spec_bind (Pl.assert_ok (show r < a.len by scalar_tac)) fun _ _ => ?_
    refine spec_bind (swap_rows (s := x.slice) hx hk r2) fun x1 g1 => spec_bind (swap_rows (s := z.slice) hz hk r2) fun z1 g2 => ?_
    refine spec_bind (vec_read (⟨x1⟩ : alloc.vec.Vec _) (show _ < x1.val.length from g1.1 ▸ hk)) ?_
    rintro _ rfl
    refine spec_bind (vec_read _ (show _ < x1.val[k.val]!.val.length from (g1.2 _ hk).1 ▸ hk)) ?_
    rintro _ rfl
    have w := (g1.2 _ hk).2 _ hk
    simp only [Equiv.swap_apply_left] at w
    refine spec_bind (inv_word w) fun f hf => spec_bind (scale_row_spec g1 hk hf) fun x2 g3 =>
      spec_bind (scale_row_spec g2 hk hf) fun z2 g4 => spec_bind (clear_spec g3 g4 hk) ?_
    rintro ⟨x3, z3⟩ ⟨g5, g6⟩
    refine spec.ret ⟨(⟨x3⟩, ⟨z3⟩), rfl, _, _, g5.congr fun i _ j _ => ?_, g6.congr fun i _ j _ => ?_, P.step r1 r2 r3⟩ <;>
      by_cases q : i = k.val <;> simp [moved, q]
  · rintro it it' ⟨x, z⟩ e ⟨A, B, -, hz, P⟩
    simp only [slots.inverse_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    have inv : M⁻¹ = Matrix.of fun i j : Fin n => B i j := Matrix.inv_eq_left_inv (by
      ext i j
      have := P.times i i.2 j j.2
      rw [sums, P.unit i i.2 j (len ▸ j.2)] at this
      simpa only [at', Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fin.ext_iff] using this)
    exact spec.ret ⟨_, rfl, hz.1, fun i hi => (hz.2 i hi).congr fun j hj => by rw [inv, entry, dif_pos ⟨hi, hj⟩]; rfl⟩
end Refine.GraupelKeygen.Program
