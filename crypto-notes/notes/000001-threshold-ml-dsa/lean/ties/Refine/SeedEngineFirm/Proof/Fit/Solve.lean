import Refine.SeedEngineFirm.Proof.Fit.Welch
import Refine.SeedEngineFirm.Proof.Loops
import Refine.SeedEngine.Proof.Plan.Calls
/-! # Elimination over the field of one value -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Fit
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof

theorem words_eq {N : Usize} (a b : Array U64 N) : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU64 a b = ok (decide (a = b)) := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU64 a.to_slice b.to_slice
    fun x y => by simp)
  have : a.to_slice = b.to_slice ↔ a = b := by
    rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  rw [← Bool.eq_iff_iff.2 ((h.trans this).trans decide_eq_true_iff.symm)]
  simpa [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq] using e
theorem words_ne {N : Usize} (a b : Array U64 N) : core.array.equality.PartialEqArray.ne core.cmp.PartialEqU64 a b = ok (decide (a ≠ b)) := by
  simp [core.array.equality.PartialEqArray.ne, words_eq]
theorem slice_at {T : Type} [Inhabited T] (a : Slice T) (i : Usize) (h : i.val < a.val.length) : Slice.index_usize a i = ok a.val[i.val]! := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (Slice.index_usize_spec a i h)
  rw [e, getElem!_pos a.val _ h]
theorem vec_at {T : Type} [Inhabited T] (a : alloc.vec.Vec T) (i : Usize) (h : i.val < a.val.length) :
    a.index_usize i = ok a.val[i.val]! := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (alloc.vec.Vec.index_usize_spec a i h)
  rw [e, getElem!_pos a.val _ h]
theorem slice_put {T : Type} (a : Slice T) (i : Usize) (x : T) (h : i.val < a.val.length) : Slice.update a i x = ok (a.set i x) := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (Slice.update_spec a i x h)
  exact e

/-- The calls on elements compute in the field A. -/
structure Laws (fd : firm.fit.Field) (A : Type) [_root_.Field A] where
  Is : k.K → A → Prop
  zero : Is k.K.ZERO 0
  one : Is k.K.ONE 1
  sub : ∀ {a b x y}, Is a x → Is b y → firm.fit.Field.sub fd a b ⦃ r => Is r (x - y) ⦄
  mul : ∀ {a b x y}, Is a x → Is b y → firm.fit.Field.mul fd a b ⦃ r => Is r (x * y) ⦄
  inverse : ∀ {a x}, Is a x → firm.fit.Field.inverse fd a ⦃ r => Is r x⁻¹ ⦄
  null : ∀ {a x}, Is a x → (a = Array.repeat 4#usize 0#u64 ↔ x = 0)
variable {fd : firm.fit.Field} {A : Type} [_root_.Field A] (L : Laws fd A)

/-- A row of n elements, and h such rows. -/
def Row (v : List k.K) (n : ℕ) (u : ℕ → A) : Prop := v.length = n ∧ ∀ i < n, L.Is v[i]! (u i)
def Rows (v : List (alloc.vec.Vec k.K)) (h n : ℕ) (M : ℕ → ℕ → A) : Prop := v.length = h ∧ ∀ j < h, Row L (v[j]!).val n (M j)
variable {L} {n h : ℕ} {u w : ℕ → A} {M : ℕ → ℕ → A}
theorem Row.congr {v} (r : Row L v n u) (e : ∀ i < n, u i = w i) : Row L v n w := ⟨r.1, fun i hi => e i hi ▸ r.2 i hi⟩
theorem Row.push {v a x} (r : Row L v n u) (ha : L.Is a x) (e : w n = x) (e' : ∀ i < n, u i = w i) : Row L (v ++ [a]) (n + 1) w :=
  ⟨by simp [r.1], fun i hi => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
    · simpa [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (r.1 ▸ c), ← e' i c] using r.2 i c
    · rw [e]; simpa [List.getElem!_eq_getElem?_getD, ← r.1] using ha⟩
/-- A row after a loop that has set the places from a to b. -/
theorem Row.after {v r : List k.K} {a b : ℕ} (hv : Row L v n u) (hl : r.length = v.length) (h1 : ∀ j, a ≤ j → j < b → L.Is r[j]! (w j))
    (h2 : ∀ j, j < a ∨ b ≤ j → r[j]! = v[j]!) : Row L r n fun j => if a ≤ j ∧ j < b then w j else u j :=
  ⟨hl.trans hv.1, fun j hj => by
    dsimp only
    split
    · exact h1 j ‹_ ∧ _›.1 ‹_ ∧ _›.2
    · rw [h2 j (by omega)]; exact hv.2 j hj⟩

theorem scale_spec (row : Slice k.K) {c y} (a b : Usize) (hr : Row L row.val n u) (hc : L.Is c y) (hab : a.val ≤ b.val) (hb : b.val ≤ n) :
    firm.fit.scale fd row c a b ⦃ r => Row L r.val n fun j => if a.val ≤ j ∧ j < b.val then u j * y else u j ⦄ := by
  unfold firm.fit.scale firm.fit.scale_loop
  refine spec_mono (set_loop (·.val) _ (fun j v => L.Is v (u j * y)) (fun _ => True) a b row hab (hr.1 ▸ hb) trivial ?_ ?_)
    fun r h => hr.after h.1 h.2.2.1 h.2.2.2
  · intro i it it' x _ hi e hl _ hx
    have li : i.val < x.val.length := by have := hr.1; omega
    simp only [firm.fit.scale_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at x i li, hx]
    step with L.mul (hr.2 i.val (by omega)) hc as ⟨v, hv⟩
    simp only [slice_put x i v li, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, v, rfl, Slice.set_val_eq .., hv⟩
  · intro it it' x e
    simp [firm.fit.scale_loop.body, e]
theorem less_times_spec (row lead : Slice k.K) {c y} (a b : Usize) (hr : Row L row.val n u) (hw : Row L lead.val n w) (hc : L.Is c y)
    (hab : a.val ≤ b.val) (hb : b.val ≤ n) :
    firm.fit.less_times fd row lead c a b ⦃ r => Row L r.val n fun j => if a.val ≤ j ∧ j < b.val then u j - y * w j else u j ⦄ := by
  unfold firm.fit.less_times firm.fit.less_times_loop
  refine spec_mono (set_loop (·.val) _ (fun j v => L.Is v (u j - y * w j)) (fun _ => True) a b row hab (hr.1 ▸ hb) trivial ?_ ?_)
    fun r h => hr.after h.1 h.2.2.1 h.2.2.2
  · intro i it it' x _ hi e hl _ hx
    have li : i.val < x.val.length := by have := hr.1; omega
    simp only [firm.fit.less_times_loop.body, e, bind_tc_ok, uncurry_apply_pair, slice_at x i li, slice_at lead i (by have := hw.1; omega), hx]
    step with L.mul hc (hw.2 i.val (by omega)) as ⟨p, hp⟩
    step with L.sub (hr.2 i.val (by omega)) hp as ⟨v, hv⟩
    simp only [slice_put x i v li, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, v, rfl, Slice.set_val_eq .., hv⟩
  · intro it it' x e
    simp [firm.fit.less_times_loop.body, e]
theorem subtract_spec (row lead : Slice k.K) (leads : Bool) (a b : Usize) (hr : Row L row.val n u) (hw : Row L lead.val n w)
    (hab : a.val < b.val) (hb : b.val = n) : firm.fit.subtract fd row lead leads a b ⦃ r =>
      Row L r.val n fun j => if leads = false ∧ a.val ≤ j then u j - u a.val * w j else u j ⦄ := by
  unfold firm.fit.subtract
  simp only [slice_at row a (by have := hr.1; omega), bind_tc_ok]
  split
  · exact spec_mono (less_times_spec row lead a a hr hw (hr.2 _ (by omega)) le_rfl (by omega)) fun r h =>
      h.congr fun i _ => by rw [if_neg (by omega), if_neg (by simp [*])]
  · exact spec_mono (less_times_spec row lead a b hr hw (hr.2 _ (by omega)) hab.le hb.le) fun r h =>
      h.congr fun i hi => if_congr (by simp [*]) rfl rfl
theorem clear_spec (rows : Slice (alloc.vec.Vec k.K)) (lead : Slice k.K) (next a b : Usize) (hr : Rows L rows.val h n M) (hw : Row L lead.val n w)
    (hab : a.val < b.val) (hb : b.val = n) : firm.fit.clear fd rows lead next a b ⦃ r =>
      Rows L r.val h n fun i j => if i ≠ next.val ∧ a.val ≤ j then M i j - M i a.val * w j else M i j ⦄ := by
  unfold firm.fit.clear firm.fit.clear_loop
  refine spec_mono (set_loop (·.val) _ (fun i v => Row L v.val n fun j => if i ≠ next.val ∧ a.val ≤ j then M i j - M i a.val * w j else M i j)
    (fun _ => True) _ _ rows (by simp) (by simp) trivial ?_ ?_) fun r k => ⟨k.1.trans hr.1, fun j hj => k.2.2.1 j (by simp) (by simpa [hr.1] using hj)⟩
  · intro i it it' x _ hi e hl _ hx
    have hi : i.val < h := by simpa [hr.1] using hi
    have li : i.val < x.val.length := by have := hr.1; omega
    simp only [firm.fit.clear_loop.body, e, bind_tc_ok]
    step as ⟨v, back, hv, hback⟩
    simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
    step with subtract_spec v.slice lead (decide (i = next)) a b (u := M i.val)
      (by rw [hv, ← getElem!_pos x.val _ li, hx]; exact hr.2 _ hi) hw hab hb as ⟨s, hs⟩
    exact ⟨_, ⟨s⟩, rfl, by rw [hback, Slice.set_val_eq], hs.congr fun j _ => if_congr (by simp [UScalar.eq_equiv]) rfl rfl⟩
  · intro it it' x e
    simp [firm.fit.clear_loop.body, e]
theorem eliminate_spec (rows : Slice (alloc.vec.Vec k.K)) (next r c width : Usize) (hr : Rows L rows.val h (width.val + 1) M)
    (h1 : next.val ≤ r.val) (h2 : r.val < h) (hc : c.val < width.val) (hz : ∀ j, next.val ≤ j → j < h → ∀ i < c.val, M j i = 0) :
    firm.fit.eliminate fd rows (next, r) c width ⦃ x => Rows L x.val h (width.val + 1) fun j i =>
      if j = next.val then M r.val i * (M r.val c.val)⁻¹ else
        M (if j = r.val then next.val else j) i - M (if j = r.val then next.val else j) c.val * (M r.val i * (M r.val c.val)⁻¹) ⦄ := by
  unfold firm.fit.eliminate
  have hl := hr.1
  have hm : width.val + 1 ≤ Usize.max := by rw [← (hr.2 _ h2).1]; exact (rows.val[r.val]!).property
  dsimp only
  step with core.slice.Slice.swap_spec rows next r (by simp; omega) (by simp; omega) as ⟨s, s0, s1, s2, s3⟩
  have s0 : s.val.length = h := s0.trans hl
  have top := hr.2 _ h2
  simp only [slice_at s next (by omega), s1, vec_at _ c (by rw [top.1]; omega), bind_tc_ok]
  step with L.inverse (top.2 c.val (by omega)) as ⟨v, hv⟩
  step as ⟨v1, back, hv1, hback⟩
  simp only [Std.lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  step as ⟨i, hi⟩
  step with scale_spec v1.slice c i (u := M r.val) (by rw [hv1, ← getElem!_pos s.val _ (by omega), s1]; exact top) hv (by omega) hi.le as ⟨t, ht⟩
  have ht := ht.congr (w := fun i => M r.val i * (M r.val c.val)⁻¹) fun j hj => by
    split
    · rfl
    · rw [hz _ h1 h2 j (by omega), zero_mul]
  have at1 : (back ⟨t⟩).val[next.val]! = ⟨t⟩ := by
    rw [hback, Slice.set_val_eq, getElem!_pos _ _ (by simp; omega), List.getElem_set_self]
  simp only [slice_at (back ⟨t⟩) next (by rw [hback, Slice.set_val_eq, List.length_set]; omega), at1,
    vecClone_eq k.K.Insts.CoreCloneClone (fun _ => rfl), bind_tc_ok]
  step as ⟨i1, hi1⟩
  refine spec_mono (clear_spec (back ⟨t⟩) _ next c i1 (h := h)
    (M := fun j => if j = next.val then fun i => M r.val i * (M r.val c.val)⁻¹ else M (if j = r.val then next.val else j))
    ⟨by rw [hback, Slice.set_val_eq, List.length_set, s0], fun j hj => ?_⟩ (by simpa using ht) (by omega) hi1) fun x hx =>
    ⟨hx.1, fun j hj => (hx.2 j hj).congr fun i _ => ?_⟩
  · dsimp only
    by_cases e : j = next.val
    · rw [if_pos e, e, at1]; exact ht
    · rw [if_neg e, hback, Slice.set_val_eq, show (s.val.set next.val ⟨t⟩)[j]! = s.val[j]! by simp [List.getElem!_eq_getElem?_getD, Ne.symm e]]
      split
      · subst j; rw [s2]; exact hr.2 _ (by omega)
      · rw [s3 j e ‹_›]; exact hr.2 _ hj
  · by_cases e : j = next.val
    · simp [e]
    · simp only [ne_eq, e, if_false, not_false_eq_true, true_and]
      split
      · rfl
      · rw [hz _ h1 h2 i (by omega)]; simp
theorem pivot_spec (rows : Slice (alloc.vec.Vec k.K)) (r c : Usize) (hr : Rows L rows.val h n M) (h1 : r.val ≤ h) (hc : c.val < n) :
    firm.fit.pivot rows r c ⦃ p => r.val ≤ p.val ∧ p.val ≤ h ∧ (∀ j, r.val ≤ j → j < p.val → M j c.val = 0) ∧ (p.val < h → M p.val c.val ≠ 0) ⦄ := by
  unfold firm.fit.pivot firm.fit.pivot_loop
  have hl := hr.1
  have hm : h ≤ Usize.max := hl ▸ rows.property
  refine loop.spec_decr_nat (fun p => h - p.val) (fun p => r.val ≤ p.val ∧ p.val ≤ h ∧ ∀ j, r.val ≤ j → j < p.val → M j c.val = 0) _ _ _ ?_
    ⟨le_rfl, h1, fun j a b => by omega⟩
  rintro p ⟨k1, k2, k3⟩
  unfold firm.fit.pivot_loop.body firm.fit.zero_at
  by_cases e : p.val < h
  · have row := hr.2 _ e
    have z := L.null (row.2 _ hc)
    simp only [if_pos (show p < rows.len by scalar_tac), slice_at rows p (by omega), alloc.vec.Vec.index_slice_index, vec_at _ c (by rw [row.1]; omega), words_eq, bind_tc_ok, z]
    by_cases e0 : M p.val c.val = 0
    · simp only [e0, decide_true, if_true]
      step as ⟨q, hq⟩
      refine ⟨by omega, by omega, fun j a b => ?_, by omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 (hq ▸ b) with b | rfl
      exacts [k3 j a b, e0]
    · simp only [e0, decide_false, Bool.false_eq_true, if_false]
      exact (spec_ok _).2 ⟨k1, k2, k3, fun _ => e0⟩
  · simp only [if_neg (show ¬ p < rows.len by scalar_tac), bind_tc_ok, Bool.false_eq_true, if_false]
    exact (spec_ok _).2 ⟨k1, k2, k3, fun c => absurd c e⟩
theorem echelon_spec (rows : Slice (alloc.vec.Vec k.K)) (width : Usize) (hr : Rows L rows.val h (width.val + 1) M) :
    firm.fit.echelon fd rows width ⦃ p x => ∃ M', Rows L x.val h (width.val + 1) M' ∧ Echelon width.val h width.val M M' (nats p.val) ⦄ := by
  unfold firm.fit.echelon firm.fit.echelon_loop
  have hm : h ≤ Usize.max := hr.1 ▸ rows.property
  refine index_loop _ (fun c (s : Slice (alloc.vec.Vec k.K) × alloc.vec.Vec Usize × Usize) => s.2.2.val = s.2.1.val.length ∧
    ∃ M', Rows L s.1.val h (width.val + 1) M' ∧ Echelon width.val h c M M' (nats s.2.1.val)) _ _ _ _ (by simp) ⟨rfl, M, hr, .start⟩ ?_ ?_
  · rintro c it it' ⟨x, p, next⟩ hc e ⟨k1, M', k2, k3⟩
    dsimp only at k1 k2 k3
    have lp : (nats p.val).length = next.val := by rw [nats_length, k1]
    have le := k3.le
    simp only [firm.fit.echelon_loop.body, e, bind_tc_ok]
    step with pivot_spec x next c k2 (by omega) (by omega) as ⟨r, r1, r2, r3, r4⟩
    have lx := k2.1
    split
    · have hr' : r.val < h := by scalar_tac
      step with eliminate_spec x next r c width k2 r1 hr' hc (fun j a b => k3.zero j (by omega) b) as ⟨y, hy⟩
      step as ⟨p1, hp1⟩
      step as ⟨n1, hn1⟩
      refine ⟨_, rfl, by simp [hp1, hn1, k1], _, hy, ?_⟩
      rw [hp1, nats_append]
      exact k3.step hc (by omega) hr' (r4 hr') fun j _ i _ => by rw [lp]
    · exact (spec_ok _).2 ⟨_, rfl, k1, M', k2, k3.skip fun j a b => r3 j (by omega) (by scalar_tac)⟩
  · rintro it it' ⟨x, p, next⟩ e ⟨-, k⟩
    simp only [firm.fit.echelon_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, k⟩
/-- solve gives a solution of each system that has one. -/
theorem solve_spec (rows : Slice (alloc.vec.Vec k.K)) (hr : Rows L rows.val h (n + 1) M) (h0 : 0 < h) :
    firm.fit.solve fd rows ⦃ s _ => ∃ z, Row L s.val n z ∧ ((∃ z0, Solves n h M z0) → Solves n h M z) ⦄ := by
  unfold firm.fit.solve
  simp only [slice_at rows 0#usize (by simpa [hr.1] using h0), bind_tc_ok]
  have l0 := (hr.2 0 h0).1
  step as ⟨width, hw⟩
  obtain rfl : n = width.val := by simp at hw l0; omega
  step with echelon_spec rows width hr as ⟨p, x, M', k1, k2⟩
  step with fromElem_spec k.K.Insts.CoreCloneClone k.K.ZERO rfl width as ⟨out, ho⟩
  have lp := nats_length p.val
  have main : firm.fit.solve_loop ⟨0#usize, p.len⟩ x width p out ⦃ s => ∃ z, Row L s.val width.val z ∧
      (∀ r (hr : r < (nats p.val).length), z (nats p.val)[r] = M' r width.val) ∧ ∀ i, i ∉ nats p.val → z i = 0 ⦄ := by
    unfold firm.fit.solve_loop
    refine index_loop _ (fun c (s : alloc.vec.Vec k.K) => ∃ z, Row L s.val width.val z ∧
      (∀ r (hr : r < (nats p.val).length), r < c → z (nats p.val)[r] = M' r width.val) ∧ ∀ i, i ∉ nats p.val → z i = 0) _ _ _ _ (by simp)
      ⟨fun _ => 0, ⟨by simp [ho], fun i hi => by simpa [ho, hi] using L.zero⟩, by simp, by simp⟩ ?_ ?_
    · rintro i it it' s hi e ⟨z, z1, z2, z3⟩
      have hi : i.val < (nats p.val).length := by simpa using hi
      have le := k2.le
      have row := k1.2 i.val (by omega)
      have ep : (p.val[i.val]!).val = (nats p.val)[i.val] := by rw [getElem!_pos p.val _ (by omega)]; simp [nats]
      have lt := k2.lt _ (List.getElem_mem hi)
      simp only [firm.fit.solve_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, slice_at x i (by have := k1.1; omega), vec_at _ width (by rw [row.1]; omega),
        vec_at p i (lp ▸ hi)]
      step with alloc.vec.Vec.index_mut_usize_spec s p.val[i.val]! (by have := z1.1; simp only [alloc.vec.Vec.length]; omega) as ⟨a, back, _, hback⟩
      refine ⟨_, rfl, Function.update z (nats p.val)[i.val] (M' i.val width.val), ⟨by simp [hback, z1.1], fun j hj => ?_⟩, fun r hr c => ?_,
        fun j hj => by rw [Function.update_of_ne fun c : j = _ => hj (c ▸ List.getElem_mem hi), z3 j hj]⟩
      · rw [hback, alloc.vec.Vec.set_val_eq, ep]
        by_cases c : j = (nats p.val)[i.val]
        · rw [← c, Function.update_self, getElem!_pos _ _ (by simp [z1.1, hj]), List.getElem_set_self]
          exact row.2 _ (by omega)
        · simpa [Function.update_of_ne c, List.getElem!_eq_getElem?_getD, Ne.symm c] using z1.2 j hj
      · by_cases c' : r = i.val
        · subst c'; exact Function.update_self ..
        · rw [Function.update_of_ne fun e => c' (k2.inj hr hi e), z2 r hr (by omega)]
    · rintro it it' s e ⟨z, z1, z2, z3⟩
      simp only [firm.fit.solve_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, z, z1, fun r hr => z2 r hr (by simpa using hr), z3⟩
  step with main as ⟨z, s, z1, z2, z3⟩
  exact ⟨z, z1, fun z0 h => k2.solves h z2 fun i _ => z3 i⟩

end Refine.SeedEngineFirm.Proof.Fit
