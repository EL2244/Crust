import Refine.Gyre.Proof.DecodeMath
/-! # poly.rs: elimination on a flat system of linear equations -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common gyre Rust Finset

/-- The words hold `m` rows of `w` values, row after row. -/
def Grid (l : List U32) (m w : ℕ) (A : ℕ → ℕ → Fq) : Prop := l.length = m * w ∧ ∀ i < m, ∀ k < w, Is l[i * w + k]! (A i k)
variable {l : List U32} {m w i k : ℕ} {A B : ℕ → ℕ → Fq}
theorem cell_lt (hi : i < m) (hk : k < w) : i * w + k < m * w := by
  have := Nat.mul_le_mul_right w (show i + 1 ≤ m from hi); rw [Nat.succ_mul] at this; omega
theorem cell_inj {a b : ℕ} (hk : k < w) (hb : b < w) (h : i * w + k = a * w + b) : i = a ∧ k = b := by
  have e := congrArg (· % w) h
  simp only [Nat.mul_add_mod_of_lt hk, Nat.mul_add_mod_of_lt hb] at e
  subst e
  exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) (Nat.add_right_cancel h), rfl⟩
theorem Grid.congr (h : Grid l m w A) (e : ∀ i < m, ∀ k < w, A i k = B i k) : Grid l m w B :=
  ⟨h.1, fun i hi k hk => e i hi k hk ▸ h.2 i hi k hk⟩
theorem Grid.set (h : Grid l m w A) (hi : i < m) (hk : k < w) {x : U32} {v : Fq} (hx : Is x v) :
    Grid (l.set (i * w + k) x) m w fun a b => if a = i ∧ b = k then v else A a b := by
  refine ⟨by simp [h.1], fun a ha b hb => ?_⟩
  dsimp only
  split
  · rename_i c
    rwa [c.1, c.2, getElem!_pos _ _ (by simpa [h.1] using cell_lt hi hk), List.getElem_set_self]
  · rename_i c
    have := h.2 a ha b hb
    rwa [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (fun e => c (by have := cell_inj hk hb e; omega)),
      ← List.getElem!_eq_getElem?_getD]
theorem Grid.read {s : alloc.vec.Vec U32} (h : Grid s.val m w A) (hi : i < m) (hk : k < w) {j : Usize} (e : j.val = i * w + k) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U32) s j ⦃ x => Is x (A i k) ⦄ := by
  have := cell_lt hi hk; have := h.1
  step as ⟨x, hx⟩
  have := h.2 i hi k hk
  rwa [hx, ← getElem!_pos s.val j.val (by omega), e]
theorem Grid.write {s : alloc.vec.Vec U32} (h : Grid s.val m w A) (hi : i < m) (hk : k < w) {j : Usize} (e : j.val = i * w + k)
    {x : U32} {v : Fq} (hx : Is x v) : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice U32) s j ⦃ r =>
      Grid (r.2 x).val m w fun a b => if a = i ∧ b = k then v else A a b ⦄ := by
  have := cell_lt hi hk; have := h.1
  step as ⟨r, _, eb⟩
  rw [eb]
  show Grid (s.set j x).val _ _ _
  rw [alloc.vec.Vec.set_val_eq, e]
  exact h.set hi hk hx
/-- The place of a cell, as the code computes it. -/
theorem cell_at {β : Type} {P : β → Prop} (r w c : Usize) {g : Usize → Result β} (hr : r.val < m) (hc : c.val < w.val)
    (hn : m * w.val < 2 ^ 31) (h : ∀ j : Usize, j.val = r.val * w.val + c.val → g j ⦃ P ⦄) :
    (do let i ← r * w; let j ← i + c; g j) ⦃ P ⦄ := by
  have := cell_lt hr hc; have := @usize_big
  step as ⟨i, ei⟩
  step as ⟨j, ej⟩
  exact h j (by omega)

theorem clear_row {s : alloc.vec.Vec U32} {w r i : Usize} {x : U32} {v : Fq} (h : Grid s.val m w.val A) (hr : r.val < m) (hi : i.val < m)
    (ne : i.val ≠ r.val) (hx : Is x v) (hn : m * w.val < 2 ^ 31) : poly.eliminate_loop1_loop0 ⟨0#usize, w⟩ s w r i x ⦃ t =>
      Grid t.val m w.val fun a b => if a = i.val then A a b - v * A r.val b else A a b ⦄ := by
  unfold poly.eliminate_loop1_loop0
  refine index_loop _ (fun k (t : alloc.vec.Vec U32) => Grid t.val m w.val fun a b =>
    if a = i.val ∧ b < k then A a b - v * A r.val b else A a b) _ _ _ _ (by simp) (h.congr (by simp)) ?_ ?_
  · rintro k it it' t hk e ht
    simp only [poly.eliminate_loop1_loop0.body, e, bind_tc_ok]
    refine cell_at i w k hi hk hn fun j ej => spec_bind (ht.read hi hk ej) fun a ha => cell_at r w k hr hk hn fun j' ej' =>
      spec_bind (ht.read hr hk ej') fun b hb => spec_bind (mul_is hx hb) fun c hc => spec_bind (sub_is ha hc) fun d hd =>
      cell_at i w k hi hk hn fun j ej => spec_bind (ht.write hi hk ej hd) ?_
    rintro ⟨_, back⟩ g
    refine (spec_ok _).2 ⟨_, rfl, g.congr fun a _ b _ => ?_⟩
    have ne' := ne.symm
    by_cases c1 : a = i.val <;> by_cases c2 : b = k.val <;> simp [c1, c2, ne', le_iff_lt_or_eq]
  · rintro it it' t e ht
    simp only [poly.eliminate_loop1_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ht.congr fun a _ b hb => by simp [hb]⟩
theorem eliminate_spec {s : alloc.vec.Vec U32} {w r c : Usize} (h : Grid s.val m w.val A) (hr : r.val < m) (hc : c.val < w.val)
    (hn : m * w.val < 2 ^ 31) : poly.eliminate s w r c ⦃ t => Grid t.val m w.val (elim A r.val c.val) ⦄ := by
  unfold poly.eliminate poly.eliminate_loop0 poly.eliminate_loop1
  refine cell_at r w c hr hc hn fun j ej => spec_bind (h.read hr hc ej) fun a ha => spec_bind (inverse_is ha) fun z hz => ?_
  refine spec_bind (index_loop _ (fun k (t : alloc.vec.Vec U32) => Grid t.val m w.val fun a b =>
      if a = r.val ∧ b < k then A a b * (A r.val c.val)⁻¹ else A a b)
    (fun t => Grid t.val m w.val fun a b => if a = r.val then A a b * (A r.val c.val)⁻¹ else A a b) _ _ _ (by simp) (h.congr (by simp)) ?_ ?_) ?_
  · rintro k it it' t hk e ht
    simp only [poly.eliminate_loop0.body, e, bind_tc_ok]
    refine cell_at r w k hr hk hn fun j ej => spec_bind (ht.read hr hk ej) fun a ha => spec_bind (mul_is ha hz) fun d hd =>
      cell_at r w k hr hk hn fun j ej => spec_bind (ht.write hr hk ej hd) ?_
    rintro ⟨_, back⟩ g
    refine (spec_ok _).2 ⟨_, rfl, g.congr fun a _ b _ => ?_⟩
    by_cases c1 : a = r.val <;> by_cases c2 : b = k.val <;> simp [c1, c2, le_iff_lt_or_eq]
  · rintro it it' t e ht
    simp only [poly.eliminate_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ht.congr fun a _ b hb => by simp [hb]⟩
  intro t ht
  step as ⟨n, en⟩
  have en : n.val = m := by rw [en]; simp [ht.1, Nat.mul_div_cancel _ (show 0 < w.val by omega)]
  refine index_loop _ (fun k (t : alloc.vec.Vec U32) => Grid t.val m w.val fun a b =>
    if a < k ∨ a = r.val then elim A r.val c.val a b else A a b) _ _ _ _ (by simp)
    (ht.congr fun a _ b _ => by by_cases c : a = r.val <;> simp [c, elim]) ?_ ?_
  · rintro i it it' t hi e ht
    simp only [poly.eliminate_loop1.body, e, bind_tc_ok]
    have hi : i.val < m := en ▸ hi
    refine cell_at i w c hi hc hn fun j ej => spec_bind (ht.read hi hc ej) fun x hx => ?_
    by_cases c1 : i = r
    · rw [if_neg (by simp [c1])]
      refine (spec_ok _).2 ⟨_, rfl, ht.congr fun a _ b _ => if_congr (by rw [c1]; omega) rfl rfl⟩
    have ne : i.val ≠ r.val := fun e => c1 (UScalar.eq_of_val_eq e)
    rw [if_pos (by simpa using c1)]
    rw [if_neg (by omega)] at hx
    have next (a b : ℕ) : (if a = i.val then (if a < i.val ∨ a = r.val then elim A r.val c.val a b else A a b) - A i.val c.val *
        (if r.val < i.val ∨ r.val = r.val then elim A r.val c.val r.val b else A r.val b)
        else if a < i.val ∨ a = r.val then elim A r.val c.val a b else A a b) =
        if a < i.val + 1 ∨ a = r.val then elim A r.val c.val a b else A a b := by
      by_cases c2 : a = i.val
      · simp [c2, elim, ne]
      · rw [if_neg c2]; exact if_congr (by omega) rfl rfl
    split
    · exact spec_bind (clear_row ht hr hi ne hx hn) fun t' h' => (spec_ok _).2 ⟨_, rfl, h'.congr fun a _ b _ => next a b⟩
    · rename_i c2
      have z : A i.val c.val = 0 := (hx.eq_iff is_zero).1 (UScalar.eq_of_val_eq (by simpa using c2))
      exact (spec_ok _).2 ⟨_, rfl, ht.congr fun a _ b _ => by rw [← next, z, zero_mul, sub_zero, ite_self]⟩
  · rintro it it' t e ht
    simp only [poly.eliminate_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ht.congr fun a ha b _ => if_pos (Or.inl (en ▸ ha))⟩
theorem find_pivot {s : alloc.vec.Vec U32} {w n c u : Usize} (h : Grid s.val n.val w.val A) (hu : u.val ≤ n.val) (hc : c.val < w.val)
    (hn : n.val * w.val < 2 ^ 31) : poly.solve_loop0_loop0 ⟨u, n⟩ s w n c n ⦃ r =>
      (r = n ∧ ∀ i < n.val, u.val ≤ i → A i c.val = 0) ∨ (u.val ≤ r.val ∧ r.val < n.val ∧ A r.val c.val ≠ 0) ⦄ := by
  unfold poly.solve_loop0_loop0
  refine index_loop _ (fun k (r : Usize) => u.val ≤ k ∧
    ((r = n ∧ ∀ i < k, u.val ≤ i → A i c.val = 0) ∨ (u.val ≤ r.val ∧ r.val < n.val ∧ A r.val c.val ≠ 0))) _ _ _ _ hu
    ⟨le_rfl, Or.inl ⟨rfl, fun i h1 h2 => by omega⟩⟩ ?_ ?_
  · rintro i it it' r hi e ⟨h0, hr⟩
    simp only [poly.solve_loop0_loop0.body, e, bind_tc_ok]
    show (if r = n then _ else _) ⦃ _ ⦄
    split
    · rename_i c1
      have hr := hr.resolve_right fun x => by rw [c1] at x; omega
      refine cell_at i w c hi hc hn fun j ej => spec_bind (h.read hi hc ej) fun x hx => ?_
      split
      · rename_i c2
        exact (spec_ok _).2 ⟨_, rfl, by omega, Or.inr ⟨h0, hi, fun z => by simp [(hx.eq_iff is_zero).2 z] at c2⟩⟩
      · rename_i c2
        refine (spec_ok _).2 ⟨_, rfl, by omega, Or.inl ⟨c1, fun a h1 h2 => ?_⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with l | rfl
        exacts [hr.2 a l h2, (hx.eq_iff is_zero).1 (UScalar.eq_of_val_eq (by simpa using c2))]
    · rename_i c1
      exact (spec_ok _).2 ⟨_, rfl, by omega, Or.inr (hr.resolve_left fun x => c1 x.1)⟩
  · rintro it it' r e ⟨-, hr⟩
    simp only [poly.solve_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩
theorem swap_rows {s : alloc.vec.Vec U32} {w a b : Usize} (h : Grid s.val m w.val A) (ha : a.val < m) (hb : b.val < m)
    (hn : m * w.val < 2 ^ 31) : poly.solve_loop0_loop1 ⟨0#usize, w⟩ s w a b ⦃ t => Grid t.val m w.val (swapped A a.val b.val) ⦄ := by
  unfold poly.solve_loop0_loop1
  refine index_loop _ (fun k (t : alloc.vec.Vec U32) => Grid t.val m w.val fun i j => if j < k then swapped A a.val b.val i j else A i j)
    _ _ _ _ (by simp) (h.congr (by simp)) ?_ ?_
  · rintro k it it' t hk e ht
    simp only [poly.solve_loop0_loop1.body, e, bind_tc_ok]
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    refine cell_at a w k ha hk hn fun i ei => cell_at b w k hb hk hn fun j ej => ?_
    have l1 := cell_lt ha hk; have l2 := cell_lt hb hk; have l := ht.1
    refine spec_bind (core.slice.Slice.swap_spec t.slice i j (show _ < t.val.length by omega) (show _ < t.val.length by omega)) ?_
    rintro y ⟨h1, h2, h3, h4⟩
    refine (spec_ok _).2 ⟨_, rfl, h1.trans l, fun r hr c hc => ?_⟩
    show Is y.val[r * w.val + c]! _
    rw [ei, ej, show t.slice.val = t.val from rfl] at h2 h3 h4
    have A1 := ht.2 _ ha _ hk; have A2 := ht.2 _ hb _ hk; have A3 := ht.2 _ hr _ hc
    simp only [lt_irrefl, if_false] at A1 A2
    by_cases c1 : r = a.val ∧ c = k.val
    · rw [c1.1, c1.2, h2]; simpa [swapped] using A2
    by_cases c2 : r = b.val ∧ c = k.val
    · rw [c2.1, c2.2, h3]; simpa [swapped, show b.val ≠ a.val by omega] using A1
    rw [h4 _ (fun e => c1 (cell_inj hc hk e)) (fun e => c2 (cell_inj hc hk e))]
    refine A3.of_eq ?_
    by_cases c3 : c = k.val
    · simp [c3, swapped, show r ≠ a.val by omega, show r ≠ b.val by omega]
    · exact if_congr (by omega) rfl rfl
  · rintro it it' t e ht
    simp only [poly.solve_loop0_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ht.congr fun a _ b hb => if_pos hb⟩
/-- If the system has a solution, the result is one. -/
theorem solve_spec {s : alloc.vec.Vec U32} {u : Usize} (h : Grid s.val m (u.val + 1) A) (hn : m * (u.val + 1) < 2 ^ 31)
    (hu : u.val < 2 ^ 31) : poly.solve s u ⦃ r => ∃ x, Has r.val u.val x ∧ ((∃ y, Sol A m u.val y) → Sol A m u.val x) ⦄ := by
  unfold poly.solve poly.solve_loop0 poly.solve_loop1
  have := @usize_big
  step as ⟨w, ew⟩
  step as ⟨n, en⟩
  have en : n.val = m := by rw [en]; simp [h.1, ew]
  subst en
  rw [← ew] at h hn
  step as ⟨z, ez⟩
  refine spec_bind (index_loop _ (fun k (t : alloc.vec.Vec U32 × alloc.vec.Vec Usize) => ∃ B, Grid t.1.val n.val w.val B ∧
      Reduced B n.val k (nats t.2.val) ∧ t.2.val.length ≤ k ∧ ∀ x, Sol B n.val u.val x ↔ Sol A n.val u.val x)
    (fun t => ∃ B, Grid t.1.val n.val w.val B ∧ Reduced B n.val u.val (nats t.2.val) ∧ ∀ x, Sol B n.val u.val x ↔ Sol A n.val u.val x)
    _ _ _ (by simp) ⟨A, h, ⟨by simp [nats], by simp [nats], by simp [nats], by simp⟩, by simp, fun _ => Iff.rfl⟩ ?_ ?_) ?_
  · rintro c it it' ⟨t, P⟩ hc e ⟨B, h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3
    simp only [poly.solve_loop0.body, e, bind_tc_ok]
    have lP : (nats P.val).length = (alloc.vec.Vec.len P).val := by simp
    refine spec_bind (find_pivot h1 (lP ▸ h2.few) (by omega) hn) fun r hr => ?_
    split
    · have hr := hr.resolve_left fun x => by scalar_tac
      refine spec_bind (swap_rows h1 (by omega) hr.2.1 hn) fun t1 g1 => spec_bind (eliminate_spec g1 (by omega) (by omega) hn) fun t2 g2 => ?_
      step as ⟨P', eP⟩
      have nz : swapped B P.len.val r.val P.len.val c.val ≠ 0 := by simpa [swapped] using hr.2.2
      rw [← lP] at g2 nz hr
      refine ⟨_, rfl, _, g2, ?_, by simp [eP]; omega, fun x => by rw [sol_elim (by omega) nz, sol_swapped (by omega) hr.2.1, h4]⟩
      show Reduced _ _ _ (nats P'.val)
      rw [eP, nats_append]
      exact (h2.swap hr.2.1 hr.1).pivot (by omega) nz
    · have hr := hr.resolve_right fun x => by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, B, h1, h2.skip (lP ▸ hr.2), by dsimp only; omega, h4⟩
  · rintro it it' ⟨t, P⟩ e ⟨B, h1, h2, -, h4⟩
    simp only [poly.solve_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, B, h1, h2, h4⟩
  rintro ⟨t, P⟩ ⟨B, h1, h2, h4⟩
  dsimp only at h1 h2
  refine index_loop _ (fun k (o : alloc.vec.Vec U32) => ∃ x, Has o.val u.val x ∧ (∀ r < k, x ((nats P.val).getD r 0) = B r u.val) ∧
    ∀ j, (∀ r < k, (nats P.val).getD r 0 ≠ j) → x j = 0) _ _ _ _ (by simp)
    ⟨fun _ => 0, ⟨by simp [ez], fun i hi => by simpa [ez, hi] using is_zero⟩, by simp, by simp⟩ ?_ ?_
  · rintro r it it' o hr e ⟨x, g1, g2, g3⟩
    simp only [poly.solve_loop1.body, e, bind_tc_ok]
    have hr : r.val < (nats P.val).length := by simpa using hr
    refine cell_at r w u (hr.trans_le h2.few) (by omega) hn fun j ej => spec_bind (h1.read (hr.trans_le h2.few) (by omega) ej) fun y hy => ?_
    have hr' : r.val < P.val.length := by simpa using hr
    step as ⟨p, ep⟩
    have ep : p.val = (nats P.val).getD r.val 0 := by simp [ep, nats, List.getD_eq_getElem?_getD, hr']
    have lo := h2.low _ hr; have := g1.1
    step as ⟨_, back, _, eb⟩
    refine ⟨_, rfl, Function.update x p.val (B r.val u.val), ?_, fun a ha => ?_, fun j hj => ?_⟩
    · rw [eb]
      show Has (o.set p y).val _ _
      rw [alloc.vec.Vec.set_val_eq]
      exact g1.set hy
    · rcases Nat.lt_succ_iff_lt_or_eq.1 ha with l | rfl
      · rw [Function.update_of_ne (fun e => by have := h2.inj (by omega) hr (e.trans ep); omega), g2 a l]
      · rw [← ep, Function.update_self]
    · rw [Function.update_of_ne (ep ▸ (hj _ (by omega)).symm), g3 j fun a ha => hj a (by omega)]
  · rintro it it' o e ⟨x, g1, g2, g3⟩
    simp only [poly.solve_loop1.body, e, bind_tc_ok]
    have lP : (alloc.vec.Vec.len P).val = (nats P.val).length := by simp
    rw [lP] at g2 g3
    exact (spec_ok _).2 ⟨_, rfl, x, g1, fun y hy => (h4 x).1 (h2.sol g2 g3 ⟨y, (h4 y).2 hy⟩)⟩
end Refine.Gyre
