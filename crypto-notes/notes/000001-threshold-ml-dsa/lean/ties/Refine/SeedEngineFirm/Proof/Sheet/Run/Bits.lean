import Refine.SeedEngineFirm.Proof.Sheet.Run.Carry
import Refine.SeedEngineFirm.Proof.Tally.Whole
import Refine.SeedEngineFirm.Proof.Fit.Others
import Refine.SeedEngine.Proof.Dot.Entry
/-! # Rows on bits -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Proof.Sheet.Run
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit members
open Common (Bytes)
open Prove (Rows Book IsRows IsBook)
open seed_engine.firm.account.sheet (Sheet)
open Vectors (triples)
open Fit (slice_at vec_at slice_put Cells cells_loop nats_bang take_next at_mem)
open seed_engine.firm.account (rows.entry rows.bit_term rows.bit_terms rows.bit_lanes rows.bit_place rows.bit_places rows.bit_rows rows.doubles)
variable {c : Scene} {st : store.Store} {l : Load} {s : Sheet} {a : program.firm.Load} {x : check.prove.Rows k.K} {y : Rows K}

/-- The rows with these further products. -/
abbrev more (y : Rows K) (L : List (K × K)) : Rows K := L.foldl (fun r p => r.product p.1 p.2) y
theorem fine_more (h : Fine y) (L) : Fine (more y L) := (longer_fold (fun r (p : K × K) => longer_product r p.1 p.2) L y).1 h
/-- A loop whose turn on item a adds the products g a. -/
theorem more_loop {α : Type} (L : List α) (g : α → List (K × K)) (body : Span × check.prove.Rows k.K → Result (ControlFlow (Span × check.prove.Rows k.K) (check.prove.Rows k.K)))
    (n : Usize) (hn : n.val = L.length) (h : IsRows fieldK x y) (hy : Fine y) (b : size y + (L.flatMap g).length < 2 ^ 56)
    (hs : ∀ (i : Usize) it it' z u (hi : i.val < L.length), nextOf it = ok (some i, it') → IsRows fieldK z u → Fine u → size u + (g L[i.val]).length < 2 ^ 56 →
      body (it, z) ⦃ r => ∃ z', r = cont (it', z') ∧ IsRows fieldK z' (more u (g L[i.val])) ⦄)
    (hd : ∀ it it' z, nextOf it = ok (none, it') → body (it, z) = ok (done z)) :
    loop body (⟨0#usize, n⟩, x) ⦃ r => IsRows fieldK r (more y (L.flatMap g)) ⦄ := by
  refine index_loop body (fun i z => IsRows fieldK z (more y ((L.take i).flatMap g))) _ _ n x (by simp) h ?_ fun it it' z e k => by
    rw [hd it it' z e]; exact (spec_ok _).2 ⟨_, rfl, by rwa [hn, List.take_length] at k⟩
  intro i it it' z hi e k
  have hi : i.val < L.length := hn ▸ hi
  have le := ((List.take_sublist (i.val + 1) L).flatMap g).length_le
  rw [List.take_succ_eq_append_getElem hi, List.flatMap_append, List.flatMap_singleton] at le ⊢
  rw [more, List.foldl_append]
  exact hs i it it' z _ hi e k (fine_more hy _) (by rw [size_products]; simp only [List.length_append] at le; omega)
theorem flat_block {α β : Type} (L : List α) (g : α → List β) {m k j : ℕ} (hg : ∀ a, (g a).length = m) (hk : k < L.length) (hj : j < m) {z : β} :
    (L.flatMap g).getD (k * m + j) z = (g L[k]).getD j z := by
  induction L generalizing k with
  | nil => cases hk
  | cons a L ih =>
    cases k with
    | zero => simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (hg a ▸ hj)]
    | succ k =>
      rw [List.flatMap_cons, List.getD_append_right _ _ _ _ (by rw [hg, Nat.succ_mul]; omega), hg, show (k + 1) * m + j - m = k * m + j by rw [Nat.succ_mul]; omega]
      exact ih (Nat.lt_of_succ_lt_succ hk)
/-- Lane o of entry (e, t) of a side, and the product of term t in lane n of a dot under the factor f. -/
def sideAt (c : Scene) (d : Dot) (o : ℕ) (v : View) (e t : ℕ) : Option K :=
  (Batch.entryOf v ((node c.P v.wire.val).count.val / d.outer.val) e t).map fun u => (c.x.points v.wire.val).ks.getD (u * d.outer.val + o) 0
def pairAt (c : Scene) (d : Dot) (f : K) (n t : ℕ) : Option (K × K) :=
  (sideAt c d (n % d.outer.val) d.left (n / d.outer.val / d.cols.val) t).bind fun u =>
    (sideAt c d (n % d.outer.val) d.right (n / d.outer.val % d.cols.val) t).map fun v => (f * u, v)
/-- A dot on bits whose wires are there. -/
def OnBits (c : Scene) (d : Dot) : Prop := DotOk d ∧ ∀ v ∈ [d.left, d.right], SideOk c.P .Bit d v ∧ (c.x.points v.wire.val).There
variable (W : Words64) (h : Carries c st l) {z : Array k.K 8#usize} {m : Usize} (hz : ArePowers (deg c.P) z) (hm : m.val = deg c.P) {d : Dot} (hd : OnBits c d)
include W h hz hm hd
theorem side_spec {β : Type} (v : View) (hv : v ∈ [d.left, d.right]) (i t o : Usize) (hi : i.val ≤ 2 ^ 20) (ht : t.val ≤ 2 ^ 20) (ho : o.val < d.outer.val) :
    rows.entry c.P v d.outer i t ⦃ r => r.isSome = (sideAt c d o.val v i.val t.val).isSome ∧ ∀ e u, r = some e → sideAt c d o.val v i.val t.val = some u →
      ∀ (f : k.K → Result β) post, (∀ q, elK q = u → f q ⦃ post ⦄) →
        (do let p ← store.Store.point st v.wire; let w ← store.Data.words p; let j ← e + o; let q ← firm.tally.lift z m w j; f q) ⦃ post ⦄ ⦄ := by
  obtain ⟨⟨k1, k2, k3⟩, k4⟩ := hd.2 v hv
  have ok : ViewOk v := by rcases List.mem_pair.1 hv with rfl | rfl; exacts [hd.1.left, hd.1.right]
  have lt := (h.plan.laid.toFramed.nodes _ k1).2.2.1
  have := cap_eq
  have := umax W
  have le := Nat.div_mul_le_self (node c.P v.wire.val).count.val d.outer.val
  unfold rows.entry sideAt
  step with count_spec c.P v.wire k1 as ⟨n, en⟩
  subst en
  step as ⟨q, eq⟩
  step with Dots.entry_spec W v i t q ok hi ht (by have := Nat.div_le_self (node c.P v.wire.val).count.val d.outer.val; omega) as ⟨r, er⟩
  rw [← eq, ← er]
  cases r with
  | none => simp [branch_none, from_residual_eq]
  | some u =>
    have := Nat.mul_le_mul_right d.outer.val (Nat.succ_le_of_lt (Dots.entryOf_lt er.symm))
    rw [eq, Nat.succ_mul] at this
    dsimp only at this
    simp only [branch_some, bind_tc_ok]
    step as ⟨e, he⟩
    refine ⟨rfl, ?_⟩
    rintro _ _ ⟨⟩ ⟨⟩ f post k
    obtain ⟨w, ew, -, pl⟩ := (k2 ▸ h.store.point k1).bit k4
    simp only [point_at h.store _ k1, ew, store.Data.words, bind_tc_ok]
    step as ⟨j, hj⟩
    exact spec_bind (Whole.lift_spec W (m := deg c.P) z m w.deref _ j (degree_of h.plan.laid.terms).1 hz hm (by rw [deref_val]; exact pl.1) (by omega)) fun q hq => k q (by
      rw [hq, deref_val, pl.lane_getD (by omega), hj, he])
theorem bit_terms_spec (n : Usize) (hn : n.val < d.rows.val * d.cols.val * d.outer.val) (f : k.K) (hx : IsRows fieldK x y) (hy : Fine y)
    (b : size y + ((List.range d.inner.val).filterMap (pairAt c d (elK f) n.val)).length < 2 ^ 56) :
    rows.bit_terms (c.P, st) (z, m) d n f x ⦃ r => IsRows fieldK r (more y ((List.range d.inner.val).filterMap (pairAt c d (elK f) n.val))) ⦄ := by
  obtain ⟨⟨o1, o2⟩, ⟨r1, r2⟩, ⟨c1, c2⟩, i1, i2⟩ := hd.1.sizes
  simp only [rows.bit_terms, firm.account.rows.bit_terms_loop, uncurry_apply_pair, List.filterMap_eq_flatMap_toList] at b ⊢
  refine more_loop _ _ _ _ (by simp) hx hy b (fun t it it' x u ht e hx hu b => ?_) fun it it' x e => by simp [firm.account.rows.bit_terms_loop.body, e]
  simp only [List.getElem_range, List.length_range] at ht b ⊢
  simp only [firm.account.rows.bit_terms_loop.body, e, bind_tc_ok, uncurry_apply_pair, rows.bit_term, bind_assoc_eq]
  step as ⟨o, ho⟩
  step as ⟨cell, hc⟩
  step as ⟨i, hi⟩
  have lo : o.val < d.outer.val := ho ▸ Nat.mod_lt _ o1
  have li : i.val < d.rows.val := by rw [hi, hc, Nat.div_div_eq_div_mul, Nat.div_lt_iff_lt_mul (by positivity)]; nlinarith
  step with side_spec (β := ControlFlow (Span × check.prove.Rows k.K) (check.prove.Rows k.K)) W h hz hm hd d.left (by simp) i t o (by omega) (by omega) lo as ⟨p, p1, p2⟩
  step as ⟨j, hj⟩
  step with side_spec (β := ControlFlow (Span × check.prove.Rows k.K) (check.prove.Rows k.K)) W h hz hm hd d.right (by simp) j t o (by have := Nat.mod_lt cell.val c1; omega) (by omega) lo as ⟨q, q1, q2⟩
  rw [pairAt, ← ho, ← hc, ← hi, ← hj] at b ⊢
  generalize sideAt c d o.val d.left i.val t.val = u1 at p1 p2 b ⊢
  generalize sideAt c d o.val d.right j.val t.val = u2 at q1 q2 b ⊢
  rcases p with _ | p <;> rcases u1 with _ | u1 <;> cases p1
  · simp only [bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, hx⟩
  rcases q with _ | q <;> rcases u2 with _ | u2 <;> cases q1
  · simp only [bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, hx⟩
  simp only [bind_assoc_eq]
  refine p2 _ _ rfl rfl _ _ fun a1 e1 => q2 _ _ rfl rfl _ _ fun a2 e2 => ?_
  step as ⟨w, hw⟩
  step with Prove.product_of W wipesK hx (hu.room (by simpa using b)) (a := w) (b := a2) (x := elK f * u1) ⟨trivial, e1 ▸ hw⟩ ⟨trivial, e2⟩ as ⟨x', _, k⟩
  obtain ⟨_, x'⟩ := x'
  simp only [uncurry_apply_pair, bind_tc_ok]
  exact (spec_ok _).2 ⟨_, rfl, k⟩
omit hd
/-- The products of a place in point i. -/
def placePairs (c : Scene) (l : Load) (i : ℕ) (a : ℕ × ℕ × ℕ) : List (K × K) := (step c.P a.1).dot.toList.flatMap fun d => (List.range (deg c.P)).flatMap fun b =>
  if a.2.2 ≤ b * l.count + i ∧ b * l.count + i - a.2.2 < (step c.P a.1).count.val then
    (List.range d.inner.val).filterMap (pairAt c d ((c.factor l a.2.1).k * zeta (deg c.P) ^ b) (b * l.count + i - a.2.2)) else []
theorem bit_place_spec (hr : l.ring = .Bit) (t : Usize × Usize × Usize) (ht : (t.1.val, t.2.1.val, t.2.2.val) ∈ l.places c.P) (n i : Usize) (hn : n.val = l.count)
    (hi : i.val < l.count) (f : Slice k.K) (hf : deg c.P ≤ f.val.length ∧ ∀ b < deg c.P, elK f.val[b]! = (c.factor l t.2.1.val).k * zeta (deg c.P) ^ b)
    (hx : IsRows fieldK x y) (hy : Fine y) (b : size y + (placePairs c l i.val (t.1.val, t.2.1.val, t.2.2.val)).length < 2 ^ 56) :
    rows.bit_place (c.P, st) (z, m) t (n, i) f x ⦃ r => IsRows fieldK r (more y (placePairs c l i.val (t.1.val, t.2.1.val, t.2.2.val))) ⦄ := by
  obtain ⟨q, sl, at'⟩ := t
  obtain ⟨k1, k2, -, k4⟩ := h.places _ ht
  have there := h.there _ ht
  obtain ⟨-, -, c2, -, -, -, -, -, dot, inner, -⟩ := h.plan.laid.toFramed.steps _ k1
  simp only [hr, true_or, if_true] at k1 k2 k4 there dot inner hf c2
  have := cap_eq
  have := umax W
  have := h.count
  have m8 := (degree_of h.plan.laid.terms).1.bounds.2.1
  have := Nat.mul_le_mul_right l.count m8
  simp only [rows.bit_place, uncurry_apply_pair, placePairs] at b ⊢
  step with step_at (P := c.P) q k1 as ⟨u, eu⟩
  subst eu
  cases e : (step c.P q.val).dot with
  | none => exact (spec_ok _).2 hx
  | some d =>
    obtain ⟨⟨-, d1, -, -, d2⟩, d3, -, d4⟩ := dot d e
    have none : (step c.P q.val).inner = none := Option.eq_none_iff_forall_not_mem.2 fun w hw => by simpa [k2] using (inner w hw).2.1
    have hd : OnBits c d := ⟨d1, by
      simp only [dotWires, e, none, Option.toList_some, List.flatMap_singleton, Option.elim_none] at there
      rw [k2] at d2 d4
      exact List.forall_mem_cons.2 ⟨⟨d2, there _ (by simp)⟩, List.forall_mem_singleton.2 ⟨d4 none, there _ (by simp)⟩⟩⟩
    simp only [e, Option.toList_some, List.flatMap_singleton, rows.bit_lanes, uncurry_apply_pair, firm.account.rows.bit_lanes_loop] at b ⊢
    step as ⟨a0, e0⟩
    step as ⟨a1, e1⟩
    step as ⟨a2, e2⟩
    step as ⟨a3, e3⟩
    obtain ⟨rfl, rfl, rfl, rfl⟩ : a0 = at' ∧ a1 = (step c.P q.val).count ∧ a2 = n ∧ a3 = i := ⟨e0, e1, e2, e3⟩
    refine more_loop _ _ _ _ (by simp [hm]) hx hy b (fun j it it' x u hj e hx hu b => ?_) fun it it' x e => by simp [firm.account.rows.bit_lanes_loop.body, e]
    simp only [List.getElem_range, List.length_range] at hj b ⊢
    simp only [firm.account.rows.bit_lanes_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    have := Nat.mul_le_mul_right l.count (show j.val ≤ 8 from hj.le.trans m8)
    step as ⟨p, hp⟩
    step as ⟨lane, hl⟩
    rw [show j.val * l.count + a3.val = lane.val by rw [hl, hp, hn]] at b ⊢
    split <;> rename_i c1
    swap
    · rw [if_neg fun k => c1 (by scalar_tac)]; exact (spec_ok _).2 ⟨_, rfl, hx⟩
    step as ⟨top, et⟩
    split <;> rename_i c3
    swap
    · rw [if_neg fun k => c3 (by scalar_tac)]; exact (spec_ok _).2 ⟨_, rfl, hx⟩
    rw [if_pos (by scalar_tac)] at b ⊢
    step as ⟨w, hw⟩
    rw [slice_at f j (by omega), bind_tc_ok]
    rw [← hw, ← hf.2 _ hj] at b ⊢
    step with bit_terms_spec W h hz hm hd w (by scalar_tac) _ hx hu b as ⟨r, hr⟩
    exact ⟨_, rfl, hr⟩
omit hz hm in
theorem factors_spec (ha : IsLoad a l) (hs : s.terms = c.P.terms ∧ s.j.val = c.j) (hr : l.ring = .Bit) (v : Slice (Usize × Usize × Usize))
    (hv : triples v.val = l.places c.P) : Sheet.factors s a v ⦃ f => f.val.map elK =
      (l.places c.P).flatMap fun e => (List.range (deg c.P)).map fun b => (c.factor l e.2.1).k * zeta (deg c.P) ^ b ⦄ := by
  unfold Sheet.factors Sheet.factors_loop
  have := cap_eq
  have := umax W
  have lv : v.val.length < cap := by rw [← Vectors.triples_length, hv]; exact h.count.2.2
  step with small_spec s.terms (hs.1 ▸ h.plan.laid.terms) as ⟨e, he⟩
  rw [hs.1] at he
  have m8 := he.1.bounds.2.1
  refine index_loop _ (fun k (o : alloc.vec.Vec seed_engine.k.K) => o.val.length ≤ 8 * k ∧ o.val.map elK =
    ((l.places c.P).take k).flatMap fun e => (List.range (deg c.P)).map fun b => (c.factor l e.2.1).k * zeta (deg c.P) ^ b) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' o hk nx ⟨o1, o2⟩
    have hk : k.val < v.val.length := by simpa using hk
    have mem := spot_mem hv hk
    simp only [Sheet.factors_loop.body, nx, bind_tc_ok, uncurry_apply_pair, slice_at v k hk, spot_next hv hk, List.flatMap_append, List.flatMap_singleton, ← o2]
    generalize v.val[k.val]! = t at mem ⊢
    obtain ⟨q, sl, at'⟩ := t
    step with factor_spec (s := s) h ha hs (.inl hr) sl (h.places _ mem).2.2.1 as ⟨w, hw⟩
    rw [hr] at hw
    have e8 : IsE (deg c.P) (UScalar.cast .U8 w) (c.factor l sl.val).k := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) m8
      have := hw.1
      exact ⟨by rw [Fit.cast8 (by simp only [deg] at *; omega)]; exact hw.1, by rw [Fit.cast8 (by simp only [deg] at *; omega)]; exact hw.2⟩
    simp only [Std.lift, bind_tc_ok, rows.doubles, firm.account.rows.doubles_loop]
    refine spec_bind (index_loop _ (fun b (x : U8 × alloc.vec.Vec seed_engine.k.K) => IsE (deg c.P) x.1 ((c.factor l sl.val).k * zeta (deg c.P) ^ b) ∧
      x.2.val.length = o.val.length + b ∧ x.2.val.map elK = o.val.map elK ++ (List.range b).map fun b => (c.factor l sl.val).k * zeta (deg c.P) ^ b)
      (fun x => x.val.length ≤ 8 * (k.val + 1) ∧ x.val.map elK = o.val.map elK ++ (List.range (deg c.P)).map fun b => (c.factor l sl.val).k * zeta (deg c.P) ^ b)
      _ _ _ (by simp) ⟨by simpa using e8, rfl, by simp⟩ ?_ ?_) fun x hx => (spec_ok _).2 ⟨_, rfl, hx⟩
    · rintro b it it' ⟨g, u⟩ hb nx ⟨k1, k2, k3⟩
      have := he.2.1
      simp only [firm.account.rows.doubles_loop.body, nx, bind_tc_ok, uncurry_apply_pair]
      step with embedK_spec e g he k1 as ⟨y, hy⟩
      step with alloc.vec.Vec.push_spec u y (by simp only at k2; omega) as ⟨u', hu⟩
      step with double_spec e g he k1 as ⟨g', hg⟩
      exact ⟨_, rfl, (by ring : zeta (deg c.P) * ((c.factor l sl.val).k * zeta (deg c.P) ^ b.val) = (c.factor l sl.val).k * zeta (deg c.P) ^ (b.val + 1)) ▸ hg,
        by rw [hu, List.length_append, k2]; rfl, by simp only [hu, List.map_append, k3, List.range_succ]; simp [hy]⟩
    · rintro it it' ⟨g, u⟩ nx ⟨-, k2, k3⟩
      have := he.2.1
      simp only [firm.account.rows.doubles_loop.body, nx, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simp only at k2; omega, by rwa [this] at k3⟩
  · rintro it it' o nx ⟨-, o2⟩
    simp only [Sheet.factors_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp [← hv])] at o2⟩
omit W h hz hm in
theorem bitRows_eq (lin : List K) : c.bitRows l lin y =
    (List.range l.count).foldl (fun r i => r.append ((l.places c.P).flatMap (placePairs c l i), lin.getD i 0)) y := rfl
omit hz hm in
theorem bits_spec (ha : IsLoad a l) (hs : s.terms = c.P.terms ∧ s.j.val = c.j) (hr : l.ring = .Bit) (w : Slice U64) {lin}
    (hw : Planes (deg c.P) (deg c.P) l.count w.val lin) (hx : IsRows fieldK s.book.k y) (hy : Fine y) (b : size (c.bitRows l lin y) < 2 ^ 30) :
    Sheet.bits s c.P st a w ⦃ s' => ∃ u, s' = { s with book := { s.book with k := u } } ∧ IsRows fieldK u (c.bitRows l lin y) ⦄ := by
  unfold Sheet.bits
  have := cap_eq
  have := umax W
  step with small_spec s.terms (hs.1 ▸ h.plan.laid.terms) as ⟨e, he⟩
  rw [hs.1] at he
  step with carried_spec h ha as ⟨v, hv⟩
  step with powers_spec e he as ⟨z, hz⟩
  step with factors_spec W h ha hs hr v.deref (by simpa using hv) as ⟨f, hf⟩
  have m8 := he.1.bounds
  have lv : v.val.length = (l.places c.P).length := by rw [← hv]; simp
  have small := h.count
  have en : a.ask.count.val = l.count := by rw [ha.2]
  have lf : f.val.length = (l.places c.P).length * deg c.P := by simpa [List.length_flatMap] using congrArg List.length hf
  simp only [rows.bit_rows, firm.account.rows.bit_rows_loop, uncurry_apply_pair, bitRows_eq] at b ⊢
  refine spec_bind (index_loop _ (fun i x => IsRows fieldK x ((List.range i).foldl (fun r i => r.append ((l.places c.P).flatMap (placePairs c l i), lin.getD i 0)) y))
    _ _ _ _ (by simp) hx ?_ ?_) fun u hu => (spec_ok _).2 ⟨u, rfl, hu⟩
  · intro i it it' x hi nx hx
    have up := longer_fold (fun r i => longer_append r ((l.places c.P).flatMap (placePairs c l i), lin.getD i 0)) (List.range i.val) y
    have top : size ((List.range (i.val + 1)).foldl (fun r i => r.append ((l.places c.P).flatMap (placePairs c l i), lin.getD i 0)) y) < 2 ^ 30 := by
      rw [show l.count = i.val + 1 + (l.count - (i.val + 1)) by omega, List.range_add, List.foldl_append] at b
      exact (longer_fold (fun r i => longer_append r _) _ _).2.2.trans_lt b
    rw [List.range_succ, List.foldl_concat] at top ⊢
    generalize (List.range i.val).foldl _ y = u at hx up top ⊢
    have hu := up.1 hy
    have room := (longer_row (more u ((l.places c.P).flatMap (placePairs c l i.val))) (lin.getD i.val 0)).2.2.trans_lt top
    simp only [firm.account.rows.bit_rows_loop.body, nx, bind_tc_ok, uncurry_apply_pair, rows.bit_places, firm.account.rows.bit_places_loop]
    refine spec_bind (more_loop (l.places c.P) (placePairs c l i.val) _ _ (by simpa using lv) hx hu (by rw [size_products] at room; omega)
      (fun k it it' x u hk nx hx hu b => ?_) fun it it' x e => by simp [firm.account.rows.bit_places_loop.body, e]) fun x1 h1 => ?_
    · have hk' : k.val < v.val.length := lv ▸ hk
      have et : (l.places c.P)[k.val] = ((v.val[k.val]!).1.val, (v.val[k.val]!).2.1.val, (v.val[k.val]!).2.2.val) := by
        rw [getElem!_pos v.val k.val hk', ← Vectors.triples_get _ hk']; simp only [hv]
      have le : (k.val + 1) * deg c.P ≤ (l.places c.P).length * deg c.P := Nat.mul_le_mul_right _ hk
      have em := he.2.1
      simp only [firm.account.rows.bit_places_loop.body, nx, bind_tc_ok, uncurry_apply_pair, slice_at v.deref k (by simpa using hk'), deref_val, et] at b ⊢
      have : k.val * e.m.val ≤ cap * 8 := Nat.mul_le_mul (by omega) (by omega)
      step as ⟨j, hj⟩
      rw [Nat.succ_mul] at le
      step with core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec ⟨j⟩ f.deref (by simp [lf, hj, em, deg] at le ⊢; omega) as ⟨g, hg, _⟩
      have at' (j') (lt : j' < deg c.P) : elK g.val[j']! = (c.factor l (v.val[k.val]!).2.1.val).k * zeta (deg c.P) ^ j' := by
        have := congrArg (·.getD (k.val * deg c.P + j') 0) hf
        rw [Fit.getD_map elK (by omega), flat_block _ _ (by simp) hk lt, Fit.getD_range, if_pos lt, et] at this
        rw [← this, hg, hj, em]; simp [deg]
      step with bit_place_spec W h hz he.2.1 hr _ (et ▸ List.getElem_mem hk) a.ask.count i en (by omega) g ⟨by simp [hg, lf, hj, em, deg] at le ⊢; omega, at'⟩
        hx hu b as ⟨r, hr⟩
      exact ⟨_, rfl, hr⟩
    · step with Whole.lift_spec W z e.m w _ i he.1 hz he.2.1 hw.1 (by omega) as ⟨q, hq⟩
      step with Prove.row_of W wipesK h1 ((fine_more hu _).room (by omega)) (a := q) ⟨trivial, hq.trans (hw.lane_getD (by omega))⟩ as ⟨_, r, _, k⟩
      exact ⟨_, rfl, k⟩
  · intro it it' x nx hx
    simp only [firm.account.rows.bit_rows_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, en ▸ hx⟩

end Refine.SeedEngineFirm.Proof.Sheet.Run
