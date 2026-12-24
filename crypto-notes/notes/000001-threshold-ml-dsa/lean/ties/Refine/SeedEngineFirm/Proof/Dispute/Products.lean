import Refine.SeedEngineFirm.Proof.Dispute.Entries
/-! # The blocks of products and dots in X and Y -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open Refine.Mldsa (Gives read)
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {u : sums.View} {v : View R} {b : Seen} {cache : sums.Cache}

variable {P : Plan} {s : sums.Sum T} {y : Sum R} {f : List R} {G n : ℕ} {left : Bool}
/-- The table f starts with the factors of one folded group and of the whole entries. -/
structure Tabled (C : Dead R T) (v : View R) (f : List R) (G n early kept : ℕ) (left : Bool) : Prop where
  len : C.pack * kept + n ≤ f.length ∧ f.length < 2 ^ 58
  group : ∀ i < C.pack * kept, f.getD i 0 = jointAt C v n early kept i * if left then C.basis ^ (i % C.pack) else 1
  whole : ∀ j < n, f.getD (C.pack * kept + j) 0 = reach C v (C.pack * G) n (C.pack * G + j)
theorem tabled {early kept : ℕ} (w : List R) (h : (tableOf C v G n early kept left ++ w).length < 2 ^ 58) :
    Tabled C v (tableOf C v G n early kept left ++ w) G n early kept left := by
  refine ⟨⟨by simp [tableOf], h⟩, fun i hi => ?_, fun j hj => ?_⟩
  · rw [tableOf, List.append_assoc, List.getD_append _ _ _ _ (by simpa), getD_range_map, if_pos hi]
  · rw [List.getD_append _ _ _ _ (by simpa [tableOf]), tableOf, List.getD_append_right _ _ _ _ (by simp)]
    simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left, getD_range_map, if_pos hj]
theorem pair_at (a : Array Usize 2#usize) : (a.index_usize 0#usize ⦃ x => x = a.val[0]! ⦄ ∧ a.index_usize 1#usize ⦃ x => x = a.val[1]! ⦄) ∧ ∀ x,
    a.update 0#usize x ⦃ r => r.val[0]! = x ∧ r.val[1]! = a.val[1]! ⦄ ∧ a.update 1#usize x ⦃ r => r.val[0]! = a.val[0]! ∧ r.val[1]! = x ⦄ := by
  obtain ⟨p, q, e⟩ := List.length_eq_two.1 a.property
  refine ⟨⟨?_, ?_⟩, fun x => ⟨?_, ?_⟩⟩
  exacts [spec_mono (Array.index_usize_spec a _ (by simp)) (by simp [e]), spec_mono (Array.index_usize_spec a _ (by simp)) (by simp [e]),
    spec_mono (Array.update_spec a _ x (by simp)) (by simp [e]), spec_mono (Array.update_spec a _ x (by simp)) (by simp [e])]
variable (W : Words64) (L : Laws C P I) {near : Slice (alloc.vec.Vec T)} {shape : folds.Shape} (hn : List.Forall₂ (C.Are ·.val) near.val (nears C v))
  (S : Staged C v G n shape.early.val shape.size.val shape.kept.val) (hf : Tabled C v f G n shape.early.val shape.kept.val left)
include W L hn S hf
theorem add_groups_spec (hG : G < cap) (hs : Fixed C s y f) (x : Wire) (c e : Usize) (hc : c.val < cap) {w : Slice T} {z} (hw : C.Are w.val z)
    (hz : upto c.val C.pack ≤ z.length) (he : e.val + upto c.val C.pack ≤ G) (hb : y.terms.length + c.val < 2 ^ 56) :
    folds.add_groups I s (near, shape) (x, c) (w, left) e ⦃ r => Fixed C r ⟨y.terms ++ (List.range c.val).map fun i => (At.lane x.val i,
      (if left then z.getD (i / C.pack) 0 * C.basis ^ (i % C.pack) else 1) * reach C v (C.pack * G) n (C.pack * e.val + i)), y.constant⟩ f ⦄ := by
  obtain ⟨⟨pk, hpk, epk⟩, p0, p8⟩ := L.pack
  have := cap_eq
  have lw : w.val.length = z.length := Are.length hw
  unfold folds.add_groups folds.add_groups_loop
  simp only [uncurry_apply_pair, hpk, bind_tc_ok]
  refine spec_bind (ceil_spec c pk (by omega)) fun m em => ?_
  rw [epk] at em
  refine index_loop _ (fun g x' => Fixed C x' ⟨y.terms ++ (List.range (min (C.pack * g) c.val)).map fun i => (At.lane x.val i,
    (if left then z.getD (i / C.pack) 0 * C.basis ^ (i % C.pack) else 1) * reach C v (C.pack * G) n (C.pack * e.val + i)), y.constant⟩ f) _ _ _ _
    (by simp) (by simpa using hs) ?_ ?_
  · intro g it it' x' hg e' hx
    obtain ⟨s0, k0, -⟩ := S.cases (by omega)
    simp only [folds.add_groups_loop.body, e', bind_tc_ok, uncurry_apply_pair, hpk]
    refine spec_bind (group_spec W _ pk g hc (by omega) (by rw [epk]; omega)) ?_
    rintro ⟨first, k⟩ ⟨g1, g2, g3, g4⟩
    rw [epk] at g1 g3 g4
    obtain ⟨j, ej, ej'⟩ := spec_imp_exists (add_ok W e g (by omega))
    simp only [ej, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (scale_of_spec L hn S j (by omega)) fun t ht => spec_bind (Pₘ := fun r => C.Is r
      (scaleAt (nears C v) shape.early.val shape.size.val shape.kept.val j.val * if left then z.getD g.val 0 else 1)) ?_ fun t1 h1 => ?_
    · split
      · exact spec_bind (slice_is hw g (by omega)) fun t' ht' => L.whole.times' ht ht'
      · exact (spec_ok _).2 (by rwa [mul_one])
    refine spec_bind (Usize.rem_spec _ (by omega)) fun i3 e3 => spec_bind (Usize.rem_spec _ (by omega)) fun i4 e4 => ?_
    have lt : i4.val < shape.kept.val := e4 ▸ Nat.mod_lt _ k0
    have := Nat.mul_le_mul_left C.pack (Nat.succ_le_of_lt lt)
    have := hf.len
    rw [Nat.mul_succ] at *
    refine spec_bind (mul_ok W pk i4 (by rw [epk]; omega)) fun i6 e6 => ?_
    rw [epk] at e6
    refine spec_bind (hx.push W L _ h1.1 g2 (by simp; omega) (by simp; omega)) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [← g4, g1, List.range_add, List.map_append, List.map_map, ← List.append_assoc]
    rw [min_eq_left (by omega)] at hr
    convert hr using 3
    refine List.map_congr_left fun i hi => ?_
    have hi : i < C.pack := (List.mem_range.1 hi).trans_le g3
    have := hf.group (C.pack * i4.val + i) (by omega)
    simp only [Function.comp, g1, h1.2, Option.elim, e6, this, Nat.mul_add_mod, Nat.mod_eq_of_lt hi, Nat.mul_add_div p0, Nat.div_eq_of_lt hi, add_zero,
      ← add_assoc, ← mul_add, ← ej', S.group (show j.val < G by omega) hi, ← e3, ← e4]
    congr 1
    split <;> ring
  · intro it it' x' e' hx
    simp only [folds.add_groups_loop.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [em, min_eq_right (le_mul_upto _ p0)] at hx⟩
theorem add_products_spec (hG : G < cap) (hs : Fixed C s y f) {l} (hl : AtLine C P l) {w : Slice T} (hw : C.Are w.val l.2.2) (a : Usize)
    (ha : Holds f a.val l.2.2) (p : Array Usize 2#usize) {k : ℕ} (hk : (p.val[1]!).val = C.pack * shape.kept.val + k)
    (hp : if IsWhole l.2.1.ring then k + l.2.1.count.val * l.2.1.form.products.val.length ≤ n
      else (p.val[0]!).val + upto l.2.1.count.val C.pack * l.2.1.form.products.val.length ≤ G)
    (hb : y.terms.length + l.2.1.count.val * l.2.1.form.products.val.length < 2 ^ 56) : folds.add_products I s (near, shape) l.2.1 (w, a, left) p ⦃ r p' =>
      Fixed C r ⟨y.terms ++ inTurn wideAt (prodTerms C left (reach C v (C.pack * G) n))
        (if IsWhole l.2.1.ring then C.pack * G + k else C.pack * (p.val[0]!).val) (l.2.1.form.products.val.map (l, ·)), y.constant⟩ f ∧
      (p'.val[0]!).val = (p.val[0]!).val + (if IsWhole l.2.1.ring then 0 else upto l.2.1.count.val C.pack * l.2.1.form.products.val.length) ∧
      (p'.val[1]!).val = (p.val[1]!).val + if IsWhole l.2.1.ring then l.2.1.count.val * l.2.1.form.products.val.length else 0 ⦄ := by
  obtain ⟨⟨pk, hpk, epk⟩, p0, p8⟩ := L.pack
  have := cap_eq
  have := hf.len
  have c0 := hl.ok.1
  have cnt := hl.count
  have wd : ∀ m : List (Wire × Wire), ((m.map (l, ·)).map wideAt).sum =
      m.length * if IsWhole l.2.1.ring then l.2.1.count.val else C.pack * upto l.2.1.count.val C.pack := fun m => by
    simp [Function.comp_def, wideAt, hl.width L]
  unfold folds.add_products folds.add_products_loop
  refine list_loop l.2.1.form.products.val _ (fun m x => Fixed C x.1 ⟨y.terms ++ inTurn wideAt (prodTerms C left (reach C v (C.pack * G) n))
      (if IsWhole l.2.1.ring then C.pack * G + k else C.pack * (p.val[0]!).val) (m.map (l, ·)), y.constant⟩ f ∧
      (x.2.val[0]!).val = (p.val[0]!).val + (if IsWhole l.2.1.ring then 0 else upto l.2.1.count.val C.pack * m.length) ∧
      (x.2.val[1]!).val = (p.val[1]!).val + if IsWhole l.2.1.ring then l.2.1.count.val * m.length else 0) _ _ _ (by simp)
    ⟨by simpa [inTurn] using hs, by simp, by simp⟩ ?_ fun it it' x e hx => by
      simp only [folds.add_products_loop.body, e, bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, hx⟩
  rintro t it it' ⟨x, q⟩ ht e ⟨h1, h2, h3⟩ -
  have lt : (l.2.1.form.products.val.take t.val).length = t.val := by simp [ht.le]
  have len := (inTurn_facts wideAt (prodTerms C left (reach C v (C.pack * G) n)) (p := fun _ => True) (c := fun _ => l.2.1.count.val)
    (l := (l.2.1.form.products.val.take t.val).map (l, ·)) (fun x hx _ => by obtain ⟨_, -, rfl⟩ := List.mem_map.1 hx; simp [prodTerms])
    (if IsWhole l.2.1.ring then C.pack * G + k else C.pack * (p.val[0]!).val)).1
  have m1 := Nat.mul_le_mul_left l.2.1.count.val (Nat.succ_le_of_lt ht)
  have m2 := Nat.mul_le_mul_left (upto l.2.1.count.val C.pack) (Nat.succ_le_of_lt ht)
  simp only [List.map_map, Function.comp_def, List.map_const', List.sum_replicate, smul_eq_mul, lt, mul_comm t.val] at len
  have d0 : l.2.1.dot = none := by
    by_contra c
    obtain ⟨d, e⟩ := Option.ne_none_iff_exists'.1 c
    rw [(hl.ok.2.1 d e).2.2.2.1] at ht; cases ht
  obtain ⟨⟨q0, q1⟩, q2⟩ := pair_at q
  obtain ⟨_, q0, rfl⟩ := spec_imp_exists q0
  obtain ⟨_, q1, rfl⟩ := spec_imp_exists q1
  simp only [folds.add_products_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, whole_eq, decide_eq_true_eq, q0, q1, hpk,
    List.map_append, inTurn_append, wd, List.length_append, lt, List.length_singleton, List.map_singleton, inTurn, List.append_nil, Nat.mul_succ] at h2 h3 m1 m2 ⊢
  refine spec_bind (vec_get _ t ht) ?_
  rintro ⟨c, d⟩ ec
  rw [← ec]
  refine spec_bind (Pₘ := fun r => r = if left then c else d) (by cases left <;> exact (spec_ok _).2 rfl) fun z ez => ?_
  obtain ⟨K, K', y'⟩ := l
  have kind := hl.kind
  dsimp only at kind
  rcases kind with ⟨r, rfl, -, -, u⟩ | ⟨r, rfl, -, -, -, u⟩
  · have c' : IsWhole K'.ring := r ▸ L.shape.2.2.2.2.2.2.2.1
    simp only [c', if_true] at h1 h2 h3 hp len ⊢
    dsimp only at *
    refine spec_bind L.one fun t1 e1 => spec_bind (Pₘ := fun r => r = if left then some a else none)
      (by unfold folds.on_left; cases left <;> exact (spec_ok _).2 rfl) fun two e2 => ?_
    have := ha.1
    refine spec_bind (h1.push W L _ e1.1 c0 ?_ (by simp only [List.length_append]; omega)) fun x' hx => ?_
    · cases left <;> simp only [e2, if_true, if_false, Bool.false_eq_true, Option.toList, List.mem_append, List.mem_singleton, List.not_mem_nil,
        or_false, forall_eq, forall_eq_or_imp] <;> omega
    refine spec_bind (add_ok W _ _ (by omega)) fun i ei => spec_bind (q2 i).2 fun q' ⟨r0, r1⟩ => (spec_ok _).2 ⟨_, rfl, ?_, by rw [r0, h2], by rw [r1]; omega⟩
    rw [← List.append_assoc]
    convert hx using 3
    refine List.map_congr_left fun j hj => ?_
    have := hf.whole (k + K'.count.val * t.val + j) (by have : j < K'.count.val := List.mem_range.1 hj; omega)
    simp only [ez, e1.2, e2, h3, hk, Option.elim, factor_whole L r d0, add_assoc, show (0#usize).val = 0 from rfl, zero_add, mul_comm t.val] at this ⊢
    rw [this]
    cases left <;> simp only [ha.2.2, if_true, if_false, Bool.false_eq_true, one_mul, mul_comm (reach ..)]
  · have c' := (L.narrow _ r).1
    simp only [c', if_false] at h1 h2 h3 hp len ⊢
    dsimp only at *
    rw [d0, Option.elim_none] at u
    refine spec_bind (add_groups_spec W L hn S hf hG h1 z _ _ cnt hw u (by omega) (by simp only [List.length_append]; omega)) fun x' hx => ?_
    refine spec_bind (ceil_spec _ pk (by omega)) fun i ei => spec_bind (add_ok W _ _ (by rw [ei, epk]; omega)) fun j ej => ?_
    refine spec_bind (q2 j).1 fun q' ⟨r0, r1⟩ => (spec_ok _).2 ⟨_, rfl, ?_, by rw [r0, ej, ei, epk]; omega, by rw [r1, h3]⟩
    rw [← List.append_assoc]
    convert hx using 3
    refine List.map_congr_left fun j _ => ?_
    simp only [ez, factor_small d0, h2]
    rw [mul_add, mul_left_comm t.val, mul_comm t.val]
omit hn S in
theorem add_dot_spec (hP : Framed P) (e : v.P = P) (hs : Fixed C s y f) {l d} (hl : AtLine C P l) (hd : l.2.1.dot = some d) (a next : Usize)
    (ha : Holds f a.val l.2.2) {k : ℕ} (hk : next.val = C.pack * shape.kept.val + k) (hp : k + d.inner.val * d.outer.val ≤ n)
    (hb : y.terms.length + (dotTerms C v left (reach C v (C.pack * G) n) (l.2.2, asRead d C.pack) (C.pack * G + k)).length < 2 ^ 56) :
    folds.add_dot I s P (asRead d C.pack) (a, left) next ⦃ r =>
      Fixed C r ⟨y.terms ++ dotTerms C v left (reach C v (C.pack * G) n) (l.2.2, asRead d C.pack) (C.pack * G + k), y.constant⟩ f ⦄ := by
  subst e
  have := cap_eq
  have := hf.len
  have := ha.1
  obtain ⟨r, -, -, -, -, u⟩ := hl.kind.resolve_left fun k => by simp [hd] at k
  rw [hd, Option.elim_some] at u
  obtain ⟨⟨-, r2⟩, ⟨-, c2⟩, c3, v1, v2, s1, s2⟩ := read_sizes L hl.ok r hd
  obtain ⟨⟨o1, o2⟩, -, -, i1, i2⟩ := (hl.ok.2.1 d hd).1.2.1.sizes
  obtain ⟨a1, a2, -⟩ := read_facts d C.pack
  rw [← a1] at o1 o2 u hp
  rw [← a2] at i1 i2 hp
  generalize asRead d C.pack = D at *
  unfold folds.add_dot folds.add_dot_loop dotTerms
  refine spec_bind (Pₘ := fun x => x = (if left then D.left else D.right, if left then D.rows else D.cols)) (by cases left <;> exact (spec_ok _).2 rfl) ?_
  rintro _ rfl
  have c4 : (if left then D.rows else D.cols).val ≤ 2 ^ 20 := by split <;> assumption
  have vw : ViewOk (if left then D.left else D.right) ∧ (if left then D.left else D.right).wire.val < v.P.nodes.val.length := by
    split
    exacts [⟨v1, s1.1⟩, ⟨v2, s2.1⟩]
  have := Nat.mul_le_mul c4 i2
  refine spec_bind (mul_ok W _ _ (by omega)) fun m em => ?_
  refine sum_loop (List.range _) (dotEntry C v left (reach C v (C.pack * G) n) (l.2.2, D) (C.pack * G + k)) (fun c _ => c) (fun _ x y => Fixed C x y f)
    _ _ _ _ y (by rw [em, List.length_range]) hs hb ?_ fun it it' x e hx => by
      simp only [folds.add_dot_loop.body, e, bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, by rwa [foldl_same] at hx⟩
  intro j it it' x y hj e hx hb
  have hj : j.val < (if left then D.rows else D.cols).val * D.inner.val := by simpa using hj
  have cnt := (hP.nodes _ vw.2).2.2.1
  simp only [folds.add_dot_loop.body, e, bind_tc_ok, uncurry_apply_pair, List.getElem_range, dotEntry] at hb ⊢
  refine spec_bind (Usize.div_spec _ (by omega)) fun i ei => spec_bind (Usize.rem_spec _ (by omega)) fun b eb => ?_
  have hi : i.val < (if left then D.rows else D.cols).val := ei ▸ (Nat.div_lt_iff_lt_mul i1).2 hj
  have hb' : b.val < D.inner.val := eb ▸ Nat.mod_lt _ i1
  refine spec_bind (count_spec _ _ vw.2) fun c ec => spec_bind (Usize.div_spec _ (by omega)) fun i3 e3 => ?_
  subst ec
  have := Nat.div_le_self (node v.P (if left then D.left else D.right).wire.val).count.val D.outer.val
  refine spec_bind (Batch.Proof.Dots.entry_spec W _ i b i3 vw.1 (by omega) (by omega) (by omega)) fun o eo => ?_
  rw [← ei, ← eb, ← e3, ← eo] at hb ⊢
  cases o with
  | none => exact (spec_ok _).2 ⟨_, rfl, by simpa using hx⟩
  | some o =>
    have n1 := Dots.block_lt hb' (Nat.sub_one_lt (Nat.ne_zero_of_lt o1))
    have n2 : o.val * D.outer.val ≤ _ := Nat.mul_le_mul ((entryOf_lt eo.symm).le.trans (show i3.val ≤ 2 ^ 32 by omega)) o2
    simp only [Option.map_some, Option.toList_some, List.flatMap_singleton, List.length_map, List.length_range] at hb ⊢
    refine spec_bind (Pₘ := fun t => C.Is t (if left then 1 else C.basis ^ i.val)) ?_ fun t ht => spec_bind (Pₘ := fun z =>
      z.map (·.val) = (if left then some (a.val + i.val * D.outer.val) else none) ∧ ∀ x ∈ z, x.val + D.outer.val ≤ f.length) ?_ fun two ⟨e2, b2⟩ => ?_
    · cases left
      exacts [L.power i (hi.trans_le c3), L.one]
    · cases left
      · exact (spec_ok _).2 ⟨rfl, by simp⟩
      have := Dots.block_lt (show i.val < D.rows.val from hi) (Nat.sub_one_lt (Nat.ne_zero_of_lt o1))
      exact spec_bind (mul_ok W i _ (by omega)) fun x ex => spec_bind (add_ok W a x (by omega)) fun z ez =>
        (spec_ok _).2 ⟨by simp [ez, ex], by simp; omega⟩
    refine spec_bind (mul_ok W o _ (by omega)) fun first e1 => spec_bind (mul_ok W b _ (by omega)) fun i4 e4 => spec_bind (add_ok W next i4 (by omega)) fun i5 e5 => ?_
    refine spec_bind (hx.push W L _ ht.1 o1 (by simpa using ⟨by omega, b2⟩) hb) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
    convert hr using 3
    refine List.map_congr_left fun z hz => ?_
    have := hf.whole (k + b.val * D.outer.val + z) (by have := List.mem_range.1 hz; omega)
    simp only [e1, ht.2, Option.elim, e5, e4, hk, add_assoc] at this ⊢
    rw [this]
    cases left
    · obtain rfl : two = none := by simpa using e2
      simp
    · obtain ⟨x, rfl, ex⟩ := Option.map_eq_some_iff.1 e2
      simp only [ex, add_assoc, ha.2.2, if_true, one_mul]; ring

end Refine.SeedEngineFirm.Dispute
