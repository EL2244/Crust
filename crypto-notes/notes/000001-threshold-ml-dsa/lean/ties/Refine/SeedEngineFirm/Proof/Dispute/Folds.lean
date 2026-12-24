import Refine.SeedEngineFirm.Proof.Dispute.Products
/-! # X and Y as sums -/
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

theorem prods_ok (h : On C I u v.toSeen) (left : Bool) (ρ : ℕ → R) (s : ℕ) (w : Prop) {m} (hm : ∀ l ∈ m, AtLine C v.P l) (a : ℕ) :
    (inTurn wideAt (prodTerms C left ρ) a (prods s w m)).length ≤ ((prods s w m).map wideAt).sum ∧
      ∀ x ∈ inTurn wideAt (prodTerms C left ρ) a (prods s w m), Named C v.toSeen x.1 := by
  refine inTurn_facts _ _ (fun x hx a => ?_) a
  obtain ⟨l, hl, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
  have al := hm l (List.mem_of_mem_filter (List.mem_of_mem_filter hl))
  obtain ⟨⟨p1, p2, p3⟩, q1, q2, q3⟩ := (line_sizes h.framed al.ok).2.1 p hp
  refine ⟨?_, fun y hy => ?_⟩
  · simp only [prodTerms, List.length_map, List.length_range, wideAt, al.width h.laws]
    split
    exacts [le_rfl, le_mul_upto _ h.laws.pack.2.1]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    cases left
    exacts [⟨q1, q3 ▸ List.mem_range.1 hi, q2 ▸ al.cls h.laws⟩, ⟨p1, p3 ▸ List.mem_range.1 hi, p2 ▸ al.cls h.laws⟩]
def mostOf (K : Line) : ℕ := K.dot.elim 0 fun d => max d.rows.val d.cols.val * d.inner.val * d.outer.val
theorem dots_ok (h : On C I u v.toSeen) (left : Bool) (ρ : ℕ → R) (s : ℕ) {m} (hm : ∀ l ∈ m, AtLine C v.P l) (a : ℕ) :
    (inTurn dotSize (dotTerms C v left ρ) a (dotsOf C s m)).length ≤ total mostOf m ∧
      ∀ x ∈ inTurn dotSize (dotTerms C v left ρ) a (dotsOf C s m), Named C v.toSeen x.1 := by
  have := inTurn_facts dotSize (dotTerms C v left ρ) (p := fun x => Named C v.toSeen x.1)
    (c := fun a => max a.2.rows.val a.2.cols.val * a.2.inner.val * a.2.outer.val) (l := dotsOf C s m) (fun x hx a => ?_) a
  · refine ⟨this.1.trans ?_, this.2⟩
    clear this hm
    induction m with
    | nil => simp [dotsOf]
    | cons l m ih =>
      rw [← List.singleton_append, dotsOf_append, total_append, List.map_append, List.sum_append, dotsOf_one]
      refine Nat.add_le_add ?_ ih
      split
      swap
      · simp
      cases e : l.2.1.dot with
      | none => simp
      | some d => by_cases c : Swaps d C.pack <;> simp [total, mostOf, e, asRead, c, swapped, max_comm]
  obtain ⟨l, hl, hx⟩ := List.mem_filterMap.1 hx
  obtain ⟨d, hd, rfl⟩ := Option.map_eq_some_iff.1 hx
  have al := hm l (List.mem_of_mem_filter hl)
  obtain ⟨r, -⟩ := al.kind.resolve_left fun k => by simp [hd] at k
  obtain ⟨-, -, -, -, -, s1, s2⟩ := read_sizes h.laws al.ok r hd
  refine ⟨(flatMap_le (n := (asRead d C.pack).outer.val) fun k _ => ?_).trans (Nat.mul_le_mul_right _ ?_), fun y hy => ?_⟩
  · simp only [dotEntry]
    cases Batch.entryOf .. <;> simp
  · rw [List.length_range]
    exact Nat.mul_le_mul_right _ (by split <;> simp)
  · obtain ⟨k, -, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨e, he, hy⟩ := List.mem_flatMap.1 hy
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hy
    have := (Dots.block_lt (entryOf_lt (Option.mem_toList.1 he)) (List.mem_range.1 hi)).trans_le (Nat.div_mul_le_self ..)
    cases left
    exacts [⟨s2.1, this, s2.2.1 ▸ al.cls h.laws⟩, ⟨s1.1, this, s1.2.1 ▸ al.cls h.laws⟩]
theorem joined_on {P l} (W : Words64) (h : AtLine C P l) : Line.joined l.2.1 ⦃ r => r.val = l.2.1.dot.elim 0 fun d => d.inner.val * d.outer.val ⦄ := by
  unfold Line.joined
  cases e : l.2.1.dot with
  | none => simp
  | some d =>
    obtain ⟨⟨-, o⟩, -, -, -, i⟩ := (h.ok.2.1 d e).1.2.1.sizes
    exact mul_ok W _ _ ((Nat.mul_le_mul i o).trans_lt (by norm_num))
theorem counts_spec (h : OnTest C I u v) {a} (ha : IsPublic C a v) (s pk : Usize) (e : pk.val = C.pack) : folds.counts v.P a.rows.lines.deref s pk ⦃ g n =>
    g.val = total (groupsOf C s.val) (lines C v) ∧ n.val = total (wholesOf s.val) (lines C v) + total (joinsOf s.val) (lines C v) + 1 ⦄ := by
  obtain ⟨t1, t2, t3⟩ := totals_lt h s.val
  have := cap_eq
  have p0 := h.laws.pack.2.1
  unfold folds.counts folds.counts_loop
  refine list_loop (lines C v) _ (fun m x => x.1.val = total (groupsOf C s.val) m ∧ x.2.val = total (wholesOf s.val) m + total (joinsOf s.val) m + 1) _ _ _
    (by rw [lines_length, ← ha.2.1]; simp) ⟨rfl, rfl⟩ ?_ fun it it' x e hx => by
      simp only [folds.counts_loop.body, e, bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, hx⟩
  rintro k it it' ⟨g, n⟩ hk e' ⟨h1, h2⟩ sub
  obtain ⟨i, -, r1, r2, -⟩ := line_read h ha k hk
  have al := lines_mem h (List.getElem_mem hk)
  have s1 := total_le (groupsOf C s.val) sub
  have s2 := total_le (wholesOf s.val) sub
  have s3 := total_le (joinsOf s.val) sub
  have s4 := total_le (fun K => K.count.val * K.form.products.val.length) ((List.sublist_append_right ..).trans sub)
  have r1 : Slice.index_usize a.rows.lines.deref k = ok i := by rw [← r1]; simp [Slice.index_usize, alloc.vec.Vec.index_usize]; rfl
  simp only [folds.counts_loop.body, e', bind_tc_ok, uncurry_apply_pair, r1, r2, alloc.vec.Vec.index_slice_index, lift, UScalar.eq_equiv, unwrap_val,
    total_append] at h1 h2 s1 s2 s3 ⊢
  obtain ⟨l, el⟩ : ∃ l, (lines C v)[k.val]'hk = l := ⟨_, rfl⟩
  simp only [el] at al s1 s2 s3 s4 ⊢
  simp only [show ∀ g, total g [l] = g l.2.1 from fun _ => by simp [total], groupsOf, wholesOf, joinsOf] at s1 s2 s3 s4 ⊢
  split
  swap
  · next c => exact (spec_ok _).2 ⟨_, rfl, by simp [c, h1], by simp [c, h2]⟩
  next c =>
  unfold folds.entries
  simp only [whole_eq, bind_tc_ok, decide_eq_true_eq, c, true_and, if_true] at s1 s2 s3 ⊢
  split
  · next w =>
    have d : l.2.1.dot = none := al.kind.elim (·.2.2.1) fun k => absurd w (h.laws.narrow _ k.1).1
    simp only [w, if_true, not_true, if_false, d, Option.elim_none, bind_assoc, bind_tc_ok, uncurry_apply_pair] at s1 s2 ⊢
    refine spec_bind (mul_ok h.words _ _ (by simp; omega)) fun x ex => spec_bind (add_ok h.words _ _ (by simp; omega)) fun g' eg => ?_
    simp only [vec_len_val, show (0#usize).val = 0 from rfl] at ex eg
    exact spec_bind (add_ok h.words _ _ (by omega)) fun n' en => (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, by dsimp only; omega⟩
  · next w =>
    simp only [w, if_true, not_false_eq_true, if_false, bind_assoc, bind_tc_ok, uncurry_apply_pair] at s1 s2 ⊢
    refine spec_bind (ceil_spec _ pk (by omega)) fun x ex => spec_bind (mul_ok h.words _ _ (by rw [ex, e]; simp; omega)) fun z ez => ?_
    rw [ex, e, vec_len_val] at ez
    exact spec_bind (joined_on h.words al) fun j ej => spec_bind (add_ok h.words _ _ (by omega)) fun g' eg =>
      spec_bind (add_ok h.words _ _ (by omega)) fun n' en => (spec_ok _).2 ⟨_, rfl, by dsimp only; omega, by dsimp only; omega⟩
/-- The whole lines come last. -/
theorem whole_last (h : OnTest C I u v) (s : ℕ) {k : ℕ} (hk : k < (lines C v).length) (c : ¬ IsWhole (lines C v)[k].2.1.ring) :
    prods s True ((lines C v).take k) = [] := by
  have ht := h.test.test.2.1
  have ring : ∀ j (hj : j < (lines C v).length), (lines C v)[j].2.1 = line v.P (Slots.order v.t)[j]! := fun j hj => by simp [lines, Slots.weighed]
  have lt : k < v.t.small.val.length := by
    by_contra n
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 n)
    rw [lines_length, Slots.order_length] at hk
    exact c (by rw [ring, (ht.whole _ (Slots.whole_mem (by omega))).2.1]; exact h.laws.shape.2.2.2.2.2.2.2.1)
  rw [prods, List.filter_eq_nil_iff.2, List.flatMap_nil]
  intro l hl
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_filter hl)
  rw [List.length_take] at hj
  rw [List.getElem_take, ring]
  simpa using (h.laws.narrow _ (ht.small _ (Slots.small_mem (by omega))).2.1).1

theorem side_spec (h : OnTest C I u v) {a} (ha : IsPublic C a v) (s : Usize) (left : Bool) (hs : Slots.lastsIn v.t s.val ≠ []) :
    folds.side I v.P v.t a.rows a.near.deref s left ⦃ r => IsSum C r (side C v left s.val) ∧ (side C v left s.val).Ok C v.toSeen ⦄ := by
  obtain ⟨⟨pk, hpk, epk⟩, p0, p8⟩ := h.laws.pack
  obtain ⟨t1, t2, t3⟩ := totals_lt h s.val
  have t4 : total mostOf (lines C v) < cap := by rw [total_lines]; exact h.test.size.2
  have ht := h.test.test.2.1
  have W := h.words
  have L := h.laws
  have := cap_eq
  have um := umax W
  have wl := weights_lt h
  have lw : a.rows.weights.val.length = v.w.length := Are.length ha.2.2.2.1
  have hn : List.Forall₂ (C.Are ·.val) a.near.deref.val (nears C v) := by rw [deref_val]; exact ha.2.2.2.2.2.1
  have all : ∀ l ∈ lines C v, AtLine C v.P l := fun _ => lines_mem h
  have lasts : v.t.lasts.val.length ≤ 2 ^ 32 := by
    have : (v.t.lasts.val.map (·.slot.val)).Subperm (List.range v.P.terms.slots.val) := List.Nodup.subperm (ht.lasts.1.imp ne_of_lt) fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact List.mem_range.2 (ht.lasts.2.2.2 y hy).1
    have := this.length_le
    have := (degree_of h.framed.terms).2
    have : 2 ^ degreeOf v.P.terms ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by rcases (degree_of h.framed.terms).1 with k | k | k <;> omega)
    simp only [List.length_map, List.length_range] at *; omega
  have e := side_eq h left s.val
  have S := @staged _ _ _ _ _ _ _ h _ hs
  dsimp only at e
  have cs := counts_spec h ha s pk epk
  obtain ⟨G, eG⟩ : ∃ G, total (groupsOf C s.val) (lines C v) = G := ⟨_, rfl⟩
  obtain ⟨n, en⟩ : ∃ n, total (wholesOf s.val) (lines C v) = n := ⟨_, rfl⟩
  obtain ⟨D, eD⟩ : ∃ D, total (joinsOf s.val) (lines C v) = D := ⟨_, rfl⟩
  rw [eG, en, eD] at e S cs
  rw [eG] at t1
  rw [en, eD] at t2
  let ρ := reach C v (C.pack * G) (n + D + 1)
  have pG : C.pack * G ≤ 256 * cap := Nat.mul_le_mul p8 t1.le
  unfold folds.side folds.side_loop0 folds.side_loop1 folds.side_loop2
  simp only [hpk, bind_tc_ok]
  refine spec_bind cs ?_
  rintro ⟨g, single⟩ ⟨e1, e2⟩
  refine spec_bind (sum_new W L) fun out ⟨ho, _⟩ => ?_
  simp only [uncurry_apply_pair]
  refine spec_bind (Pₘ := fun r => r.1 = v.t ∧ r.2.val = if G = 0 then 0 else 1 + v.t.split.toNat) ?_ ?_
  · simp only [UScalar.eq_equiv, e1, show (0#usize).val = 0 from rfl, lift, bind_tc_ok]
    split
    · exact (spec_ok _).2 ⟨rfl, rfl⟩
    · exact spec_bind (add_ok W _ _ (by cases v.t.split <;> simp)) fun i ei => (spec_ok _).2 ⟨rfl, by rw [ei]; cases v.t.split <;> simp⟩
  rintro ⟨_, early⟩ ⟨rfl, e3⟩
  have e3 : early.val = _ := e3
  refine spec_bind (ceil_spec g 8#usize (by simp)) fun size e4 => ?_
  have e4 : size.val = upto G 8 := e1 ▸ e4
  have S0 := S e3 e4 rfl
  refine spec_bind (Pₘ := fun r => r.val = if early.val = 2 then upto size.val 8 else size.val) ?_ fun kept e5 => ?_
  · by_cases c : early.val = 2
    swap
    · rw [if_neg c, if_neg (by scalar_tac)]; exact (spec_ok _).2 rfl
    rw [if_pos c, if_pos (by scalar_tac)]
    obtain ⟨s1, s2⟩ := S0.some
    refine spec_bind (near_at hn 1#usize (by simp [nears]; omega)) fun w hw => ?_
    have : w.len.val = 8 := by rw [vec_len_val, Are.length hw, nears_at (by simp; omega), nearAt_length]; exact s2 1 (by omega)
    exact this ▸ ceil_spec size _ (by omega)
  have S1 : Staged C v G (n + D + 1) early.val size.val kept.val := S e3 e4 e5
  have k1 : kept.val ≤ G := by
    have := upto_le G (show 0 < 8 by norm_num)
    have := upto_le size.val (show 0 < 8 by norm_num)
    split at e5 <;> omega
  have pk' := Nat.mul_le_mul_left C.pack k1
  refine spec_bind (table_spec W L hn (shape := ⟨early, size, kept⟩) S1 (ht.levels.1 ▸ ht.counts.1) single e2 (by omega) (by dsimp only; omega) left) fun tb hb => ?_
  have lt : tb.val.length = C.pack * kept.val + (n + D + 1) := by simpa [tableOf] using Are.length hb
  refine spec_bind (mul_ok W pk kept (by rw [epk]; omega)) fun i2 e6 => spec_bind (extend_spec' _ L.whole.clone _ _ (by simp; omega)) fun tb' et => ?_
  rw [epk] at e6
  have hb' : C.Are tb'.val (tableOf C v G (n + D + 1) early.val kept.val left ++ v.w) := et ▸ Are.append hb (by rw [deref_val]; exact ha.2.2.2.1)
  have l0 : (tableOf C v G (n + D + 1) early.val kept.val left).length = tb.len.val := by rw [vec_len_val, Are.length hb]
  have lf : (tableOf C v G (n + D + 1) early.val kept.val left ++ v.w).length < 2 ^ 58 := by rw [List.length_append, l0, vec_len_val]; omega
  have hf := tabled (C := C) (v := v) v.w lf
  have holds := fun k (hk : k ≤ v.w.length) => l0 ▸ holds_drop _ v.w hk lf
  generalize tableOf C v G (n + D + 1) early.val kept.val left ++ v.w = f at hb' lf hf holds
  have ll : a.rows.lines.len.val = (lines C v).length := by rw [len_nats ha.2.1, lines_length]
  let A (m : List (Weighed R)) := inTurn wideAt (prodTerms C left ρ) 0 (prods s.val False m) ++ inTurn wideAt (prodTerms C left ρ) (C.pack * G) (prods s.val True m)
  have lA : ∀ m, m.Sublist (lines C v) → (A m).length ≤ 257 * cap := fun m sub => by
    obtain ⟨u1, u2, -⟩ := sums_eq L s.val fun l hl => all l (sub.subset hl)
    have := (prods_ok h.toOn left ρ s.val False (fun l hl => all l (sub.subset hl)) 0).1
    have := (prods_ok h.toOn left ρ s.val True (fun l hl => all l (sub.subset hl)) (C.pack * G)).1
    have := Nat.mul_le_mul_left C.pack (eG ▸ total_le (groupsOf C s.val) sub : _ ≤ G)
    have := total_le (wholesOf s.val) sub
    simp only [A, List.length_append]; omega
  refine spec_bind (list_loop (lines C v) _ (fun m x => Fixed C x.1 ⟨A m, 0⟩ f ∧ (x.2.val[0]!).val = total (groupsOf C s.val) m ∧
    (x.2.val[1]!).val = C.pack * kept.val + total (wholesOf s.val) m) (fun x => x.1 = v.P ∧ Fixed C x.2.1 ⟨A (lines C v), 0⟩ f ∧
    (x.2.2.val[1]!).val = C.pack * kept.val + n) _ _ ll ⟨⟨ho.fill tb' hb' lf, hb'.2⟩, by simp [Array.make, total], by simp [Array.make, total, e6]⟩ ?_
    fun it it' x e hx => by simp only [folds.side_loop0.body, e, bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, rfl, hx.1, en ▸ hx.2.2⟩) ?_
  · rintro k it it' ⟨x, p⟩ hk e' ⟨h1, h2, h3⟩ sub
    obtain ⟨i, j, r1, r2, r3, r4, r5, -⟩ := line_read h ha k hk
    have al := all _ (List.getElem_mem hk)
    have wl := whole_last h s.val hk
    have s1 := total_le (groupsOf C s.val) sub
    have s2 := total_le (wholesOf s.val) sub
    have s4 := total_le (fun K => K.count.val * K.form.products.val.length) ((List.sublist_append_right ..).trans sub)
    have s5 := lA _ (List.take_sublist k.val _)
    obtain ⟨u1, u2, -⟩ := sums_eq L s.val fun l hl => all l (List.mem_of_mem_take (i := k.val) hl)
    simp only [folds.side_loop0.body, e', bind_tc_ok, uncurry_apply_pair, r1, r2, r3, alloc.vec.Vec.index_slice_index, lift, UScalar.eq_equiv, unwrap_val,
      total_append, A, prods_append, prods_one, inTurn_append, u1, u2, iff_false, iff_true, zero_add] at h1 h2 h3 s1 s2 s5 ⊢
    obtain ⟨l, el⟩ : ∃ l, (lines C v)[k.val]'hk = l := ⟨_, rfl⟩
    simp only [el] at al wl s1 s2 s4 r5 ⊢
    simp only [show ∀ g, total g [l] = g l.2.1 from fun _ => by simp [total], groupsOf, wholesOf] at s1 s2 s4 ⊢
    split
    swap
    · next c => exact (spec_ok _).2 ⟨_, rfl, by simpa [c, inTurn] using h1, by simpa [c] using h2, by simpa [c] using h3⟩
    next c =>
    simp only [c, true_and] at s1 s2 ⊢
    refine spec_bind (Proof.Trace.from_spec _ j (by omega)) fun w ew => spec_bind (add_ok W _ j (by rw [vec_len_val]; omega)) fun z ez => ?_
    refine spec_bind (add_products_spec W L hn (shape := ⟨early, size, kept⟩) S1 hf t1 h1 al (by rw [ew, r5]; exact Are.drop ha.2.2.2.1 _) z
      (by rw [ez, r5]; exact holds _ r4) p h3 (by split <;> simp only [*, if_true, not_false_eq_true] at s1 s2 <;> omega) (by dsimp only; omega)) ?_
    rintro ⟨x', p'⟩ ⟨g1, g2, g3⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    by_cases w : IsWhole l.2.1.ring
    · simp only [w, if_true, not_true, if_false, inTurn, List.append_nil, List.append_assoc] at g1 g2 g3 ⊢
      exact ⟨g1, by omega, by omega⟩
    · simp only [w, if_true, not_false_eq_true, if_false, inTurn, List.append_nil, wl w, h2] at g1 g2 g3 ⊢
      exact ⟨g1, by omega, by omega⟩
  rintro ⟨_, o1, p⟩ ⟨rfl, h1, h2⟩
  have s0 := lA _ (List.Sublist.refl _)
  refine spec_bind (pair_at p).1.2 fun next en' => ?_
  let B (m : List (Weighed R)) := inTurn dotSize (dotTerms C v left ρ) (C.pack * G + n) (dotsOf C s.val m)
  refine spec_bind (list_loop (lines C v) _ (fun m x => Fixed C x.1 ⟨A (lines C v) ++ B m, 0⟩ f ∧ x.2.val = C.pack * kept.val + (n + total (joinsOf s.val) m))
    (fun x => Fixed C x.1 ⟨A (lines C v) ++ B (lines C v), 0⟩ f ∧ x.2.val = C.pack * kept.val + (n + D)) _ _ ll
    ⟨by simpa [B, dotsOf, inTurn] using h1, en' ▸ h2⟩ ?_ fun it it' x e hx => by
      simp only [folds.side_loop1.body, e, bind_tc_ok]; exact (spec_ok _).2 ⟨_, rfl, eD ▸ hx⟩) ?_
  · rintro k it it' ⟨x, nx⟩ hk e' ⟨h1, h2⟩ sub
    obtain ⟨i, j, r1, r2, r3, r4, r5, -⟩ := line_read h ha k hk
    have al := all _ (List.getElem_mem hk)
    have s1 := total_le (joinsOf s.val) sub
    have s2 := (dots_ok h.toOn left ρ s.val (fun l hl => all l (sub.subset hl)) (C.pack * G + n)).1.trans (total_le mostOf sub)
    obtain ⟨-, -, u3⟩ := sums_eq L s.val fun l hl => all l (List.mem_of_mem_take (i := k.val) hl)
    simp only [folds.side_loop1.body, e', bind_tc_ok, uncurry_apply_pair, r1, r2, r3, alloc.vec.Vec.index_slice_index, lift, UScalar.eq_equiv, unwrap_val,
      total_append, B, dotsOf_append, dotsOf_one, inTurn_append, u3, hpk, List.length_append] at h1 h2 s1 s2 ⊢
    obtain ⟨l, el⟩ : ∃ l, (lines C v)[k.val]'hk = l := ⟨_, rfl⟩
    simp only [el] at al s1 s2 r5 ⊢
    simp only [show ∀ g, total g [l] = g l.2.1 from fun _ => by simp [total], joinsOf] at s1 ⊢
    cases d : l.2.1.dot with
    | none => exact (spec_ok _).2 ⟨_, rfl, by simpa [inTurn] using h1, by simpa using h2⟩
    | some d' =>
      dsimp only
      split
      swap
      · exact (spec_ok _).2 ⟨_, rfl, by simpa [inTurn] using h1, by simpa using h2⟩
      next c =>
      simp only [c, d, if_true, Option.elim_some, Option.map_some, Option.toList_some, inTurn, List.append_nil, add_assoc] at s1 s2 ⊢
      refine spec_bind (Dots.checked_read W d' pk (al.ok.2.1 d' d).1.2.1.sizes.2.2.1.2) ?_
      rintro ⟨_, own⟩ ⟨rfl, -⟩
      rw [epk]
      refine spec_bind (add_ok W _ j (by rw [vec_len_val]; omega)) fun z ez => ?_
      refine spec_bind (add_dot_spec W L (shape := ⟨early, size, kept⟩) hf h.framed rfl h1 al d z nx (by rw [ez, r5]; exact holds _ r4) h2 (by omega)
        (by simp only [List.length_append, ρ] at s2 ⊢; omega)) fun x' hx => spec_bind (joined_on W al) fun y ey => ?_
      rw [d, Option.elim_some] at ey
      exact spec_bind (add_ok W _ _ (by omega)) fun nx' en => (spec_ok _).2 ⟨_, rfl, by rwa [List.append_assoc] at hx, by dsimp only; omega⟩
  rintro ⟨o2, next⟩ ⟨h1, h2⟩
  obtain ⟨b1, b2⟩ := dots_ok h.toOn left ρ s.val all (C.pack * G + n)
  let E (a : Last) : List (At × R) := if left ∧ a.slot.val = s.val then [(At.lane a.mask.val 0, ρ (C.pack * G + (n + D)))] else []
  have eE : (if left then (Slots.lastsIn v.t s.val).map fun a => (At.lane a.mask.val 0, ρ (C.pack * G + (n + D))) else []) = v.t.lasts.val.flatMap E := by
    cases left
    · simp [E]
    · simp only [E, true_and, if_true, Slots.lastsIn, ← flat_if, List.map_eq_flatMap]
  have lE := flatMap_le (l := v.t.lasts.val) (g := E) (n := 1) fun a _ => by simp only [E]; split <;> simp
  rw [eE] at e
  refine sum_loop v.t.lasts.val E (fun c _ => c) (fun _ x y => Fixed C x y f) _ _ _ _ _ (by simp) h1 (by simp only [List.length_append, B]; omega) ?_ ?_
  · intro k it it' x y hk e' hx hb
    obtain ⟨_, ek, rfl⟩ := spec_imp_exists (vec_get _ k hk)
    simp only [folds.side_loop2.body, e', bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index, ek, E, Bool.and_eq_true, decide_eq_true_eq,
      UScalar.eq_equiv] at hb ⊢
    split
    swap
    · exact (spec_ok _).2 ⟨_, rfl, by simpa using hx⟩
    next c =>
    have := hf.len
    refine spec_bind (vec_is (hx.2 ▸ hx.1.1.table) next (by rw [← List.length_map (f := C.el), hx.2]; dsimp only at h2; omega)) fun t ht => ?_
    rw [show next.val = _ from h2, hf.whole _ (by omega)] at ht
    exact spec_bind (hx.lane W L _ 0#usize ht (by simpa [c] using hb)) fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
  · intro it it' x e' hx
    simp only [folds.side_loop2.body, e', bind_tc_ok]
    rw [foldl_same] at hx
    refine (spec_ok _).2 ⟨_, rfl, e ▸ hx.1.1, e ▸ ⟨by simp only [A, ρ, List.length_append] at s0 b1 ⊢; omega, fun x hx => ?_⟩⟩
    simp only [List.mem_append] at hx
    rcases hx with ((hx | hx) | hx) | hx
    exacts [(prods_ok h.toOn left ρ s.val False all _).2 x hx, (prods_ok h.toOn left ρ s.val True all _).2 x hx, b2 x hx, by
      obtain ⟨y, y1, y2⟩ := List.mem_flatMap.1 hx
      obtain ⟨w1, w2, w3⟩ := (ht.lasts.2.2.2 y y1).2.1
      rw [List.mem_singleton.1 (List.mem_ite_nil_right.1 y2).2]
      exact ⟨w1, by rw [w3]; exact Nat.one_pos, by rw [w2]; rfl⟩]

end Refine.SeedEngineFirm.Dispute
