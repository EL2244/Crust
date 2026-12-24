import NistP.GoSmall.Trace.Link.Tables
/-! # The primitives of the fields for vector code -/
namespace NistP.GoSmall.Trace.Link
open Isa NistP.GoSmall.Words
set_option exponentiation.threshold 600
variable {F : Forms} {C : Curve} {h : Pair C F} {R : C.S} {Q : C.Point} {sh : Sums} {Φ : Call → St (impl h true) → Option (St (impl h true))}

theorem take_span {a n k} (hk : k ≤ n) (m : ℕ → W) : ((span a n).map m).take k = (span a k).map m := by
  simp [span, ← List.map_take, List.take_range, Nat.min_eq_left hk]
theorem rep_vec {c x v} (hc : c / 16 = 1) : rep F C.p c x v ↔ F.vec.Holds C.p c x v := by rw [rep, if_pos hc]
theorem in_span {l n k i} (h : i ∈ span l n) : i ∈ span l k ∨ i ∈ span (l + k) (n - k) := by
  simp only [span, List.mem_map, List.mem_range] at *
  obtain ⟨j, hj, rfl⟩ := h
  by_cases c : j < k; exacts [.inl ⟨j, c, rfl⟩, .inr ⟨j - k, by omega, by omega⟩]

theorem meets_split {k : Call} {l n v} (n0 : k.count = 0) (sv : Small v) (mv : v ∈ k.args) (le : F.vec.planes ≤ n)
    (ha : ∀ known a, F.act known k = some a → a = { lanes := [(⟨span l F.vec.planes, F.vec.cut⟩, .cast "set" [v])], junk := span (l + F.vec.planes) (n - F.vec.planes) })
    (B : Behaves Φ k ⟨.split n, [.cells (span l n), .words v], [span l n], 0, span (l + F.vec.planes) (n - F.vec.planes)⟩) : Meets (impl h true) (ideal C R Q sh) Φ k := by
  refine meets_cells n0 B fun known a ι ν s e b => ?_
  obtain rfl := ha _ _ e
  obtain ⟨x, en, lt⟩ := set_known (b.lanes _ _ _ (.inl List.mem_cons_self))
  obtain ⟨e1, l9⟩ := number (C := C) b.data mv sv en
  refine ⟨rfl, trivial, fun m r => ⟨List.forall_mem_singleton.2 ?_, fun i h1 h2 c => ?_⟩⟩
  · simp only [Elem.value, Ideal.cast, List.map, en, ideal, gives, List.getD_cons_zero, List.headD_cons]
    simp only [Rel.holds, Rel.flat, List.map, In.read, e1, List.flatten_cons, List.flatten_nil, List.append_nil] at r
    have := r _ _ rfl (length_span ..) ⟨length_nine _, by rw [val_nine l9]; exact lt⟩
    rw [take_span le, val_nine l9] at this
    exact (rep_vec h.fine.cut.1).2 this
  · exact c.elim (absurd · h1) fun c => (in_span (by simpa using c)).elim (absurd · (h2 _ List.mem_cons_self)) (absurd · h1)

theorem meets_weave {k : Call} {σ a n x y order} (n1 : k.count = 1) (e0 : F.vec.first = 0)
    (pl : ∀ i < List.length order, ∀ z < 2, (F.vec.place 1 n i z).all (· < n) ∧ (inPlanes F.vec.planes F.vec.stride 0 ((if z = 1 then y else x) + order.getD i 0) 0).cells.all (· < F.vec.size))
    (ha : ∀ known c, F.act known k = some c → c = { outs := [.table 1 n ((List.range order.length).flatMap fun i => [x, y].map fun o => (inPlanes F.vec.planes F.vec.stride F.vec.first (o + order.getD i 0) F.vec.stored).moved σ)]
                                                    junk := span a n })
    (B : Behaves Φ k ⟨.weave x y order, [.cells ((List.range F.vec.size).map σ)], [], n, span a n⟩) : Meets (impl h true) (ideal C R Q sh) Φ k := by
  intro known c ι ν s e b
  obtain rfl := ha _ _ e
  obtain ⟨t, res, e, q, fr, len, out, old⟩ := B s trivial
  obtain ⟨w, rfl⟩ := one_res (len.trans n1)
  refine ⟨t, e, by simp, fun i c _ => fr i c (by simp), fun j o ho => ?_, old⟩
  match j, ho with
  | 0, ho =>
    cases ho
    rw [(out 0 one_pos).2]
    refine ⟨le_rfl, (out 0 one_pos).1, fun j hj => ?_⟩
    have fl : ((List.range order.length).flatMap fun i => [x, y].map fun o => (inPlanes F.vec.planes F.vec.stride F.vec.first (o + order.getD i 0) F.vec.stored).moved σ) =
        (List.range (2 * order.length)).map fun j => (inPlanes F.vec.planes F.vec.stride F.vec.first ((if j % 2 = 1 then y else x) + order.getD (j / 2) 0) F.vec.stored).moved σ := by
      generalize order.length = e
      induction e with
      | zero => rfl
      | succ e ih => rw [List.range_succ, List.flatMap_append, ih, Nat.mul_succ, List.range_succ, List.range_succ]; simp [Nat.mul_add_div, Nat.mul_add_mod]
    have s0 := b.srcs
    simp only [List.flatMap_nil, List.flatMap_singleton, Out.srcs, List.nil_append, fl, List.forall_mem_map, List.mem_range] at s0
    simp only [fl, List.length_map, List.length_range] at hj
    have p := pl (j / 2) (by omega) (j % 2) (by omega)
    simp only [List.all_eq_true, decide_eq_true_eq] at p
    refine ⟨p.1, ?_⟩
    simp only [Rel.holds, Rel.flat, List.map, In.read, List.flatten_cons, List.flatten_nil, List.append_nil, List.nil_append] at q
    obtain ⟨u, -, q⟩ := q
    simp only [fl, List.getElem_map, List.getElem_range, ZMod.natCast_zmod_val, if_true, List.getElem_cons_zero, q _ (show j / 2 < _ by omega) _ (show j % 2 ≤ 1 by omega)]
    refine Eq.mpr (congrArg (rep F C.p F.vec.stored · _) ?_) (s0 j hj)
    simp only [Src.moved, e0, List.map_map]
    exact List.map_congr_left fun i hi => by have := p.2 i hi; simp [List.getElem?_append_left, this]

theorem meets_merge {k : Call} {l n} (n1 : k.count = 1) (le : F.vec.planes ≤ n)
    (ha : ∀ known a, F.act known k = some a → a = { outs := [.get ⟨span l F.vec.planes, 16⟩], junk := span l n })
    (B : Behaves Φ k ⟨.merge n, [.cells (span l n)], [], 9, span l n⟩) : Meets (impl h true) (ideal C R Q sh) Φ k := by
  intro known a ι ν s e b
  obtain rfl := ha _ _ e
  obtain ⟨t, res, e, q, fr, len, out, old⟩ := B s trivial
  obtain ⟨y, rfl⟩ := one_res (len.trans n1)
  refine ⟨t, e, by simp, fun i c _ => fr i c (by simp), fun j o ho => ?_, old⟩
  match j, ho with
  | 0, ho =>
    cases ho
    rw [(out 0 one_pos).2]
    refine nine_is (F := F) (C := C) (lanes := true) (out 0 one_pos).1 ?_
    have ha := (rep_vec (F := F) (C := C) (c := Src.cls ⟨span l F.vec.planes, 16⟩) (by decide : 16 / 16 = 1)).1 (b.srcs ⟨span l F.vec.planes, 16⟩ (by simp [Out.srcs]))
    simp only [Rel.holds, Rel.flat, List.map, In.read, List.flatten_cons, List.flatten_nil, List.append_nil, List.cons_append, List.nil_append] at q
    have := q _ (length_span ..) ((take_span le _).symm ▸ ha)
    rw [List.take_of_length_le (show y.length = 9 from (out 0 one_pos).1).le] at this
    rw [List.getElem_cons_zero, ← ZMod.val_cast_of_lt this.1.2, this.2]

theorem signed (n : ℕ) (a : C.F) (y : ℕ) : (if y = 1 ∧ n % 2 = 1 then -a else a) = if y = 1 then (if n % 2 = 1 then -1 else 1) * a else a := by split_ifs <;> simp_all

theorem meets_entry {k : Call} {x y n t len d} (n0 : k.count = 0) (p0 : 0 < F.vec.planes) (le : F.vec.planes ≤ n) (small : len < 2 ^ 32) (whole : len % (2 * F.vec.planes) = 0) (mt : .tab t 0 len ∈ k.args) (sd : Small d) (md : d ∈ k.args)
    (ha : ∀ known a, F.act known k = some a → a = { lanes := [(⟨span x F.vec.planes, F.vec.stored⟩, .cast "pick.x" [.tab t 0 len, d]), (⟨span y F.vec.planes, 16⟩, .cast "pick.n" [.tab t 0 len, d])]
                                                    junk := span (x + F.vec.planes) (n - F.vec.planes) ++ span (y + F.vec.planes) (n - F.vec.planes), needs := [("length", [.tab t 0 0, .int len])] })
    (B : Behaves Φ k ⟨.entry n len, [.cells (span x n), .cells (span y n), .table t 0 len, .word d], [span x n, span y n], 0, []⟩) : Meets (impl h true) (ideal C R Q sh) Φ k := by
  refine meets_cells n0 B fun known a ι ν s e b => ?_
  obtain rfl := ha _ _ e
  have p := b.lanes _ _ _ (.inl List.mem_cons_self)
  have hl : (ι t)[1]? = some len := b.needs _ List.mem_cons_self
  obtain ⟨u, en⟩ : ∃ n, d.ideal ι = [n] := look_known (by simp) p
  obtain ⟨hx, -⟩ := number (C := C) b.data md sd en
  simp only [List.map, ideal_tab, en, ideal] at p
  have k := b.data t (.inr ⟨0, len, mt⟩)
  obtain ⟨l0, in1, r1⟩ := entry 1 (by decide) k p.1 (by decide) p.2 hl
  obtain ⟨-, -, r0⟩ := entry 0 (by decide) k p.1 (by decide) p.2 hl
  have lt := h.fine.entries _ _ _ in1 p0
  have nn : (BitVec.ofNat 64 u).toNat = u := Nat.mod_eq_of_lt (by have := Nat.div_le_self len (2 * F.vec.planes); omega)
  have inp : ([In.cells (span x n), .cells (span y n), .table t 0 len, .word d].map (·.read s.mem s.env)).flatten =
      ((span x n).map s.mem ++ (span y n).map s.mem) ++ (s.env t).asTable ++ [BitVec.ofNat 64 u] := by simp [In.read, hx, ← l0]
  have la : ((span x n).map s.mem ++ (span y n).map s.mem).length = 2 * n := by simp [span, two_mul]
  generalize (span x n).map s.mem ++ (span y n).map s.mem = A at *
  refine ⟨rfl, ?_, fun m r => ⟨?_, fun i h1 h2 c => ?_⟩⟩
  · simp only [Rel.pre, inp, Named, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero whole)]
    exact ⟨by simp [la, l0]; omega, by rw [show 2 * n + len = (A ++ (s.env t).asTable).length by simp [la, l0]]; simpa [nn] using lt⟩
  · simp only [Rel.holds, Rel.flat, inp] at r
    have r := r _ _ _ rfl la l0
    simp only [nn, List.map, List.flatten_cons, List.flatten_nil, List.append_nil] at r
    have a0 := r 0 (by decide) _ ((rep_vec h.fine.cut.2).1 r0)
    have a1 := r 1 le_rfl _ ((rep_vec h.fine.cut.2).1 r1)
    rw [one_mul, List.drop_left' (length_span ..), take_span le, signed, if_pos rfl, if_pos rfl] at a1
    rw [zero_mul, List.drop_zero, List.take_append_of_le_length (by rwa [length_span]), take_span le, if_neg (by simp), if_neg (by simp)] at a0
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Elem.value, Ideal.cast, List.map, ideal_tab, en, ideal, gives,
      List.getD_cons_zero, List.headD_cons, ZMod.natCast_zmod_val]
    exact ⟨(rep_vec h.fine.cut.2).2 a0, a1⟩
  · simp only [List.not_mem_nil, false_or, List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append, not_or] at c h1
    exact c.elim (fun c => (in_span c).elim (absurd · (h2 _ List.mem_cons_self)) (absurd · h1.1))
      fun c => (in_span c).elim (absurd · (h2 _ (List.mem_cons_of_mem _ List.mem_cons_self))) (absurd · h1.2)

theorem meets_look {k : Call} {σ t len off ds nums} {c : Scan} (n0 : k.count = 0) (hc : F.vec.scan len off (List.length ds) nums = some c) (sm : ∀ d ∈ ds, Small d ∧ d ∈ k.args) (mt : ∃ o n, .tab t o n ∈ k.args)
    (ha : ∀ known a, F.act known k = some a → a = { lanes := c.lanes.map fun x => (x.1.moved σ, .cast (if x.2.2 = 1 then "scan.n" else "scan.x") [.tab t 0 0, ds.getD x.2.1 (.items 0)])
                                                    junk := c.junk.map σ, needs := [("length", [.tab t 0 0, .int len])] })
    (B : Behaves Φ k ⟨.look len off ds.length nums, .table t 0 len :: ds.map .word, c.lanes.map (·.1.cells.map σ), 0, c.junk.map σ⟩) : Meets (impl h true) (ideal C R Q sh) Φ k := by
  refine meets_cells n0 B fun known a ι ν s e b => ?_
  obtain rfl := ha _ _ e
  have hl : (ι t)[1]? = some len := b.needs _ List.mem_cons_self
  have k := b.data t (.inr mt)
  obtain ⟨p0, sc⟩ := h.fine.scans _ _ _ _ _ hc
  refine ⟨rfl, trivial, fun m r => ⟨List.forall_mem_map.2 fun x hx => ?_, fun i h1 h2 q => ?_⟩⟩
  · obtain ⟨c1, c2, c3⟩ := sc x hx
    have p := b.lanes _ _ _ (.inl (List.mem_map_of_mem hx))
    rw [getD_get _ _ c2] at p ⊢
    obtain ⟨u, en⟩ : ∃ n, ds[x.2.1].ideal ι = [n] := look_known (by split <;> simp) p
    obtain ⟨hu, -⟩ := number (C := C) b.data (sm _ (List.getElem_mem c2)).2 (sm _ (List.getElem_mem c2)).1 en
    simp only [List.map, ideal_tab, en, ideal] at p
    have p : (ι t).head? = some 1 ∧ 3 + 2 * (u % 2 ^ 15 / 2) < (ι t).length := by split at p <;> exact p
    obtain ⟨l0, in1, -⟩ := entry 1 (by decide) k p.1 le_rfl p.2 hl
    obtain ⟨-, -, r0⟩ := entry x.2.2 (by omega) k p.1 le_rfl p.2 hl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have dg : ((List.map (fun x : In => x.read s.mem s.env) (ds.map In.word)).flatten.getD c.lanes[i].2.1 0).toNat % 2 ^ 15 = u % 2 ^ 15 := by
      simp only [List.map_map, Function.comp_def, In.read, ← List.flatMap_def, ← List.map_eq_flatMap]
      rw [getD_get _ _ (by simpa using c2), List.getElem_map, hu, BitVec.toNat_ofNat]; omega
    have := r c _ _ hc rfl (by simp [In.read, l0]) i _ (List.getElem?_eq_getElem hi)
    simp only [dg] at this
    simp only [In.read, List.drop_zero, List.take_of_length_le l0.le] at this
    have := this (h.fine.entries _ _ _ in1 p0) _ ((rep_vec h.fine.cut.2).1 r0)
    rw [getD_get _ _ (by simpa using hi), List.getElem_map, List.getElem_map, signed, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 15)] at this
    refine (rep_vec c1).2 ?_
    simp only [Src.moved, List.map_map] at this ⊢
    rcases (by omega : c.lanes[i].2.2 = 0 ∨ c.lanes[i].2.2 = 1) with y | y <;>
      simpa only [y, zero_ne_one, if_true, if_false, Elem.value, Ideal.cast, List.map, ideal_tab, en, ideal, gives, List.getD_cons_zero, List.headD_cons, ZMod.natCast_zmod_val] using this
  · rcases q with q | q
    · exact absurd q h1
    · obtain ⟨_, a, q⟩ := List.mem_flatten.1 q
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 a
      exact absurd q (h2 _ (List.mem_map_of_mem hx))

theorem srcs_moved (σ) (e : Elem) : (e.moved σ).srcs = e.srcs.map (·.moved σ) := by cases e <;> simp [Elem.moved, Elem.srcs]
theorem value_moved {p σ D ι D' ι'} (ν : Src → ZMod p) {e : Elem} (a : arithmetic e) : (e.moved σ).value D ι ν = e.value D' ι' fun x => ν (x.moved σ) := by
  cases e <;> first | rfl | (cases a; done) | simp [Elem.moved, Elem.value, Function.comp_def]

theorem meets_unit {k : Call} {σ u l} {t : Task} (n0 : k.count = 0) (ht : F.vec.task u (fun _ => 0) l = some t)
    (ha : ∀ known a, F.act known k = some a → ∃ kn t', (∀ i, kn i / 16 = 1) ∧ F.vec.task u kn l = some t' ∧ a = t'.act σ)
    (B : Behaves Φ k ⟨.unit u l, [.cells (t.sources.map σ)], t.lanes.map (·.1.cells.map σ), 0, t.junk.map σ⟩) : Meets (impl h true) (ideal C R Q sh) Φ k := by
  refine meets_cells n0 B fun known a ι ν s e b => ?_
  obtain ⟨kn, t', k1, k2, rfl⟩ := ha _ _ e
  have st := h.fine.steady u kn l
  simp only [k2, ht, Option.map_some, Option.some.injEq, cellsOf, Prod.mk.injEq] at st
  have pl := h.fine.plain _ _ _ _ k1 k2
  have so : t'.sources = t.sources := by
    have := congrArg (fun x : List (List ℕ × List (List ℕ)) => (x.flatMap (·.2)).flatten) st.1
    simpa [Task.sources, List.flatMap_map, List.flatMap_def, List.map_flatten, Function.comp_def] using this
  have ce : t'.lanes.map (·.1.cells) = t.lanes.map (·.1.cells) := by simpa [Function.comp_def] using congrArg (List.map Prod.fst) st.1
  refine ⟨rfl, trivial, fun m r => ⟨List.forall_mem_map.2 fun x hx => ?_, fun i h1 h2 q => ?_⟩⟩
  · obtain ⟨m0, m1, e0, e1, does⟩ := r t ht ⟨s.mem ∘ σ, by simp [In.read]⟩
    have e0 : ∀ i ∈ t'.sources, s.mem (σ i) = m0 i := by simpa [In.read, so] using e0
    have e1 : ∀ x ∈ t'.lanes, (x.1.cells.map σ).map m = x.1.cells.map m1 := by
      have : (t.lanes.map (·.1.cells)).map (fun c => (c.map σ).map m) = (t.lanes.map (·.1.cells)).map (·.map m1) := by simpa [Function.comp_def] using e1
      rw [← ce] at this; simpa using this
    have := does kn t' k2 (fun x => ν (x.moved σ)) (fun y hy => ?_) (fun y c l j hy => ?_) x hx
    · rw [← e1 x hx, ← value_moved ν (pl x hx).1] at this
      exact (rep_vec ((pl x hx).2 _ List.mem_cons_self)).2 this
    · obtain ⟨z, hz, hy'⟩ := List.mem_flatMap.1 hy
      have := (rep_vec (c := y.cls) ((pl z hz).2 _ (List.mem_cons_of_mem _ hy'))).1 (b.srcs (y.moved σ)
        (List.mem_append_left _ (List.mem_flatMap.2 ⟨_, List.mem_map_of_mem hz, srcs_moved .. ▸ List.mem_map_of_mem hy'⟩)))
      rwa [show (y.moved σ).cells.map s.mem = y.cells.map m0 by
        simp only [Src.moved, List.map_map]; exact List.map_congr_left fun i hi => e0 i (List.mem_flatMap.2 ⟨y, hy, hi⟩)] at this
    · simpa [Function.comp_def] using b.equal _ c (l.map (·.moved σ)) j (List.mem_map.2 ⟨_, hy, rfl⟩)
  · rcases q with q | q
    · exact absurd (show i ∈ t'.junk.map σ from st.2 ▸ q) h1
    · obtain ⟨_, a, q⟩ := List.mem_flatten.1 q
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 a
      obtain ⟨y, hy, e⟩ := List.mem_map.1 (show x.1.cells ∈ t'.lanes.map (·.1.cells) from ce ▸ List.mem_map_of_mem hx)
      exact absurd (show i ∈ y.1.cells.map σ from e ▸ q) (h2 _ (List.mem_map_of_mem hy))

theorem space_cells {V : Vector} {l σ r} (e : V.space l = some (σ, r)) : l.any (· matches .cell _ | .cells ..) ∧ ∀ x ∈ r, x ∈ l := by
  simp only [Vector.space] at e
  split at e <;> obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e <;> split at e <;> simp only [Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at e <;>
    obtain ⟨-, -, rfl⟩ := e
  exacts [⟨by simp, fun x hx => List.mem_cons_of_mem _ (List.mem_of_mem_drop hx)⟩, ⟨by simp, fun x hx => List.mem_of_mem_drop hx⟩]

theorem looked_in {V : Vector} {r t len off ds nums} (e : V.looked r = some (t, len, off, ds, nums)) : (∀ d ∈ ds, d ∈ r) ∧ ∃ o n, .tab t o n ∈ r := by
  simp only [Vector.looked] at e
  split at e; swap; · cases e
  rename_i k b hb
  have sub (x) (hx : x ∈ b) : x ∈ r := (List.dropWhile_sublist _).subset (hb ▸ List.mem_cons_of_mem _ hx)
  split at e; swap; · cases e
  rename_i o n _ hp
  obtain ⟨_, -, ⟨⟩⟩ := Option.map_eq_some_iff.1 e
  refine ⟨fun d hd => sub d (List.mem_of_mem_take hd), off, n, ?_⟩
  rw [List.partition_eq_filter_filter, Prod.mk.injEq] at hp
  exact (List.mem_append.1 (List.mem_of_mem_filter (hp.1 ▸ List.mem_cons_self))).elim (fun c => (List.takeWhile_sublist _).subset c) fun c => sub _ (List.mem_of_mem_drop c)

theorem halves_in {l x n y t d} (e : halves l = [.cells x n, y, t, d]) : (∃ a k, .cells a k ∈ l) ∧ t ∈ l ∧ d ∈ l := by
  unfold halves at e; split at e <;> cases e <;> exact ⟨⟨_, _, List.mem_cons_self⟩, by simp, by simp⟩

theorem meets_vector {lanes} {Φ : Call → St (impl h lanes) → Option (St (impl h lanes))} {k P} (n : k.name ∈ F.vec.names) (e : vector F lanes k = some P) (B : Behaves Φ k P) :
    Meets (impl h lanes) (ideal C R Q sh) Φ k := by
  have own {l} (c : (if k.args.take F.vec.tag.length = F.vec.tag then k.args.drop F.vec.tag.length else []) = l) (x) (hx : x ∈ l) : x ∈ k.args := by
    subst c; split at hx; exacts [List.mem_of_mem_drop hx, nomatch hx]
  have act {known a x} (hx : x ∈ k.args) (c : x matches .cells ..) (e : F.act known k = some a) : F.vec.act known k = some a :=
    act_vec h n (List.any_eq_true.2 ⟨x, hx, by cases x <;> first | rfl | cases c⟩) e
  simp only [vector] at e
  cases lanes; · cases e
  simp only [Bool.not_true, Bool.false_eq_true, if_false] at e
  split at e
  · rename_i v; split at e; swap; · cases e
    rename_i w
    obtain ⟨⟨a, b, c⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    refine meets_split a b (own w _ (by simp)) c (fun _ _ q => ?_) B
    have q := act (own w _ List.mem_cons_self) rfl q
    rw [Vector.act, if_neg (not_not.2 n), if_pos v, w] at q
    exact (Option.some.inj q).symm
  split at e
  · rename_i u v; split at e; swap; · cases e
    rename_i w
    obtain ⟨⟨a, c⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    refine meets_merge a c (fun _ _ q => ?_) B
    have q := act (own w _ List.mem_cons_self) rfl q
    rw [Vector.act, if_neg (not_not.2 n), if_neg u, if_pos v, w] at q
    exact (Option.some.inj q).symm
  split at e
  · rename_i u u' v; split at e; swap; · cases e
    rename_i w
    obtain ⟨⟨a, b, c, d, sd, wh⟩, ⟨⟩⟩ := Option.ite_none_right_eq_some.1 e
    obtain ⟨⟨_, _, m0⟩, m1, m2⟩ := halves_in w
    refine meets_entry a b c d wh (own rfl _ m1) sd (own rfl _ m2) (fun _ _ q => ?_) B
    have q := act (own rfl _ m0) rfl q
    rw [Vector.act, if_neg (not_not.2 n), if_neg u, if_neg u', if_pos v, w] at q
    exact (Option.some.inj (Option.ite_none_right_eq_some.1 q).2).symm
  rename_i u1 u2 u3
  obtain ⟨u4, e⟩ := Option.ite_none_left_eq_some.1 e
  split at e
  · rename_i v
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.exists] at e
    obtain ⟨σ, r, e1, a, m, x, y, o, e2, ⟨c1, -, -, -, -, c2, c3⟩, rfl⟩ := e
    refine meets_weave c1 c2 c3 (fun _ _ q => ?_) B
    have q := act_vec h n (space_cells e1).1 q
    rw [Vector.act, if_neg (not_not.2 n), if_neg u1, if_neg u2, if_neg u3, if_neg u4, if_pos v] at q
    simpa only [e1, e2, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, eq_comm, span] using q
  rename_i uw
  obtain ⟨u6, e⟩ := Option.ite_none_left_eq_some.1 e
  rw [not_not] at u6
  split at e <;> rename_i u5 <;> simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.exists] at e
  · obtain ⟨σ, r, e1, t, len, off, ds, nums, e2, c, e3, sm, rfl⟩ := e
    have s := space_cells e1
    have l := looked_in e2
    refine meets_look u6 e3 (fun d hd => ⟨List.all_eq_true.1 sm d hd, s.2 _ (l.1 d hd)⟩) (l.2.imp fun _ x => x.imp fun _ => s.2 _) (fun _ _ q => ?_) B
    have q := act_vec h n s.1 q
    rw [Vector.act, if_neg (not_not.2 n), if_neg u1, if_neg u2, if_neg u3, if_neg u4, if_neg uw, if_pos u5] at q
    simpa only [e1, e2, e3, Option.bind_eq_bind, Option.bind_some, Option.some.injEq, eq_comm] using q
  · obtain ⟨σ, r, e1, u, e2, l, e3, t, e4, rfl⟩ := e
    refine meets_unit u6 e4 (fun known _ q => ?_) B
    have q := act_vec h n (space_cells e1).1 q
    rw [Vector.act, if_neg (not_not.2 n), if_neg u1, if_neg u2, if_neg u3, if_neg u4, if_neg uw, if_neg u5] at q
    simp only [e1, e2, e3, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.some.injEq] at q
    obtain ⟨t', a, rfl⟩ := q
    exact ⟨_, t', fun i => by split <;> simp [*], a, rfl⟩

end NistP.GoSmall.Trace.Link
