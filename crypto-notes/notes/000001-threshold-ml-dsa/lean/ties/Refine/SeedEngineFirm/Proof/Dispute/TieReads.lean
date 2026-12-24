import Refine.SeedEngineFirm.Proof.Dispute.TieSums
/-! # The answers in step 5 of the search -/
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
variable {a : walk.Walk T} {W : Walk R} {O : Type} {J : Outer O} {o : O} {d : walk.Desk} {x : Slice (Option (alloc.vec.Vec U8))} {y : List Bytes}
variable {P : Plan}

theorem sum_zip {α : Type} [Inhabited α] (l : List α) (p : α → Prop) [DecidablePred p] (f : ℕ → R) :
    ((l.zipIdx.filter fun a => p a.1).map fun a => f a.2).sum = ∑ i ∈ range l.length, if p l[i]! then f i else 0 := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    rw [List.zipIdx_append, List.filter_append, List.map_append, List.sum_append, ih, List.length_append, List.length_singleton, sum_range_succ]
    congr 1
    · exact sum_congr rfl fun i hi => by simp [List.getElem?_append_left (mem_range.1 hi)]
    · by_cases c : p a <;> simp [c]
theorem read_wholes_spec (W : Words64) (L : Laws C P I) (k : Usize) {r x} (hr : Reads r x (some 0)) : walk.ties.read_wholes I k r x ⦃ own r' =>
    own.val.length = k.val ∧ (∀ e ∈ own.val, IsValue C True e (C.el e.whole)) ∧
    Reads r' x ((readTo C (bytes x.val) (.replicate k.val True) (some 0)).map (·.2)) ∧
    ∀ z ∈ readTo C (bytes x.val) (.replicate k.val True) (some 0), z.1 = own.val.map (C.el ·.whole) ⦄ := by
  unfold walk.ties.read_wholes walk.ties.read_wholes_loop
  refine index_loop _ (fun i (s : field.Reader × alloc.vec.Vec (sums.Value T)) => s.2.val.length = i ∧ (∀ e ∈ s.2.val, IsValue C True e (C.el e.whole)) ∧
    Reads s.1 x ((readTo C (bytes x.val) (.replicate i True) (some 0)).map (·.2)) ∧
    ∀ z ∈ readTo C (bytes x.val) (.replicate i True) (some 0), z.1 = s.2.val.map (C.el ·.whole)) _ _ _ _ (by simp)
    ⟨rfl, by simp, by exact hr, fun z e => by cases e; rfl⟩ ?_ ?_
  · rintro i it it' ⟨r, out⟩ hi e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    simp only [walk.ties.read_wholes_loop.body, e, bind_tc_ok]
    refine spec_bind (reader_whole W L h3) ?_
    rintro ⟨t, r'⟩ ⟨g, k1, k2⟩
    refine spec_bind (value_whole L (a := t) ⟨g, rfl⟩) fun y hy => ?_
    step as ⟨out', eo⟩
    refine ⟨_, rfl, ?_⟩
    dsimp only
    rw [List.replicate_succ', readTo_snoc]
    refine ⟨by simp [eo, h1], fun e m => ?_, ?_, fun z ez => ?_⟩
    · rcases List.mem_append.1 (eo ▸ m) with m | m
      exacts [h2 e m, List.eq_of_mem_singleton m ▸ hy.1.2 ▸ hy]
    · convert k2 using 1
      cases readTo C (bytes x.val) (.replicate i.val True) (some 0) <;> simp [nextValue, nextBytes, Option.map_eq_bind, Option.bind_assoc]
    · obtain ⟨u, eu, ez⟩ := Option.bind_eq_some_iff.1 ez
      obtain ⟨y', ey, rfl⟩ := Option.map_eq_some_iff.1 ez
      simp [eo, h4 u eu, hy.1.2, k1 y' (by simpa [eu] using ey)]
  · rintro it it' ⟨r, out⟩ e h
    simp only [walk.ties.read_wholes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

/-- The holders of a list that share a sum place with h. -/
def sharing (P : Plan) (h : ℕ) (l : List ℕ) : List ℕ := l.filter fun l => l ≠ h ∧ shared P (2 ^ h + 2 ^ l) ≠ []
/-- One entry for each holder. -/
def PadRow (C : Dead R T) (n : ℕ) (out : List (Option T)) (f : ℕ → Option R) : Prop :=
  out.length = n ∧ ∀ l (h : l < out.length), Option.Rel C.Is out[l] (f l)
theorem shared_nil {len} (h : Facts b len) (B : ℕ) : shared b.P B = [] ↔ sharedPlaces b.P B = [] := by
  rw [shared_eq, List.flatMap_eq_nil_iff]
  refine ⟨fun k => List.eq_nil_iff_forall_not_mem.2 fun i m => ?_, fun k => by simp [k]⟩
  have hi : i < (summed b.P).length := by rw [sharedPlaces_eq] at m; simpa using (List.mem_filter.1 m).1
  have := (sum_place h (show (summed b.P)[i]! ∈ _ by rw [getElem!_pos (summed b.P) _ hi]; exact List.getElem_mem _)).2.1
  have e := congrArg List.length (k i m)
  simp only [List.length_map, List.length_range, List.length_nil, sumLanes] at e
  omega
theorem two_spec (i j : Usize) (hi : i.val < 32) (hj : j.val < 32) (ne : i.val ≠ j.val) : (1#u32 <<< i : Result U32) ⦃ a => (1#u32 <<< j : Result U32) ⦃ c =>
    (a ||| c).val = 2 ^ i.val + 2 ^ j.val ⦄ ⦄ := by
  have one : ∀ k : Usize, k.val < 32 → (1#u32 <<< k : Result U32) ⦃ a => a.val = 2 ^ k.val ⦄ := fun k hk => by
    step as ⟨a, ea⟩
    rw [ea, Nat.shiftLeft_eq, U32.size_eq, Nat.mod_eq_of_lt (by simpa using Nat.pow_lt_pow_right (show 1 < 2 by omega) hk)]; simp
  refine spec_mono (one i hi) fun a ea => spec_mono (one j hj) fun c ec => ?_
  rw [UScalar.val_or, ea, ec]
  exact (members_add hj (by simpa [SeedEngine.members, Nat.testBit_two_pow] using fun _ => ne)).1.symm
theorem read_pads_spec (h : On C I u b) (s : Slice Usize) (hs : ∀ l ∈ nats s.val, l < b.P.terms.n.val) (nd : (nats s.val).Nodup) (me : Usize)
    (hm : me.val < b.P.terms.n.val) {r x k ys} (hr : Reads r x ((readTo C (bytes x.val) (.replicate k True) (some 0)).map (·.2)))
    (hy : ∀ z ∈ readTo C (bytes x.val) (.replicate k True) (some 0), z.1 = ys) : walk.ties.read_pads I b.P s me r x ⦃ out r' =>
      let l := sharing b.P me.val (nats s.val); let z := readTo C (bytes x.val) (.replicate (k + l.length) True) (some 0)
      out.val.length = b.P.terms.n.val ∧ Reads r' x (z.map (·.2)) ∧ ∀ w ∈ z, w.1.take k = ys ∧
        PadRow C b.P.terms.n.val out.val fun a => if a ∈ l then some (w.1.getD (k + l.idxOf a) 0) else none ⦄ := by
  have n31 := h.valid.2.2.1
  unfold walk.ties.read_pads walk.ties.read_pads_loop walk.ties.holders
  simp only [bind_tc_ok]
  refine spec_bind (fromElem_spec _ none rfl _) fun out eo => index_loop _ (fun i (t : field.Reader × alloc.vec.Vec (Option T)) =>
    let l := sharing b.P me.val ((nats s.val).take i); let z := readTo C (bytes x.val) (.replicate (k + l.length) True) (some 0)
    t.2.val.length = b.P.terms.n.val ∧ Reads t.1 x (z.map (·.2)) ∧ ∀ w ∈ z, w.1.take k = ys ∧
      PadRow C b.P.terms.n.val t.2.val fun a => if a ∈ l then some (w.1.getD (k + l.idxOf a) 0) else none) _ _ _ _ (by simp)
    ⟨by simp [eo], hr, fun w e => ⟨by rw [List.take_of_length_le (by simpa [sharing] using (readTo_length e).le)]; exact hy w e,
      by simp [eo], fun l hl => by simp [eo, sharing]⟩⟩ ?_ ?_
  · rintro i it it' ⟨r, out⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hi : i.val < s.val.length := by simpa using hi
    have tk : (nats s.val).take (i.val + 1) = (nats s.val).take i.val ++ [s.val[i.val].val] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hi)]; simp [nats]
    have lt : s.val[i.val].val < b.P.terms.n.val := hs _ (List.mem_map_of_mem (List.getElem_mem hi))
    have skip : ¬ (s.val[i.val].val ≠ me.val ∧ shared b.P (2 ^ me.val + 2 ^ s.val[i.val].val) ≠ []) →
        sharing b.P me.val ((nats s.val).take (i.val + 1)) = sharing b.P me.val ((nats s.val).take i.val) := fun c => by
      rw [tk, sharing, List.filter_append, List.filter_singleton, decide_eq_false c]; simp [sharing]
    simp only [walk.ties.read_pads_loop.body, e, bind_tc_ok, lift]
    step as ⟨l, el⟩
    subst el
    split
    swap; · next c => exact (spec_ok _).2 ⟨_, rfl, by rw [skip fun k => c (by scalar_tac)]; exact ⟨h1, h2, h3⟩⟩
    next c =>
    have ne : s.val[i.val].val ≠ me.val := by scalar_tac
    refine spec_bind (two_spec me _ (by omega) (show s.val[i.val].val < 32 by omega) ne.symm) fun a ha => ?_
    step as ⟨l, el⟩
    subst el
    refine spec_bind ha fun a' ea => spec_bind (shared_spec h.words h.facts _) ?_
    rintro ⟨pl, _⟩ ⟨⟨e1, -⟩, -⟩
    rw [ea] at e1
    have nil : pl.val = [] ↔ shared b.P (2 ^ me.val + 2 ^ s.val[i.val].val) = [] := by rw [shared_nil h.facts, ← e1]; simp [nats]
    simp only [alloc.vec.Vec.is_empty, bind_tc_ok, uncurry_apply_pair]
    split
    · next c => exact (spec_ok _).2 ⟨_, rfl, by rw [skip fun k => k.2 (nil.1 (by simpa using c))]; exact ⟨h1, h2, h3⟩⟩
    next c =>
    have add : sharing b.P me.val ((nats s.val).take (i.val + 1)) = sharing b.P me.val ((nats s.val).take i.val) ++ [s.val[i.val].val] := by
      rw [tk, sharing, List.filter_append, List.filter_singleton, decide_eq_true ⟨ne, mt nil.2 (by simpa using c)⟩]; rfl
    have new : s.val[i.val].val ∉ sharing b.P me.val ((nats s.val).take i.val) := fun m => by
      have := (nd.sublist (List.take_sublist (i.val + 1) _))
      rw [tk, List.nodup_append] at this
      exact this.2.2 _ (List.mem_filter.1 m).1 _ (List.mem_singleton_self _) rfl
    refine spec_bind (reader_whole h.words h.laws h2) ?_
    rintro ⟨t, r'⟩ ⟨g, k1, k2⟩
    step as ⟨l, el⟩
    subst el
    step as ⟨_, back, _, eb⟩
    refine ⟨_, rfl, ?_⟩
    dsimp only
    generalize sharing b.P me.val ((nats s.val).take i.val) = l at *
    rw [add, List.length_append, List.length_singleton, ← add_assoc, List.replicate_succ', readTo_snoc]
    refine ⟨by simp [eb, h1], ?_, fun w ew => ?_⟩
    · convert k2 using 1
      cases readTo C (bytes x.val) (.replicate (k + l.length) True) (some 0) <;> simp [nextValue, nextBytes, Option.map_eq_bind, Option.bind_assoc]
    obtain ⟨u, eu, ew⟩ := Option.bind_eq_some_iff.1 ew
    obtain ⟨y', ey, rfl⟩ := Option.map_eq_some_iff.1 ew
    have lu : u.1.length = k + l.length := by simpa using readTo_length eu
    obtain ⟨p1, p2, p3⟩ := h3 u eu
    refine ⟨by rw [List.take_append_of_le_length (by omega), p1], by simp [eb, p2], fun a ha => ?_⟩
    simp only [eb, alloc.vec.Vec.set_val_eq, List.length_set] at ha ⊢
    by_cases c : s.val[i.val].val = a
    · subst c
      rw [List.getElem_set_self, if_pos (by simp), List.idxOf_append_of_notMem new, List.getD_append_right _ _ _ _ (by omega)]
      exact .some ⟨g, by simpa [lu] using k1 y' (by simpa [eu] using ey)⟩
    · rw [List.getElem_set_ne c]
      have := p3 a ha
      by_cases m : a ∈ l
      · have := List.idxOf_lt_length_of_mem m
        rw [if_pos (by simp [m]), List.idxOf_append_of_mem m, List.getD_append _ _ _ _ (by omega)]
        simpa only [if_pos m] using p3 a ha
      · rw [if_neg (by simp [m, Ne.symm c])]
        simpa only [if_neg m] using this
  · rintro it it' ⟨r, out⟩ e h
    simp only [walk.ties.read_pads_loop.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp)] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩

/-- The part of the gap in slot s from the claims c on the parts and on q sums. -/
def gapAt (parts : List (ℕ × ℕ)) (q : ℕ) (c k : List R) (s : ℕ) : R := ((parts.zipIdx.filter (·.1.2 = s)).map fun a => c.getD a.2 0 + k.getD a.2 0).sum -
  if s = 0 then ((List.range q).map fun i => c.getD (parts.length + i) 0 + k.getD (parts.length + i) 0).sum else 0
theorem gap_of_spec (L : Laws C P I) (p : Slice (Usize × Usize)) {parts : List (ℕ × ℕ)} (hp : p.val.map (fun a => (a.1.val, a.2.val)) = parts) {k : Slice T} {y}
    (hk : C.Are k.val y) (own : Slice (sums.Value T)) (ho : ∀ e ∈ own.val, IsValue C True e (C.el e.whole)) {q} (l1 : own.val.length = parts.length + q)
    (l2 : y.length = parts.length + q) (n : Usize) (h0 : 0 < n.val) (hn : ∀ a ∈ parts, a.2 < n.val) :
    walk.ties.gap_of I p k own n ⦃ r => Tally C.good C.el r.val n.val (gapAt parts q (own.val.map (C.el ·.whole)) y) ⦄ := by
  obtain ⟨z, hz, zero⟩ := L.whole.zero
  have lp : p.val.length = parts.length := by simp [← hp]
  have lk := Are.length hk
  let g (i : ℕ) : R := (own.val.map (C.el ·.whole)).getD i 0 + y.getD i 0
  let G (s i : ℕ) : R := if i < parts.length then if (parts[i]!).2 = s then g i else 0 else if s = 0 then -g i else 0
  unfold walk.ties.gap_of walk.ties.gap_of_loop
  simp only [hz, bind_tc_ok]
  refine spec_bind (fromElem_spec _ z (L.whole.clone z) n) fun out eo => index_loop _ (fun i (t : alloc.vec.Vec T) =>
    Tally C.good C.el t.val n.val fun s => ∑ j ∈ range i, G s j) _ _ _ _ (by simp)
    ⟨by simp [eo], eo ▸ (are_replicate zero _).1, fun m hm => by simp [eo, zero.2]⟩ ?_ ?_
  · intro i it it' t hi e ht
    have hi : i.val < own.val.length := by simpa using hi
    have lt := ht.1
    simp only [walk.ties.gap_of_loop.body, e, bind_tc_ok]
    step as ⟨w, ew⟩
    refine spec_bind (slice_is hk i (by omega)) fun c hc => spec_bind (L.whole.plus' (ho w (ew ▸ List.getElem_mem hi)).1 hc) fun d hd => ?_
    replace hd : Is C.good C.el d (g i.val) := by simpa [g, ew, List.getElem?_eq_getElem hi] using hd
    split
    · next c =>
      have c : i.val < parts.length := by rw [← lp]; scalar_tac
      have es : (parts[i.val]!).2 = p.val[i.val].2.val := by rw [getElem!_pos parts _ c]; subst hp; rw [List.getElem_map]; rfl
      have := hn _ (List.getElem_mem c)
      rw [← getElem!_pos parts _ c, es] at this
      step as ⟨_, s, e1⟩
      obtain rfl : s = p.val[i.val].2 := congrArg Prod.snd e1
      step as ⟨t1, e2⟩
      refine spec_bind (L.whole.plus' (e2 ▸ ht.get (i := p.val[i.val].2.val) (by omega)) hd) fun t2 h2 => ?_
      step as ⟨_, s, e1⟩
      obtain rfl : s = p.val[i.val].2 := congrArg Prod.snd e1
      step as ⟨_, back, _, eb⟩
      refine ⟨_, rfl, ?_⟩
      rw [eb, alloc.vec.Vec.set_val_eq]
      exact (ht.set h2).congr fun s _ => by simp only [sum_range_succ, G, if_pos c, es]
    · next c =>
      have c : ¬ i.val < parts.length := by rw [← lp]; scalar_tac
      step as ⟨t1, e2⟩
      refine spec_bind (L.whole.minus' (e2 ▸ ht.get (i := 0) (by omega)) hd) fun t2 h2 => ?_
      step as ⟨_, back, _, eb⟩
      refine ⟨_, rfl, ?_⟩
      rw [eb, alloc.vec.Vec.set_val_eq]
      exact (ht.set (z := -g i.val) (by rwa [← sub_eq_add_neg])).congr fun s _ => by simp only [sum_range_succ, G, if_neg c, eq_comm]; rfl
  · intro it it' t e ht
    simp only [walk.ties.gap_of_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ht.congr fun s _ => ?_⟩
    rw [gapAt, sum_zip parts (·.2 = s) g, Slice.len_val, Slice.length, l1, sum_range_add, sub_eq_add_neg]
    refine congrArg₂ _ (sum_congr rfl fun i hi => if_pos (mem_range.1 hi)) ?_
    simp only [G, add_lt_iff_neg_left, not_lt_zero, if_false]
    split
    · rw [List.sum_range_eq_sum', ← sum_neg_distrib]
    · simp
theorem same_gap_spec (L : Laws C P I) {left : Slice T} {n g} (hl : Tally C.good C.el left.val n g) {gap : alloc.vec.Vec (alloc.vec.Vec T)} {y}
    (hg : AllAre C gap y) (ln : y.length = n) (j : Usize) (hj : ∀ z ∈ y, j.val < z.length) :
    walk.ties.same_gap I left gap.deref j ⦃ r => (r = true ↔ ∀ s < y.length, cell y s j.val = g s) ⦄ := by
  have lg := hg.length_eq
  unfold walk.ties.same_gap walk.ties.same_gap_loop
  refine spec_mono (all_loop _ (fun s => cell y s j.val = g s) _ _ _ (by simp) ?_ ?_) fun r hr => by simpa [lg] using hr
  · intro s it it' c _ hs e
    have hs : s.val < y.length := by simpa [lg] using hs
    have k := (List.forall₂_iff_get.1 hg).2 _ (lg ▸ hs) hs
    have := hj _ (List.getElem_mem hs)
    simp only [walk.ties.same_gap_loop.body, e, bind_tc_ok]
    refine spec_bind (hl.read s (by omega)) fun t ht => ?_
    step as ⟨w, ew⟩
    have k : Are C.good C.el w.val y[s.val] := by simp only [ew, deref_val]; exact k
    refine spec_bind (vec_is k j (by rw [k.length]; omega)) fun t1 h1 => spec_bind (L.same _ _ ht.1 h1.1) fun z hz => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [Bool.and_eq_true, hz, ht.2, h1.2, cell, List.getD_eq_getElem y _ hs]
    exact and_congr_right fun _ => eq_comm
  · intro it it' c e
    simp [walk.ties.same_gap_loop.body, e]

end Refine.SeedEngineFirm.Dispute
