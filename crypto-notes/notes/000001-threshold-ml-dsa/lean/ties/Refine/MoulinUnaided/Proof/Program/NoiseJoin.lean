import Refine.MoulinUnaided.Proof.Program.JoinPure
/-! # src/gadgets.rs: the products of sets of a candidate's top bits -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)

variable {V : View} {R : Run} {p p' : program.Program} {ls : List Lab} {h c a r level : ℕ} {rw rc : Prop} {N : gadgets.Noise}
  {cs : List Cmp}

/-- The three lists that the loops of join gather, for the products L. -/
structure Gathered (S : List U32) (L : List (ℕ × ℕ × ℕ)) (xs ys : alloc.vec.Vec U32) (joined : alloc.vec.Vec Usize) : Prop where
  xs : xs.val = L.map fun t => S[128 * t.1 + t.2.1]!
  ys : ys.val = L.map fun t => S[128 * t.1 + t.2.2]!
  joined : nats joined.val = L.map fun t => 128 * t.1 + (t.2.1 ||| t.2.2)
def pairsTo (left right k : ℕ) : List (ℕ × ℕ) := ((List.range k).map fun xy => (xy / 128, xy % 128)).filter
  fun x => x.1 ≠ 0 ∧ x.2 ≠ 0 ∧ x.1 &&& left = x.1 ∧ x.2 &&& right = x.2
theorem pairsTo_length (left right k : ℕ) : (pairsTo left right k).length ≤ k := (List.length_filter_le _ _).trans (by simp)
/-- The set x of candidate c stands at its place of S. -/
def SetStands (V : View) (R : Run) (p : program.Program) (a : ℕ) (S : List U32) (c : Fin 2) (x : ℕ) : Prop :=
  IsL V R p S[128 * c.val + x]! (V.sets (tn a) c 2 (setOf x))
theorem set_then {α : Type} [Inhabited α] {l : List α} {i j : ℕ} (hj : j < l.length) (x : α) :
    (l.set i x)[j]! = if i = j then x else l[j]! := by
  rw [getElem!_pos _ j (by simpa), List.getElem_set, getElem!_pos l j hj]
theorem good_not_joins {js x} : Lab.good x ∉ joinTies a js := join_ties a js ▸ good_not_ties

variable [Ext]
theorem set_vec (v : alloc.vec.Vec U32) {i : Usize} (hi : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice program.Wire) v i ⦃ y => ∀ w, (y.2 w).val = v.val.set i.val w ⦄ := by
  step as ⟨x, _, hb, w⟩
  simp [hb]
theorem set_usize (v : alloc.vec.Vec U32) {i : Usize} (hi : i.val < v.val.length) :
    v.index_mut_usize i ⦃ y => ∀ w, (y.2 w).val = v.val.set i.val w ⦄ := by simpa using set_vec v hi
theorem place_of {cand x : Usize} (hc : cand.val < 2) (hx : x.val < 128) {β : Type} {k : Usize → Result β} {post : β → Prop}
    (hk : ∀ i : Usize, i.val = 128 * cand.val + x.val → k i ⦃ post ⦄) :
    (do let s ← maps.SETS; let m ← s * cand; let i ← m + x; k i) ⦃ post ⦄ := by
  refine spec_bind sets_val fun s hs => ?_
  step as ⟨m, hm⟩
  rw [hs] at hm
  step as ⟨i, hi⟩
  exact hk i (by omega)
theorem join_inner (hN : N.sets.val.length = 256) {L xs ys joined} (g : Gathered N.sets.val L xs ys joined)
    (small : L.length ≤ 2 ^ 17) {cand left right e : Usize} (hc : cand.val < 2) (he : e.val = 128 * 128) :
    gadgets.Noise.join_loop0_loop0_loop0 ⟨0#usize, e⟩ N xs ys joined cand left right ⦃ y => y.1 = N ∧
      Gathered N.sets.val (L ++ (joinPairs left right).map (Prod.mk cand.val)) y.2.1 y.2.2.1 y.2.2.2 ⦄ := by
  unfold gadgets.Noise.join_loop0_loop0_loop0
  refine index_loop _ (fun k (y : alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec Usize) =>
    Gathered N.sets.val (L ++ (pairsTo left right k).map (Prod.mk cand.val)) y.1 y.2.1 y.2.2) _ _ _ _ (by simp)
    (by simpa [pairsTo] using g) ?_ ?_
  · rintro i it it' ⟨xs, ys, js⟩ hi e g
    have len := pairsTo_length left right i
    have lx := congrArg List.length g.xs; have ly := congrArg List.length g.ys; have lj := congrArg List.length g.joined
    simp only [List.length_map, List.length_append, nats] at lx ly lj
    simp only [gadgets.Noise.join_loop0_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind sets_val fun s hs => ?_
    step as ⟨x, hx⟩
    refine spec_bind sets_val fun s' hs' => ?_
    step as ⟨y, hy⟩
    rw [hs] at hx; rw [hs'] at hy
    have next : pairsTo left right (i + 1) = pairsTo left right i ++
        if x.val ≠ 0 ∧ y.val ≠ 0 ∧ x.val &&& left.val = x.val ∧ y.val &&& right.val = y.val then [(x.val, y.val)] else [] := by
      simp only [pairsTo, List.range_succ, List.map_append, List.filter_append, List.map_singleton, ← hx, ← hy, List.filter_singleton,
        Bool.cond_eq_ite, decide_eq_true_eq]
    have skip (no : ¬ (x.val ≠ 0 ∧ y.val ≠ 0 ∧ x.val &&& left.val = x.val ∧ y.val &&& right.val = y.val)) :
        Gathered N.sets.val (L ++ (pairsTo left right (i + 1)).map (Prod.mk cand.val)) xs ys js := by
      rwa [next, if_neg no, List.append_nil]
    simp only [Std.lift, bind_tc_ok, outside]
    simp only [bne_iff_ne, ne_eq, UScalar.eq_equiv, UScalar.ofNatCore_val_eq]
    split_ifs with h1 h2 h3 h4
    · exact spec.ret ⟨_, rfl, skip fun h => h.1 h1⟩
    · exact spec.ret ⟨_, rfl, skip fun h => h.2.1 h2⟩
    · refine place_of hc (by omega) fun i8 h8 => spec_bind (vec_gives _ (by omega)) ?_; rintro _ rfl
      refine spec_bind (vec_push xs _ (by omega)) fun xs' ex => ?_
      refine place_of hc (by omega) fun i11 h11 => spec_bind (vec_gives _ (by omega)) ?_; rintro _ rfl
      refine spec_bind (vec_push ys _ (by omega)) fun ys' ey => ?_
      have lt : x.val ||| y.val < 2 ^ 7 := Nat.or_lt_two_pow (by omega) (by omega)
      refine place_of (x := x ||| y) hc (by simpa using lt) fun i15 h15 => ?_
      refine spec_bind (vec_push js _ (by omega)) fun js' ej => spec.ret ⟨_, rfl, ?_⟩
      rw [next, if_pos ⟨h1, h2, h3, h4⟩, List.map_append, ← List.append_assoc]
      refine ⟨by rw [ex, g.xs, h8]; simp, by rw [ey, g.ys, h11]; simp, ?_⟩
      have := g.joined
      simp only [nats] at this ⊢
      rw [ej, List.map_append, this]; simp [h15]
    · exact spec.ret ⟨_, rfl, skip fun h => h4 h.2.2.2⟩
    · exact spec.ret ⟨_, rfl, skip fun h => h3 h.2.2.1⟩
  · rintro it it' ⟨xs, ys, js⟩ e g
    simp only [gadgets.Noise.join_loop0_loop0_loop0.body, e, bind_tc_ok]
    rw [he] at g
    exact spec.ret ⟨_, rfl, rfl, g⟩
theorem join_middle (hN : N.sets.val.length = 256) {L xs ys joined} (g : Gathered N.sets.val L xs ys joined)
    (small : L.length ≤ 2 ^ 16) {joins : Slice (Array Usize 2#usize)} {js : List (ℕ × ℕ)}
    (hj : joins.val.map (fun a => (a.val[0]!.val, a.val[1]!.val)) = js) (few : js.length ≤ 2) {cand : Usize} (hc : cand.val < 2) :
    gadgets.Noise.join_loop0_loop0 ⟨0#usize, joins.len⟩ N joins xs ys joined cand ⦃ y => y.1 = N ∧
      Gathered N.sets.val (L ++ js.flatMap fun j => (joinPairs j.1 j.2).map (Prod.mk cand.val)) y.2.1 y.2.2.1 y.2.2.2 ⦄ := by
  have len : joins.val.length = js.length := by simp [← hj]
  unfold gadgets.Noise.join_loop0_loop0
  refine index_loop _ (fun k (y : gadgets.Noise × alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec Usize) => y.1 = N ∧
    let M := (js.take k).flatMap fun j => (joinPairs j.1 j.2).map (Prod.mk cand.val)
    M.length ≤ 16384 * k ∧ Gathered N.sets.val (L ++ M) y.2.1 y.2.2.1 y.2.2.2) _ _ _ _ (by simp)
    ⟨rfl, by simp, by simpa using g⟩ ?_ ?_
  · rintro i it it' ⟨_, xs, ys, w⟩ hi e ⟨rfl, lM, g⟩
    have hi : i.val < joins.val.length := by simpa using hi
    simp only [gadgets.Noise.join_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (slice_gives _ hi) ?_; rintro _ rfl
    refine spec_bind (array_gives _ (by decide)) ?_; rintro _ rfl
    refine spec_bind (slice_gives _ hi) ?_; rintro _ rfl
    refine spec_bind (array_gives _ (by decide)) ?_; rintro _ rfl
    refine spec_bind sets_val fun s hs => spec_bind sets_val fun s' hs' => ?_
    step as ⟨e, he⟩
    refine spec_bind (join_inner hN g (by rw [List.length_append]; omega) hc (by rw [he, hs, hs'])) ?_
    rintro ⟨_, xs', ys', w'⟩ ⟨rfl, g'⟩
    have at' : js[i.val]? = some (joins.val[i.val]!.val[0]!.val, joins.val[i.val]!.val[1]!.val) := by
      rw [← hj, List.getElem?_map, List.getElem?_eq_getElem hi, getElem!_pos joins.val i.val hi]; rfl
    refine spec.ret ⟨_, rfl, rfl, ?_, ?_⟩
    · have := pairsTo_length joins.val[i.val]!.val[0]!.val joins.val[i.val]!.val[1]!.val (128 * 128)
      rw [take_more at', List.flatMap_append, List.flatMap_singleton, List.length_append, List.length_map]
      exact (Nat.add_le_add lM this).trans (by omega)
    · rw [take_more at', List.flatMap_append, List.flatMap_singleton, ← List.append_assoc]
      exact g'
  · rintro it it' ⟨_, xs, ys, w⟩ e ⟨rfl, -, g⟩
    simp only [gadgets.Noise.join_loop0_loop0.body, e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [len])] at g
    exact spec.ret ⟨_, rfl, rfl, g⟩
theorem join_outer (hN : N.sets.val.length = 256) {joins : Slice (Array Usize 2#usize)} {js : List (ℕ × ℕ)}
    (hj : joins.val.map (fun a => (a.val[0]!.val, a.val[1]!.val)) = js) (few : js.length ≤ 2) (short : (trips js).length ≤ 210) :
    gadgets.Noise.join_loop0 ⟨0#usize, moulin_core.dist.CANDIDATES⟩ N joins (.new _) (.new _) (.new _) ⦃ y => y.1 = N ∧
      Gathered N.sets.val (trips js) y.2.1 y.2.2.1 y.2.2.2 ⦄ := by
  unfold gadgets.Noise.join_loop0
  refine index_loop _ (fun k (y : gadgets.Noise × alloc.vec.Vec U32 × alloc.vec.Vec U32 × alloc.vec.Vec Usize) => y.1 = N ∧
    Gathered N.sets.val ((List.range k).flatMap fun c => js.flatMap fun j => (joinPairs j.1 j.2).map (Prod.mk c)) y.2.1 y.2.2.1 y.2.2.2)
    _ _ _ _ (by simp) ⟨rfl, rfl, rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨_, xs, ys, w⟩ hi e ⟨rfl, g⟩
    rw [candidates_val] at hi
    simp only [gadgets.Noise.join_loop0.body, e, bind_tc_ok]
    refine spec_bind (join_middle hN g ?_ hj few hi) ?_
    · refine le_trans ?_ (short.trans (by norm_num))
      exact ((List.range_sublist.2 hi.le).flatMap _).length_le
    rintro ⟨_, xs', ys', w'⟩ ⟨rfl, g'⟩
    exact spec.ret ⟨_, rfl, rfl, by rwa [List.range_succ, List.flatMap_append, List.flatMap_singleton]⟩
  · rintro it it' ⟨_, xs, ys, w⟩ e ⟨rfl, g⟩
    simp only [gadgets.Noise.join_loop0.body, e, bind_tc_ok]
    rw [candidates_val] at g
    exact spec.ret ⟨_, rfl, rfl, g⟩

variable (T : Told V R) (s : St V R p ls h c) (ha : a < 4 * V.k.blocks) (hc : c + 2 ^ 14 < 2 ^ 31)
include T s ha hc
theorem join_spec {joins : Slice (Array Usize 2#usize)} {js : List (ℕ × ℕ)} {Before After : ℕ → Bool} {used n : ℕ}
    (hj : joins.val.map (fun a => (a.val[0]!.val, a.val[1]!.val)) = js) (few : js.length ≤ 2) (fine : Fine js Before After used n)
    (short : n ≤ 210 ∧ used + n ≤ 1165) (hN : N.sets.val.length = 256)
    (hS : ∀ c : Fin 2, ∀ x < 128, Before x → SetStands V R p a N.sets.val c x ∧ Rdy p N.sets.val[128 * c.val + x]!.val)
    (hm : MasksAt V p N.masks 1165 (V.k.tryAt (tn a) + 764) used) (hp : ls ++ joinTies a js <+: plan V) :
    N.join p joins ⦃ y => Go V R p y.2 ls (joinTies a js) h c (2 ^ 14) ∧ y.1 = { N with masks := y.1.masks, sets := y.1.sets } ∧
      MasksAt V y.2 y.1.masks 1165 (V.k.tryAt (tn a) + 764) (used + n) ∧ y.1.sets.val.length = 256 ∧
      ∀ c : Fin 2, ∀ x < 128, After x → SetStands V R y.2 a y.1.sets.val c x ⦄ := by
  obtain ⟨made, places, cover⟩ := fine
  have len : (trips js).length = n := by simpa using congrArg List.length places
  rw [join_ties, len] at hp ⊢
  have mem {i} (hi : i < n) : (trips js)[i]! ∈ trips js := by rw [getElem!_pos _ i (len ▸ hi)]; exact List.getElem_mem _
  have one {i} (hi : i < n) := Joinable.spec (V := V) (List.all_eq_true.1 made _ (mem hi)) (try_block T.valid ha).1
  have pick {β : Type} [Inhabited β] (f : ℕ × ℕ × ℕ → β) {i} (hi : i < n) : ((trips js).map f)[i]! = f (trips js)[i]! := by
    rw [getElem!_pos _ i (by simpa [len]), List.getElem_map, getElem!_pos _ i (len ▸ hi)]
  let S (t : ℕ × ℕ × ℕ) (x : ℕ) := V.sets (tn a) (.ofNat 2 t.1) 2 (setOf x)
  have old {i} (hi : i < n) {x} (hx : x < 128) (b : Before x) : IsL V R p N.sets.val[128 * (trips js)[i]!.1 + x]! (S (trips js)[i]! x) ∧
      Rdy p N.sets.val[128 * (trips js)[i]!.1 + x]!.val := by
    have := hS (.ofNat 2 (trips js)[i]!.1) x hx b
    rwa [SetStands, Fin.val_ofNat, Nat.mod_eq_of_lt (one hi).1.1] at this
  have listed {q d} (g : Go V R p q ls [] h c d) (hd : d ≤ 211) {v : alloc.vec.Vec U32} (f : ℕ × ℕ × ℕ → ℕ)
      (hv : v.val = (trips js).map fun t => N.sets.val[128 * t.1 + f t]!) (hf : ∀ i < n, f (trips js)[i]! < 128 ∧ Before (f (trips js)[i]!)) :
      q.list v.deref ⦃ y => Go V R p y.2 ls [] h c (d + 211) ∧ Later R q y.2 ∧
        Means V R y.2 y.1 n (fun i => S (trips js)[i]! (f (trips js)[i]!)) ∧ Rdys y.2 y.1 ⦄ := by
    have lv : v.deref.val.length = n := by rw [deref_val, hv, List.length_map, len]
    have at' {i} (hi : i < n) := (deref_val v ▸ hv ▸ pick _ hi : v.deref.val[i]! = _)
    refine spec_mono (list_spec g.stays.good (fun w hw => ?_) (g.stays.room (by omega))) fun y ⟨u, b⟩ => ?_
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      rw [← getElem!_pos _ i hi, at' (lv ▸ hi)]
      exact (old (lv ▸ hi) (hf i (lv ▸ hi)).1 (hf i (lv ▸ hi)).2).1.1.trans_le g.later.wires
    · have l := g.later.trans u.toLater
      rw [lv] at u b
      refine ⟨g.then0 ((g.stays.quiet u).weaken (by omega)), u.toLater, b.has fun i hi => ?_, fun i hi => ?_⟩
      · rw [at' hi]; exact ((old hi (hf i hi).1 (hf i hi).2).1.mono l).2
      · have hi := b.len ▸ hi
        rw [b.wire i hi, at' hi]
        exact l.rdy _ (old hi (hf i hi).1 (hf i hi).2).1.1 (old hi (hf i hi).1 (hf i hi).2).2
  unfold gadgets.Noise.join
  refine spec_bind (join_outer hN hj few (by omega)) ?_
  rintro ⟨_, xs, ys, joined⟩ ⟨rfl, g⟩
  refine spec_bind (listed (Go.refl s) (by omega) (·.2.1) g.xs fun i hi => ⟨(one hi).1.2.1, (one hi).2.1⟩) ?_
  rintro ⟨x, p2⟩ ⟨g2, -, mx, rx⟩
  refine spec_bind (listed g2 (by omega) (·.2.2) g.ys fun i hi => ⟨(one hi).1.2.2.1, (one hi).2.2.1⟩) ?_
  rintro ⟨y, p3⟩ ⟨g3, l3, my, ry⟩
  have s3 := g3.stays
  have lj : joined.val.length = n := by simpa [nats, len] using congrArg List.length g.joined
  have jn : joined.len.val = n := by simpa using lj
  refine spec_bind (take_spec s3.good.toFormed (hm.mono g3.later) (by omega)) ?_
  rintro ⟨masks, m⟩ ⟨hk, hm'⟩
  rw [jn] at hk hm'
  refine spec_bind (and_ties T s3 (mx.mono l3) my (rx.mono mx.valid l3) ry (FreeAt.blinds (β := fun i => tripBlind a (trips js)[i]!) hk
    fun i hi => ⟨(one hi).2.2.2.1, ?_⟩) hp (fun i hi => (one hi).2.2.2.2.1) (by omega)) ?_
  · have e := pick (fun t => joinPlace t.1 (setOf (t.2.1 ||| t.2.2))) hi
    rw [places, getElem!_pos _ i (by simpa), List.getElem_range'] at e
    rw [tripBlind, join_no, Fin.val_ofNat, Nat.mod_eq_of_lt (one hi).1.1, ← e]; omega
  rintro ⟨z, p4⟩ ⟨g4', hz⟩
  have g4 := g3.then0 g4'
  let J := (trips js).map fun t => 128 * t.1 + (t.2.1 ||| t.2.2)
  refine spec_bind (Pₘ := fun v => v.val.length = 256 ∧ ∀ c : Fin 2, ∀ x < 128,
    (Before x ∨ 128 * c.val + x ∈ J.take n) → SetStands V R p4 a v.val c x) ?_ fun v hv => ?_
  · unfold gadgets.Noise.join_loop1
    refine index_loop _ (fun k (v : alloc.vec.Vec U32) => v.val.length = 256 ∧ ∀ c : Fin 2, ∀ x < 128,
      (Before x ∨ 128 * c.val + x ∈ J.take k) → SetStands V R p4 a v.val c x) _ _ _ _ (by simp)
      ⟨hN, fun c x hx b => (hS c x hx (by simpa using b)).1.mono g4.later⟩ ?_ ?_
    · rintro i it it' v hi e ⟨lv, hv⟩
      rw [jn] at hi
      obtain ⟨⟨b1, -, -, b4⟩, -, -, -, -, both⟩ := one hi
      have ji : joined.val[i.val]!.val = J[i.val]! := by
        rw [show J = nats joined.val from g.joined.symm, nats, getElem!_pos (List.map _ _) i.val (by simpa [lj]), List.getElem_map,
          getElem!_pos joined.val i.val (lj ▸ hi)]
      have ji' := pick (fun t => 128 * t.1 + (t.2.1 ||| t.2.2)) hi
      simp only [gadgets.Noise.join_loop1.body, e, bind_tc_ok]
      refine spec_bind (at_spec g4'.st.good.toFormed hz.valid (hz.len ▸ hi)) fun w hw => ?_
      refine spec_bind (vec_gives _ (lj ▸ hi)) ?_; rintro _ rfl
      refine spec_bind (set_vec v (by rw [lv, ji, ji']; omega)) ?_
      rintro ⟨_, back⟩ hb
      refine spec.ret ⟨_, rfl, by simp [hb, lv], fun c x hx b => ?_⟩
      have := c.isLt
      rw [SetStands, hb, set_then (by omega), ji]
      split_ifs with e
      · rw [ji'] at e
        obtain rfl : c = .ofNat 2 (trips js)[i.val]!.1 := Fin.ext (by simp only [Fin.val_ofNat]; omega)
        obtain rfl : x = (trips js)[i.val]!.2.1 ||| (trips js)[i.val]!.2.2 := by simp only [Fin.val_ofNat] at e; omega
        exact ⟨hw.2, by rw [hw.1, hz.den _ hi]; exact congrArg _ both⟩
      · refine hv c x hx (b.imp_right fun b => ?_)
        rw [take_more (x := J[i.val]!) (by rw [getElem!_pos J i.val (by simpa [J, len]), List.getElem?_eq_getElem])] at b
        exact (List.mem_append.1 b).resolve_right fun b => e (List.mem_singleton.1 b).symm
    · rintro it it' v e hI
      simp only [gadgets.Noise.join_loop1.body, e, bind_tc_ok]
      exact spec.ret ⟨_, rfl, jn ▸ hI⟩
  refine spec.ret ⟨g4.weaken (by omega), rfl, hm'.mono g4'.later, hv.1, fun c x hx b => hv.2 c x hx ?_⟩
  rw [List.take_of_length_le (by simp [J, len])]
  exact cover c c.isLt x hx b

omit T ha hc in
theorem given_sets (n : NoiseIs V R p N a true cs r 0 True rc ls) :
    gadgets.Noise.first_joins_loop0 ⟨0#usize, moulin_core.dist.CANDIDATES⟩ N p ⦃ M => M = { N with sets := M.sets } ∧
      M.sets.val.length = 256 ∧ ∀ c : Fin 2, ∀ x < 128, Given x →
        SetStands V R p a M.sets.val c x ∧ Rdy p M.sets.val[128 * c.val + x]!.val ⦄ := by
  have g := s.good.toFormed
  have := numbers_val
  let Good (S : List U32) (c : Fin 2) (x : ℕ) := SetStands V R p a S c x ∧ Rdy p S[128 * c.val + x]!.val
  have put {S : List U32} (lS : S.length = 256) {c : Fin 2} {x : ℕ} (hx : x < 128) {w : U32}
      (hw : IsL V R p w (V.sets (tn a) c 2 (setOf x)) ∧ Rdy p w.val) {c' : Fin 2} {x' : ℕ} (hx' : x' < 128)
      (old : c' = c ∧ x' = x ∨ Good S c' x') : Good (S.set (128 * c.val + x) w) c' x' := by
    have := c'.isLt
    simp only [Good, SetStands, set_then (show 128 * c'.val + x' < S.length by omega)]
    split_ifs with e
    · obtain rfl : c = c' := Fin.ext (by omega)
      obtain rfl : x = x' := by omega
      exact hw
    · exact old.resolve_left fun o => e (by rw [o.1, o.2])
  have read {ws n X} (m : Means V R p ws n X) (rd : Rdys p ws) {i : Usize} (hi : i.val < n) :
      p.at ws i ⦃ w => IsL V R p w (X i.val) ∧ Rdy p w.val ⦄ :=
    spec_mono (at_spec g m.valid (m.len ▸ hi)) fun w hw => ⟨⟨hw.2, hw.1 ▸ m.den _ hi⟩, hw.1 ▸ rd _ (m.len ▸ hi)⟩
  unfold gadgets.Noise.first_joins_loop0
  refine index_loop _ (fun k (M : gadgets.Noise) => M = { N with sets := M.sets } ∧ M.sets.val.length = 256 ∧
    ∀ c : Fin 2, c.val < k → ∀ x < 128, Given x → Good M.sets.val c x) _ _ _ _ (by simp) ⟨rfl, n.sets.1, by simp⟩ ?_ ?_
  · rintro i it it' M hi e ⟨hM, lM, old⟩
    rw [candidates_val] at hi
    let c : Fin 2 := ⟨i, hi⟩
    have num := n.numbers.2 (12 + c) (by omega)
    have prs := n.pairs.2 (12 + c) (by rw [n.pairs.1]; simp only [if_true]; omega)
    rw [numOf_cand] at num prs
    have lp : N.pairs.val.length = 14 := n.pairs.1
    simp only [gadgets.Noise.first_joins_loop0.body, e, bind_tc_ok]
    refine spec_bind seven_bits fun e he => ?_
    refine spec_bind (Pₘ := fun K => K = { N with sets := K.sets } ∧ K.sets.val.length = 256 ∧
      (∀ c' : Fin 2, c'.val < i.val → ∀ x < 128, Given x → Good K.sets.val c' x) ∧ ∀ b < 7, Good K.sets.val c (2 ^ b)) ?_ ?_
    · unfold gadgets.Noise.first_joins_loop0_loop0
      refine index_loop _ (fun k (K : gadgets.Noise) => K = { N with sets := K.sets } ∧ K.sets.val.length = 256 ∧
        (∀ c' : Fin 2, c'.val < i.val → ∀ x < 128, Given x → Good K.sets.val c' x) ∧ ∀ b < k, Good K.sets.val c (2 ^ b))
        _ _ _ _ (by simp) ⟨hM, lM, old, by simp⟩ ?_ ?_
      · rintro b it it' K hb e ⟨hK, lK, old, now⟩
        rw [he] at hb
        have lt {b : ℕ} (hb : b < 7) : 2 ^ b < 128 := Nat.pow_lt_pow_right (by decide) hb
        have := cell_log_val
        rw [hK]
        simp only [gadgets.Noise.first_joins_loop0_loop0.body, e, bind_tc_ok, Std.lift]
        step as ⟨u, hu⟩
        refine spec_bind (vec_gives _ (by rw [n.numbers.1]; omega)) ?_; rintro _ rfl
        step as ⟨t, ht⟩
        rw [show u.val = 12 + c.val by simp only [c]; omega]
        refine spec_bind (read num.1 num.2.1 (i := t) (by show _ < 44; omega)) fun w hw => ?_
        rw [show t.val = 37 + b.val by omega, ← sets_bit c hb] at hw
        refine spec_bind sets_val fun s hs => ?_
        step as ⟨m, hm⟩
        have : b.val < System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
        step as ⟨x, hx⟩
        have hx : x.val = 2 ^ b.val := by
          rw [hx, Nat.one_shiftLeft]
          exact Nat.mod_eq_of_lt ((lt hb).trans (by cases System.Platform.numBits_eq <;> simp [Usize.size, Usize.numBits, *]))
        have := lt hb
        rw [hs] at hm
        step as ⟨j, hj⟩
        refine spec_bind (set_usize K.sets (by omega)) ?_
        rintro ⟨_, back⟩ hb'
        have e : (back w).val = K.sets.val.set (128 * c.val + 2 ^ b.val) w := by rw [hb', hj, hm, hx]
        refine spec.ret ⟨_, rfl, rfl, by simp [e, lK], fun c' h1 x h2 h3 => ?_, fun b' h1 => ?_⟩ <;> simp only [e]
        · exact put lK this hw h2 (.inr (old c' h1 x h2 h3))
        · refine put lK this hw (lt (by omega)) ?_
          rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h1 | rfl
          exacts [.inr (now b' h1), .inl ⟨rfl, rfl⟩]
      · rintro it it' K e hI
        simp only [gadgets.Noise.first_joins_loop0_loop0.body, e, bind_tc_ok]
        exact spec.ret ⟨_, rfl, he ▸ hI⟩
    rintro K ⟨hK, lK, old, now⟩
    rw [hK]
    obtain ⟨e6, e24, e96⟩ := sets_pairs (V := V) (a := a) c
    step as ⟨u, hu⟩
    refine spec_bind (vec_gives _ (by omega)) ?_; rintro _ rfl
    rw [show u.val = 12 + c.val by simp only [c]; omega]
    refine spec_bind (read prs.1 (prs.2 trivial) (i := 19#usize) (show 19 < 22 by decide)) fun w1 h1 => ?_
    refine place_of hi (by decide) fun j1 hj1 => spec_bind (set_usize K.sets (by simp at hj1; omega)) ?_
    rintro ⟨_, back1⟩ b1
    step as ⟨u, hu⟩
    refine spec_bind (vec_gives _ (by omega)) ?_; rintro _ rfl
    rw [show u.val = 12 + c.val by simp only [c]; omega]
    refine spec_bind (read prs.1 (prs.2 trivial) (i := 20#usize) (show 20 < 22 by decide)) fun w2 h2 => ?_
    have l1 : (back1 w1).val.length = 256 := by simp [b1, lK]
    refine place_of hi (by decide) fun j2 hj2 => spec_bind (set_usize _ (by simp at hj2; omega)) ?_
    rintro ⟨_, back2⟩ b2
    step as ⟨u, hu⟩
    refine spec_bind (vec_gives _ (by omega)) ?_; rintro _ rfl
    rw [show u.val = 12 + c.val by simp only [c]; omega]
    refine spec_bind (read prs.1 (prs.2 trivial) (i := 21#usize) (show 21 < 22 by decide)) fun w3 h3 => ?_
    have l2 : (back2 w2).val.length = 256 := by simp [b2, l1]
    refine place_of hi (by decide) fun j3 hj3 => spec_bind (set_usize _ (by simp at hj3; omega)) ?_
    rintro ⟨_, back3⟩ b3
    refine spec.ret ⟨_, rfl, rfl, by simp [b3, l2], fun c' hc' x hx gx => ?_⟩
    have step (o : c' = c ∧ (x = 96 ∨ x = 24 ∨ x = 6) ∨ Good K.sets.val c' x) : Good (back3 w3).val c' x := by
      rw [b3, hj3]
      refine put (c := c) (x := 96) l2 (by decide) (e96 ▸ h3) hx (or_iff_not_imp_left.2 fun n3 => ?_)
      rw [b2, hj2]
      refine put (c := c) (x := 24) l1 (by decide) (e24 ▸ h2) hx (or_iff_not_imp_left.2 fun n2 => ?_)
      rw [b1, hj1]
      exact put (c := c) (x := 6) lK (by decide) (e6 ▸ h1) hx (by tauto)
    rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with lt | e
    · exact step (.inr (old c' lt x hx gx))
    · obtain rfl : c' = c := Fin.ext e
      simp only [Given, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at gx
      rcases gx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [step (.inr (now 0 (by decide))), step (.inr (now 1 (by decide))), step (.inr (now 2 (by decide))),
        step (.inr (now 3 (by decide))), step (.inr (now 4 (by decide))), step (.inr (now 5 (by decide))),
        step (.inr (now 6 (by decide))), step (.inl ⟨rfl, by decide⟩), step (.inl ⟨rfl, by decide⟩), step (.inl ⟨rfl, by decide⟩)]
  · rintro it it' M e ⟨hM, lM, old⟩
    simp only [gadgets.Noise.first_joins_loop0.body, e, bind_tc_ok]
    exact spec.ret ⟨_, rfl, hM, lM, fun c => old c (by rw [candidates_val]; exact c.isLt)⟩
theorem first_joins_spec (n : NoiseIs V R p N a true cs 1 0 True rc ls) (hp : ls ++ joinTies a [(96, 24), (6, 1)] <+: plan V) :
    N.first_joins p ⦃ y => Go V R p y.2 ls (joinTies a [(96, 24), (6, 1)]) h c (2 ^ 14) ∧
      NoiseIs V R y.2 y.1 a true cs 1 1 False rc (ls ++ joinTies a [(96, 24), (6, 1)]) ⦄ := by
  unfold gadgets.Noise.first_joins
  refine spec_bind (given_sets s n) fun M ⟨hM, lM, hS⟩ => ?_
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (join_spec T s ha hc (by unfold gadgets.FIRST_JOINS; rfl) (by decide) fine_first (by decide) lM hS
    (hM ▸ n.masks) hp) fun y ⟨g, e, m, l, hy⟩ => ⟨g, ?_⟩
  have n' := (n.mono g.later).more (ms := joinTies a [(96, 24), (6, 1)]) good_not_joins
  rw [e, hM]
  exact ⟨n'.numbers, n'.low, ⟨n'.pairs.1, fun u hu => ⟨(n'.pairs.2 u hu).1, False.elim⟩⟩, m, n'.cmps,
    ⟨l, fun c x hx f => ⟨hy c x hx (decide_eq_true f), False.elim⟩⟩, n'.range⟩
theorem second_joins_spec (n : NoiseIs V R p N a true cs 2 1 True rc ls) (hp : ls ++ joinTies a [(120, 7)] <+: plan V) :
    N.second_joins p ⦃ y => Go V R p y.2 ls (joinTies a [(120, 7)]) h c (2 ^ 14) ∧
      NoiseIs V R y.2 y.1 a true cs 2 2 False rc (ls ++ joinTies a [(120, 7)]) ⦄ := by
  unfold gadgets.Noise.second_joins
  simp only [Std.lift, bind_tc_ok]
  refine spec_mono (join_spec T s ha hc (by unfold gadgets.SECOND_JOINS; rfl) (by decide) fine_second (by decide) n.sets.1
    (fun c x hx b => let y := n.sets.2 c x hx (by simpa only [Halves, decide_eq_true_eq, Filled] using b); ⟨y.1, y.2 trivial⟩) n.masks hp) fun y ⟨g, e, m, l, hy⟩ => ⟨g, ?_⟩
  have n' := (n.mono g.later).more (ms := joinTies a [(120, 7)]) good_not_joins
  rw [e]
  exact ⟨n'.numbers, n'.low, ⟨n'.pairs.1, fun u hu => ⟨(n'.pairs.2 u hu).1, False.elim⟩⟩, m, n'.cmps,
    ⟨l, fun c x hx f => ⟨hy c x hx (decide_eq_true f), False.elim⟩⟩, n'.range⟩
end Refine.MoulinUnaided.Prog
