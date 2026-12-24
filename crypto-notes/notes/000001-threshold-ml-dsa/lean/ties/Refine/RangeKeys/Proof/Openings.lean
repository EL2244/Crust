import Refine.RangeKeys.Proof.Planning
/-! # The coordinator: openings, the key and its card -/
noncomputable section
namespace Refine.RangeKeys
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust range_keys Spec Classical
open ControlFlow
open Refine.Nilas (label first Within modQ modB Small intVec terms weights bodyBytes padBytes WordsK IntsL IntsK Words byteList)
variable {O : Oracles} {g : Group} {grp : shape.Group}

/-- The dealers, lots and digests that the coordinator looks for. -/
def Seeks (g : Group) (x : coordinator.Counted) (s : coordinator.Sought) (L : List (ℕ × ℕ)) : Prop :=
  L.length = g.f + 1 ∧ nats s.dealers.val = L.map (·.1) ∧ nats s.lots.val = L.map (·.2) ∧
    bytes s.digests.val = L.flatMap (fun e => (countedOf x).cm g e.1 e.2) ∧
    ∀ e ∈ L, 1 ≤ e.1 ∧ e.2 < 2 ^ 16 ∧ ((countedOf x).cm g e.1 e.2).length = 64
theorem cut_blocks {α β : Type} [Inhabited α] (L : List α) (f : α → List β) {m j : ℕ} (h : ∀ e ∈ L, (f e).length = m)
    (hj : j < L.length) : cut (L.flatMap f) (m * j) m = f L[j]! := by
  conv_lhs => rw [← List.take_append_drop j L, List.drop_eq_getElem_cons hj]
  rw [cut, List.flatMap_append, List.drop_left' (by
    rw [flatMap_const _ _ fun e he => h e (List.mem_of_mem_take he), List.length_take, min_eq_left hj.le]), List.flatMap_cons,
    List.take_left' (h _ (List.getElem_mem hj)), getElem!_pos L j hj]
theorem cm_length (hg : g.Ok) {x : coordinator.Counted} (hx : (countedOf x).Ok g) {i a : ℕ} (hi : i ∈ nats x.dealers.val)
    (ha : a < (shapeOf x.opened.shape).lots g) : 1 ≤ i ∧ a < 2 ^ 16 ∧ ((countedOf x).cm g i a).length = 64 := by
  obtain ⟨-, -, -, b4, b5, b6⟩ := bodyAt_facts hg (show (shapeOf x.opened.shape).Fits g from hx.1.1)
  have h := hx.2.2 i hi
  have := (b6 _ le_rfl).1
  replace h : (countedOf x).dealings[i - 1]!.length = bodyAt g (shapeOf x.opened.shape) ((shapeOf x.opened.shape).lots g) := h
  exact ⟨(hx.2.1.2 i hi).1, by omega, by rw [Counted.cm, cut_length]; omega⟩

theorem false_opening_spec [X : Ext] (U : Under X O grp g) (x : coordinator.Counted) (hx : (countedOf x).Ok g)
    (s : coordinator.Sought) {L} (hs : Seeks g x s L) (ops : Slice U8) (hl : ops.val.length = 51 * (g.f + 1)) :
    coordinator.Counted.false_opening x grp s ops ⦃ b => (b = 0#u8 ↔ (countedOf x).falseOpening O g L (bytes ops.val) = none) ∧
      ∀ i, (countedOf x).falseOpening O g L (bytes ops.val) = some i → b.val = i ⦄ := by
  obtain ⟨-, -, -, -, s5, s6, s7, -⟩ := group_sizes U.group.ok
  have big := usize_big
  have eb : grp.row.w_bits.val = g.b := by rw [U.group.row]; rfl
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  have l2 : s.dealers.val.length = L.length := by simpa using congrArg List.length h2
  have l3 : s.lots.val.length = L.length := by simpa using congrArg List.length h3
  have l4 : s.digests.val.length = 64 * L.length := by rw [← bytes_length, h4, flatMap_const _ _ fun e he => (h5 e he).2.2]
  obtain ⟨p, hF, hp⟩ : ∃ p : (ℕ × ℕ) × ℕ → Bool, (countedOf x).falseOpening O g L (bytes ops.val) =
      (L.zipIdx.find? p).map (·.1.1) ∧ ∀ e, p e = true ↔ (countedOf x).cm g e.1.1 e.1.2 ≠
      if e.1.2 < (shapeOf x.opened.shape).keyLots then (commitKey O (bytes x.opened.sid.val) e.1.1 e.1.2 (cut (bytes ops.val) (51 * e.2) 51)).1
      else (commitNonce O g.b (bytes x.opened.sid.val) e.1.1 e.1.2 (cut (bytes ops.val) (51 * e.2) 51)).1 :=
    ⟨_, rfl, fun _ => decide_eq_true_iff⟩
  rw [hF]
  have key : ∀ o : Option ((ℕ × ℕ) × ℕ), ∀ b : U8, (∀ e ∈ o, 1 ≤ e.1.1) → b.val = (o.map (·.1.1)).getD 0 →
      (b = 0#u8 ↔ o.map (·.1.1) = none) ∧ ∀ i, o.map (·.1.1) = some i → b.val = i := by
    rintro (_ | e) b h e'
    · exact ⟨⟨fun _ => rfl, fun _ => UScalar.eq_of_val_eq e'⟩, by simp⟩
    · have := h e rfl
      exact ⟨⟨fun c => by rw [c] at e'; simp at e'; omega, by simp⟩, fun i hi => e'.trans (Option.some.inj hi)⟩
  have pos : ∀ k, ∀ e ∈ (L.take k).zipIdx.find? p, 1 ≤ e.1.1 := fun k e he =>
    (h5 _ (List.mem_of_mem_take (List.fst_mem_of_mem_zipIdx (List.mem_of_find?_eq_some he)))).1
  unfold coordinator.Counted.false_opening coordinator.Counted.false_opening_loop
  refine index_loop _ (fun k (y : shape.Group × U8) => y.1 = grp ∧ y.2.val = (((L.take k).zipIdx.find? p).map (·.1.1)).getD 0) _
    0#usize s.dealers.len _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro j it it' ⟨gr, bad⟩ hj e ⟨hg, hb⟩
    obtain rfl : grp = gr := hg.symm
    dsimp only at hb
    have jL : j.val < L.length := by rw [← l2]; simpa using hj
    have e1 : (s.dealers.val[j.val]!).val = L[j.val]!.1 := by rw [← nats_get, h2]; simp [jL]
    have e2 : (s.lots.val[j.val]!).val = L[j.val]!.2 := by rw [← nats_get, h3]; simp [jL]
    obtain ⟨m1, m2, -⟩ := h5 _ (get_mem jL)
    obtain ⟨c, ec, hc⟩ := spec_imp_exists SEED_LEN_spec
    obtain ⟨a, ea, ha⟩ := times c 51 j (by omega) hc
    obtain ⟨u, eu, hu⟩ := times 64#usize 64 j (by omega)
    unfold coordinator.Counted.false_opening_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, vget s.dealers rfl (show j.val < _ by omega),
      vget s.lots rfl (show j.val < _ by omega), ec, ea, eu, lift]
    apply spec_bind (seed_at_spec ops a (by omega))
    intro op hop
    apply spec_bind (key_lots_spec _ hx.1.1.2.2.2)
    intro kl hkl
    have c16 : (UScalar.cast .U16 s.lots.val[j.val]!).val = L[j.val]!.2 := by rw [← e2]; scalar_tac
    refine spec_bind (Pₘ := fun y : shape.Group × A64 × WordsK => y.1 = grp ∧ bytes y.2.1.val =
      if L[j.val]!.2 < (shapeOf x.opened.shape).keyLots
      then (commitKey O (bytes x.opened.sid.val) L[j.val]!.1 L[j.val]!.2 (cut (bytes ops.val) (51 * j.val) 51)).1
      else (commitNonce O g.b (bytes x.opened.sid.val) L[j.val]!.1 L[j.val]!.2 (cut (bytes ops.val) (51 * j.val) 51)).1) ?_ ?_
    · split
      · apply spec_bind (label_commit_key_spec U.runs _ _ _ op)
        rintro ⟨d, p⟩ ⟨hd, -⟩
        rw [c16, e1, hop, ha] at hd
        exact (spec_ok _).2 ⟨rfl, by rw [if_pos (by scalar_tac), ← hd]⟩
      · apply spec_bind (label_commit_nonce_spec U.runs _ _ _ op _ (by omega) (by omega))
        rintro ⟨d, p⟩ ⟨hd, -⟩
        have := congrArg Prod.fst hd
        rw [c16, e1, hop, ha, eb] at this
        exact (spec_ok _).2 ⟨rfl, by rw [if_neg (by scalar_tac)]; exact this⟩
    rintro ⟨gr, d, pad⟩ ⟨hg', hd⟩
    dsimp only at hg' hd
    simp only [uncurry_apply_pair]
    rw [take_succ! L jL, List.zipIdx_append, List.find?_append, List.length_take, min_eq_left jL.le]
    have k := key _ bad (pos j.val) hb
    split
    · have z := Option.map_eq_none_iff.1 (k.1.1 ‹_›)
      apply spec_bind (digest_at_spec _ u d (by rw [deref_val]; omega))
      intro t ht
      rw [deref_val, h4, hu, cut_blocks L _ (fun e he => (h5 e he).2.2) jL, hd] at ht
      have pj : p (L[j.val]!, j.val) = !t := by
        rw [Bool.eq_iff_iff, hp, Bool.not_eq_true', ← Bool.not_eq_true]; exact not_congr ht.symm
      rw [z]
      generalize L[j.val]! = y at pj e1 ⊢
      split
      · exact (spec_ok _).2 ⟨_, rfl, hg', by simp [pj, ‹t = true›, ‹bad = _›]⟩
      · exact (spec_ok _).2 ⟨_, rfl, hg', e1.trans (by simp [pj, ‹¬ t = true›])⟩
    · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1
        (show (L.take j.val).zipIdx.find? p ≠ none from fun z => ‹¬ bad = _› (k.1.2 (by rw [z]; rfl)))
      rw [hy] at hb ⊢
      exact (spec_ok _).2 ⟨_, rfl, hg', hb⟩
  · rintro it it' ⟨gr, bad⟩ e ⟨-, hb⟩
    unfold coordinator.Counted.false_opening_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    have := key _ bad (pos _) hb
    rw [List.take_of_length_le (by simp [l2])] at this
    exact (spec_ok _).2 ⟨_, rfl, this⟩

theorem range_cut {α : Type} (v : List α) (m n : ℕ) : (List.range n).flatMap (fun j => cut v (m * j) m) = v.take (m * n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, Nat.mul_succ, List.take_add, cut]
theorem seeds_as_bytes_spec (v : Slice U32) (n : Usize) (hv : Red v.val) (hn : n.val ≤ 64) (hl : v.val.length = 17 * n.val) :
    coordinator.seeds_as_bytes v n ⦃ r => bytes r.val = seedBytes (fq v.val) ∧ r.val.length = 51 * n.val ⦄ := by
  have big := usize_big
  unfold coordinator.seeds_as_bytes coordinator.seeds_as_bytes_loop
  refine spec_mono (flat_loop _ (fun j => seedBytes (cut (fq v.val) (17 * j) 17)) 51 0#usize n n.val _ (by simp) ?_ ?_)
    fun r hr => ?_
  · intro j it it' o _ hj e ho
    rw [new_val, List.length_nil] at ho
    have hj' : j.val < n.val := by simpa using hj
    obtain ⟨a, ea, ha⟩ := times _ 17 j (by omega) seed_val
    unfold coordinator.seeds_as_bytes_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, ea, lift]
    apply spec_bind (seed_bytes_spec v a hv (by omega))
    intro s hs
    apply spec_bind (aext 51 o s (by omega))
    rintro o1 ⟨b1, l1⟩
    exact (spec_ok _).2 ⟨_, rfl, by rw [b1, hs, ha], by omega⟩
  · intro it it' o e
    unfold coordinator.seeds_as_bytes_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 rfl
  · have e : bytes r.val = seedBytes (fq v.val) := by
      rw [hr.1, show (0#usize).val = 0 from rfl, ← List.range_eq_range', new_val, bytes_nil, List.nil_append]
      simp only [seedBytes]
      rw [← List.flatMap_assoc, range_cut, List.take_of_length_le (by simp [hl])]
    exact ⟨e, by rw [← bytes_length, e, seedBytes, flatMap_const _ _ (m := 3) fun _ _ => le_length _ _, fq_length]; omega⟩

theorem quick_spec [X : Ext] (U : Under X O grp g) (x : coordinator.Counted) (hx : (countedOf x).Ok g) (s : coordinator.Sought)
    {L} (hs : Seeks g x s L) (pts : Slice U32) (rows : Slice (alloc.vec.Vec U32)) (v2 : Refine.Nilas.Rising 128 (nats pts.val))
    (v3 : AllRed rows.val) (v4 : rows.val.length = pts.val.length) (v5 : ∀ r ∈ rows.val, r.val.length = 17 * (g.f + 1)) :
    coordinator.Counted.quick x grp s pts rows ⦃ r =>
      Gives faultOf (fun v : alloc.vec.Vec U8 => bytes v.val) (fun v => v.val.length = 51 * (g.f + 1)) r
        ((countedOf x).quick O g L (nats pts.val) (rowsOf rows.val)) ⦄ := by
  obtain ⟨-, -, -, -, s5, -⟩ := group_sizes U.group.ok
  have hf := U.group.f
  have big := usize_big
  generalize hS : Counted.quick O g _ _ _ _ = S
  unfold Counted.quick at hS
  dsimp only at hS
  obtain ⟨d, ed, hd⟩ := more grp.f (by omega)
  rw [← hf, ← hd, nats_length] at hS
  unfold coordinator.Counted.quick
  simp only [ed, bind_tc_ok]
  split
  · exact (spec_ok _).2 (no hS fun c => absurd c.1 (by scalar_tac)).symm
  have many : d.val ≤ pts.val.length := by scalar_tac
  have row : ∀ j < d.val, (rows.val[j]!).val.length = 17 * (g.f + 1) := fun j hj => v5 _ (get_mem (by omega))
  apply spec_bind (at_zero_spec _ _ d (fun p hp => (v2.2 _ (mem_nats hp)).2.trans_lt (by decide)) v3 (by omega) (by omega) many
    (by omega) fun j hj => (row j hj).trans (row 0 (by omega)).symm)
  rintro v ⟨z1, z2, z3⟩
  rw [row 0 (by omega)] at z2
  rw [fq_eq_points pts.val] at z3
  apply spec_bind (seeds_as_bytes_spec _ d (by rwa [deref_val]) (by omega) (by rw [deref_val]; omega))
  rintro qk ⟨q1, q2⟩
  rw [deref_val, z3] at q1
  rw [← q1] at hS
  apply spec_bind (false_opening_spec U x hx s hs _ (by rw [deref_val]; omega))
  rintro b ⟨f1, -⟩
  rw [deref_val] at f1
  split
  · exact (spec_ok _).2 ⟨yes hS ⟨many, f1.1 ‹_›⟩, by omega⟩
  · exact (spec_ok _).2 (no hS fun c => ‹¬ _› (f1.2 c.2)).symm

theorem openings_spec [X : Ext] (U : Under X O grp g) (x : coordinator.Counted) (hx : (countedOf x).Ok g) (s : coordinator.Sought)
    {L} (hs : Seeks g x s L) (rs : Strings) (seed : A64) : coordinator.Counted.openings x grp s rs seed ⦃ r nm =>
      Gives faultOf (fun v : alloc.vec.Vec U8 => bytes v.val) (fun v => v.val.length = 51 * (g.f + 1)) r
        ((countedOf x).openings O g L (owned rs.val) (bytes seed.val)).1 ∧
      nats nm.val = ((countedOf x).openings O g L (owned rs.val) (bytes seed.val)).2 ⦄ := by
  obtain ⟨-, -, -, -, s5, -⟩ := group_sizes U.group.ok
  have hf := U.group.f
  have big := usize_big
  generalize hS : Counted.openings O g _ _ _ _ = S
  unfold Counted.openings at hS
  dsimp only at hS
  obtain ⟨d, ed, hd⟩ := more grp.f (by omega)
  obtain ⟨n, en, hn⟩ := times _ 17 d (by omega) seed_val
  obtain ⟨a, ea, ha⟩ := times 2#usize 2 shape.SEED (by rw [seed_val]; omega)
  obtain ⟨m, em, hm⟩ := times a 34 d (by omega) (by rw [ha, seed_val])
  rw [← hf, ← hd, ← hn, show 2 * 17 * d.val = m.val by omega, hf] at hS
  unfold coordinator.Counted.openings
  simp only [ed, en, ea, em, bind_tc_ok]
  apply spec_bind (vectors_spec U.group rs n (by omega))
  rintro ⟨pts, rows⟩ ⟨v1, v2, v3, v4, v5⟩
  rw [← v1] at hS
  simp only [uncurry_apply_pair]
  apply spec_bind (label_coordinator_spec U.runs seed m)
  rintro w ⟨w1, w2, w3⟩
  apply spec_bind (robust_spec _ _ grp.f _ n.val (by rwa [deref_val]) (by rwa [deref_val]) (by rwa [deref_val]) (by omega)
    (by rwa [deref_val, deref_val]) (by rwa [deref_val]) (by rw [deref_val]; omega))
  rintro o ⟨o1, o2⟩
  rw [deref_val, deref_val, deref_val, w3, hf] at o1
  dsimp only at hS
  rw [← o1] at hS
  rcases o with _ | ⟨u, liars⟩
  · apply spec_bind (quick_spec U x hx s hs _ _ (by rwa [deref_val]) (by rwa [deref_val]) (by rwa [deref_val, deref_val])
      (by rw [deref_val]; exact fun r hr => (v5 r hr).trans (by omega)))
    intro r hr
    rw [deref_val, deref_val] at hr
    exact (spec_ok _).2 (hS ▸ ⟨hr, rfl⟩)
  obtain ⟨r1, r2, -⟩ := o2 _ rfl
  dsimp only [Option.map] at hS r1 r2 ⊢
  apply spec_bind (seeds_as_bytes_spec _ d (by rwa [deref_val]) (by omega) (by rw [deref_val]; omega))
  rintro fd ⟨g1, g2⟩
  rw [deref_val] at g1
  rw [← g1] at hS
  apply spec_bind (false_opening_spec U x hx s hs _ (by rw [deref_val]; omega))
  rintro b' ⟨f2, f3⟩
  rw [deref_val] at f2 f3
  split
  · rw [f2.1 ‹_›] at hS
    exact (spec_ok _).2 (hS ▸ ⟨⟨rfl, by omega⟩, rfl⟩)
  obtain ⟨i, hi⟩ := Option.ne_none_iff_exists'.1 fun z => ‹¬ b' = _› (f2.2 z)
  rw [hi, ← f3 i hi] at hS
  apply spec_bind (exact_spec _ _ grp.f _ _ (by rwa [deref_val]) (by rwa [deref_val]) (by rwa [deref_val]) (by omega)
    (by rwa [deref_val, deref_val]) (by rw [deref_val, deref_val, r2]; exact v5))
  intro t ht
  rw [deref_val, deref_val, deref_val, deref_val, hf] at ht
  dsimp only at hS
  split
  · rw [if_pos (ht.1 ‹_›)] at hS
    exact (spec_ok _).2 (hS ▸ ⟨rfl, rfl⟩)
  · rw [if_neg (mt ht.2 ‹_›)] at hS
    exact (spec_ok _).2 (hS ▸ ⟨rfl, rfl⟩)

theorem co_open_spec [X : Ext] (U : Under X O grp g) (rs : Strings) (seed : A64) (x : coordinator.Planned)
    (on : bytes x.counted.opened.group.val = g.mark) (hx : CoPlannedGood g x) :
    coordinator.Planned.open x grp rs seed ⦃ r =>
      Goes x keyOf (KeyGood g) r ((coPlannedOf x).open O g (owned rs.val) (bytes seed.val)) ⦄ := by
  obtain ⟨hc, ⟨p1, -, p3, p4, p5⟩, hsum⟩ := hx
  dsimp only [planOf] at p1 p3 p4 p5
  obtain ⟨-, s2, -, -, s5, -⟩ := group_sizes U.group.ok
  have big := usize_big
  have hf : (shapeOf x.counted.opened.shape).Fits g := hc.1.1
  have lK : x.plan.makers.val.length = g.f + 1 := by simpa using p1
  let key (i : ℕ) := (sort O g (shapeOf x.counted.opened.shape) (bytes x.counted.deal.val) i).key
  have kl : ∀ i, key i < (shapeOf x.counted.opened.shape).lots g := fun i =>
    (sort_facts U.group.ok hf _ i).1.trans_le (by unfold Shape.lots; omega)
  have zip : ∀ K : List ℕ, K.zip (K.map key) = K.map fun i => (i, key i) := fun K => by induction K <;> simp [*]
  generalize hS : Planned.open O g _ _ _ = S
  unfold Planned.open at hS
  dsimp only [coPlannedOf, planOf] at hS
  rw [show (fun i => (sort O g (countedOf x.counted).opened.shape (countedOf x.counted).deal i).key) = key from rfl] at hS
  unfold coordinator.Planned.open coordinator.Planned.open_loop
  rw [on_yes U.group on, bind_tc_ok]
  dsimp only
  simp only [vec_clone, bind_tc_ok]
  let I (j : ℕ) (s : alloc.vec.Vec Usize × alloc.vec.Vec U8) : Prop := nats s.1.val = ((nats x.plan.makers.val).take j).map key ∧
    bytes s.2.val = ((nats x.plan.makers.val).take j).flatMap (fun i => (countedOf x.counted).cm g i (key i)) ∧
    s.1.val.length = j ∧ s.2.val.length = 64 * j
  apply spec_bind (index_loop _ I (I (g.f + 1)) 0#usize x.plan.makers.len (_, _) (by simp) ⟨rfl, rfl, rfl, rfl⟩ ?_ ?_)
  rotate_left
  · rintro j it it' ⟨ls, ds⟩ hj e ⟨h1, h2, l1, l2⟩
    dsimp only at h1 h2 l1 l2
    have hj' : j.val < x.plan.makers.val.length := by simpa using hj
    have jn : j.val < (nats x.plan.makers.val).length := by rwa [nats_length]
    unfold coordinator.Planned.open_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, vget x.plan.makers rfl hj']
    apply spec_bind (sort_spec U _ hf _ _)
    intro t ht
    have ek : t.key.val = key _ := congrArg Sorted.key ht
    apply spec_bind (vpush ls _ (by omega))
    rintro ls1 ⟨b1, n1⟩
    apply spec_bind (cm_spec U.group x.counted hc _ t.key (p5 _ (p4 _ (nats_get _ _ ▸ get_mem jn))) (ek ▸ kl _))
    rintro c ⟨c1, c2⟩
    apply spec_bind (vext ds c (by omega))
    rintro ds1 ⟨b2, n2⟩
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_, by dsimp only; omega, by dsimp only; omega⟩ <;> rw [take_succ! _ jn, nats_get]
    · rw [List.map_append, b1, nats_append, h1, List.map_singleton, ← ek]; rfl
    · rw [List.flatMap_append, b2, h2, List.flatMap_singleton, c1, ek]
  · rintro it it' ⟨ls, ds⟩ e h
    unfold coordinator.Planned.open_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [vec_len_val, lK] at h⟩
  rintro ⟨ls, ds⟩ ⟨h1, h2, l1, l2⟩
  dsimp only at h1 h2 l1 l2
  rw [List.take_of_length_le p1.le] at h1 h2
  replace h2 : bytes ds.val = ((nats x.plan.makers.val).zip ((nats x.plan.makers.val).map key)).flatMap
    fun e => (countedOf x.counted).cm g e.1 e.2 := by rw [zip, List.flatMap_map]; exact h2
  simp only [uncurry_apply_pair]
  apply spec_bind (openings_spec U x.counted hc ⟨_, ls, ds⟩ (L := (nats x.plan.makers.val).zip ((nats x.plan.makers.val).map key))
    ⟨by simp [lK], by simp [zip, Function.comp_def], by simp [zip, h1, Function.comp_def], h2, fun e he => by
      rw [zip] at he; obtain ⟨i, hi, rfl⟩ := List.mem_map.1 he; exact cm_length U.group.ok hc (p5 _ (p4 _ hi)) (kl i)⟩ rs seed)
  rintro ⟨ops | k, nm⟩ ⟨hr, hnm⟩
  swap
  · rw [show Counted.openings O g _ _ _ _ = (.error (faultOf k), nats nm.val) from Prod.ext hr hnm.symm] at hS
    exact stops hS.symm
  rw [show Counted.openings O g _ _ _ _ = (.ok (bytes ops.val), nats nm.val) from Prod.ext hr.1 hnm.symm] at hS
  simp only [uncurry_apply_pair] at hS ⊢
  apply spec_bind (open_key_spec U.runs _ _ _ _ _ _ (by rw [deref_val]; omega) (by rw [deref_val, deref_val]; omega)
    (by rw [deref_val, deref_val]; omega) hsum)
  rw [deref_val, deref_val, deref_val, deref_val, h1, h2]
  rintro (t | k) ho
  swap
  · rw [show openKey O (countedOf x.counted).opened.sid _ _ _ _ _ = _ from ho] at hS
    exact stops hS.symm
  rw [show openKey O (countedOf x.counted).opened.sid _ _ _ _ _ = _ from ho.1] at hS
  dsimp only at hS ⊢
  apply spec_bind (public_key_spec U.group t ho.2)
  rintro pk ⟨k1, k2⟩
  rw [← k1] at hS
  apply spec_bind (Refine.Mldsa.public_expand_spec .MlDsa65 _)
  rintro (_ | ky) ⟨x1, x2⟩
  · exact stops (no hS fun c => by have := x1.2 ⟨by rw [deref_val, k2]; rfl, by rw [deref_val]; exact c⟩; simp at this).symm
  dsimp only
  obtain ⟨y1, y2⟩ := x2 ky rfl
  rw [deref_val] at x1 y2
  have lP : x.plan.passing.val.length ≤ g.n := by
    have := (List.subperm_of_subset p3 p5).length_le.trans (rising_facts (show g.Rising (nats x.counted.dealers.val) from hc.2.1)).2
    rwa [nats_length] at this
  apply spec_bind (layout_new_spec U _ hf _ _ (by rw [deref_val]; omega))
  intro y hy
  rw [deref_val] at hy
  have ny : Names g x.counted (layoutOf y) := hy ▸ names_layout U.group.ok hc p5
  have ρ : (bytes pk.val).take 32 = List.ofFn g.a.1 := by rw [k1, PK.encode_form]; exact List.take_left' List.length_ofFn
  refine (spec_ok _).2 ⟨⟨?_, hc, ny.1, ny.2.1, ny.2.2, ρ, y1, y2⟩, nofun⟩
  rw [yes hS (x1.1 rfl).2]
  simp only [keyOf, hy]
  rfl

end Refine.RangeKeys
