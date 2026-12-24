import Refine.StatelessKeygen.Proof.SeedsMake2
/-! # Lists, held bytes, seeds and pair keys -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP
open Refine.Stateless (Brief Words64 str8 ascii Gives)

attribute [local step] view_spec view_at_spec prf_spec
open Seeds
theorem listed_unique {L : Listed} (p : L.Pairwise (·.src < ·.src)) {a b : Header} (ha : a ∈ L) (hb : b ∈ L)
    (e : a.src = b.src) : a = b := by
  induction L with
  | nil => simp at ha
  | cons x L ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 p
    rcases List.mem_cons.1 ha with rfl | ha' <;> rcases List.mem_cons.1 hb with rfl | hb'
    · rfl
    · have := h1 _ hb'; omega
    · have := h1 _ ha'; omega
    · exact ih h2 ha' hb'
/-- A loop over 0..n that appends f i in turn i to a list of pairs. -/
theorem pairs_loop (body : Span × alloc.vec.Vec (Usize × Usize) →
      Result (ControlFlow (Span × alloc.vec.Vec (Usize × Usize)) (alloc.vec.Vec (Usize × Usize))))
    (f : ℕ → List (ℕ × ℕ)) (n : Usize) (s) (L : ℕ) (hL : ∀ i < n.val, (f i).length ≤ L)
    (hs : ∀ (i : Usize) it it' x, i.val < n.val → nextOf it = ok (some i, it') → x.val.length ≤ s.val.length + L * i.val →
      body (it, x) ⦃ r => ∃ y, r = .cont (it', y) ∧ toPairs y.val = toPairs x.val ++ f i.val ⦄)
    (hd : ∀ it it' x, nextOf it = ok (none, it') → body (it, x) ⦃ r => r = .done x ⦄) :
    loop body (⟨0#usize, n⟩, s) ⦃ r => toPairs r.val = toPairs s.val ++ (List.range n.val).flatMap f ∧
      r.val.length ≤ s.val.length + L * n.val ⦄ := by
  refine index_loop _ (fun k x => toPairs x.val = toPairs s.val ++ (List.range k).flatMap f ∧
    x.val.length ≤ s.val.length + L * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' o hi e ⟨h, l⟩
    refine spec_mono (hs i it it' o hi e l) ?_
    rintro _ ⟨o', rfl, e'⟩
    refine ⟨_, rfl, by rw [e', h, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc], ?_⟩
    have := congrArg List.length e'
    have := hL _ hi
    simp only [toPairs, List.length_map, List.length_append] at *
    rw [Nat.mul_succ]; omega
  · rintro it it' o e h
    exact spec_mono (hd it it' o e) fun _ h' => ⟨o, h', h⟩
theorem filter_flatMap {α β : Type} (l : List α) (p : α → Prop) [DecidablePred p] (f : α → List β) :
    (l.filter (p ·)).flatMap f = l.flatMap fun x => if p x then f x else [] := by
  induction l with
  | nil => rfl
  | cons x l ih => by_cases c : p x <;> simp [List.filter_cons, c, ih]
theorem Seeds.cell_put {T : Type} [Inhabited T] (a : Std.Array (Std.Array T 4#usize) 4#usize) (i l : Usize) (x : T) (hi : i.val < 4)
    (hl : l.val < 4) (i' l' : ℕ) : ((a.set i (a.val[i.val]!.set l x)).val[i']!).val[l']! =
      if (i', l') = (i.val, l.val) then x else (a.val[i']!).val[l']! := by
  by_cases p : i' = i.val
  · subst p
    by_cases q : l' = l.val
    · subst q; simp [hi, hl]
    · simp [hi, q, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm q)]
  · simp [p, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm p)]
instance : Inhabited Header := ⟨⟨0, 0, [], [], []⟩⟩
theorem toList_at {L : alloc.vec.Vec keygen.seeds.Header} {k : ℕ} (h : k < L.val.length) : (toList L)[k]! = toHeader L.val[k] := by
  simp [toList, h]
variable [Outside]
/-- The place of the last header of a party, for any list. -/
@[step] theorem listed_at_spec (L : alloc.vec.Vec keygen.seeds.Header) (i : Usize) : keygen.seeds.listed_at L i ⦃ r =>
    match r with
    | none => ∀ g ∈ toList L, g.src ≠ i.val
    | some a => ∃ h : a.val < L.val.length, L.val[a.val].from = i ∧
        ((toList L).Pairwise (·.src < ·.src) → ∀ g ∈ toList L, g.src = i.val → g = toHeader L.val[a.val]) ⦄ := by
  unfold keygen.seeds.listed_at keygen.seeds.listed_at_loop
  try unfold alloc.vec.Vec.deref
  refine index_loop _ (fun k (r : Option Usize) => match r with
    | none => ∀ j < k, ∀ h : j < L.val.length, L.val[j].from ≠ i
    | some a => ∃ h : a.val < L.val.length, L.val[a.val].from = i) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' r hk e hr
    have hk : k.val < L.val.length := by simpa using hk
    simp only [keygen.seeds.listed_at_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, vec_at L k hk]
    split
    · exact (spec_ok _).2 ⟨_, rfl, hk, by assumption⟩
    · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      cases r with
      | some a => exact hr
      | none =>
        intro j hj h
        by_cases q : j = k.val
        · subst q; assumption
        · exact hr j (by omega) h
  · intro it it' r e hr
    simp only [keygen.seeds.listed_at_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    cases r with
    | none =>
      intro g hg
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      exact fun q => hr j (by simpa using hj) hj (UScalar.eq_of_val_eq q)
    | some a =>
      obtain ⟨h, ea⟩ := hr
      refine ⟨h, ea, fun p g hg q => ?_⟩
      exact listed_unique p hg (List.mem_map_of_mem (List.getElem_mem h)) (by rw [q, ← ea]; rfl)
@[step] theorem under_spec (L h) : keygen.seeds.under L h ⦃ r => (r = true → Under (toList L) (toHeader h)) ∧
    ((toList L).Pairwise (·.src < ·.src) → (r = true ↔ Under (toList L) (toHeader h))) ⦄ := by
  unfold keygen.seeds.under
  try unfold alloc.vec.Vec.deref
  step as ⟨o, eo⟩
  cases o with
  | none =>
    refine (spec_ok _).2 ⟨nofun, fun _ => ⟨nofun, ?_⟩⟩
    rintro ⟨g, hg, q, -⟩
    exact absurd q (eo g hg)
  | some a =>
    obtain ⟨ha, e, u⟩ := eo
    step as ⟨g, eg⟩
    simp only [arrays_eq, spec_ok, decide_eq_true_eq, eg]
    have m : toHeader L.val[a.val] ∈ toList L := List.mem_map_of_mem (List.getElem_mem ha)
    have one : L.val[a.val].table = h.table → Under (toList L) (toHeader h) := fun t => ⟨_, m, by simp [toHeader, e], by
      simp [toHeader, t]⟩
    refine ⟨one, fun p => ⟨one, ?_⟩⟩
    rintro ⟨g, hg, q, t⟩
    rw [u p g hg q] at t
    exact arr_ext.2 (strings_inj.1 t)
omit [Outside] in
theorem others_le (a b : ℕ) : (others a b).length ≤ 4 := (List.length_filter_le ..).trans (by simp)
omit [Outside] in
theorem others_three {a : ℕ} (h : a < 4) (b : ℕ) : (others a b).length ≤ 3 := by
  refine le_trans (List.Sublist.length_le (l₂ := others a a) (List.monotone_filter_right _ fun x => by simp +contextual)) ?_
  interval_cases a <;> decide
omit [Outside] in
theorem others_two {a b : ℕ} (ha : a < 4) (hb : b < 4) (ne : a ≠ b) : (others a b).length = 2 := by
  interval_cases a <;> interval_cases b <;> first | decide | exact absurd rfl ne
omit [Outside] in
theorem shared_count (L : Listed) (i j : ℕ) : (shared L i j).length ≤ (others i j).length * L.length := by
  unfold shared
  induction others i j with
  | nil => simp
  | cons l m ih =>
    have := List.length_filter_le (fun g : Header => decide (g.src ≠ l)) L
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons, Nat.succ_mul]
    omega
omit [Outside] in
theorem needed_length (L : Listed) (j : ℕ) : (needed L j).length ≤ 4 * L.length := by
  induction L with
  | nil => simp [needed]
  | cons h L ih =>
    have := others_le h.src j
    simp only [needed, List.flatMap_cons, List.length_append, List.length_map, List.length_cons] at ih ⊢
    omega
omit [Outside] in
theorem needed_le (L : Listed) (j : ℕ) (h : L.Fits) : (needed L j).length ≤ 12 := by
  have : ∀ M : Listed, (∀ g ∈ M, g.Fits) → (needed M j).length ≤ 3 * M.length := by
    intro M hM
    induction M with
    | nil => simp [needed]
    | cons g M ih =>
      have := others_three (hM g (by simp)).1 j
      have := ih fun x hx => hM x (by simp [hx])
      simp only [needed, List.flatMap_cons, List.length_append, List.length_map, List.length_cons] at this ⊢
      omega
  have := this L h.2
  have := h.1
  omega
omit [Outside] in
theorem needed_lt {L : Listed} {j : ℕ} (h : L.Fits) : ∀ x ∈ needed L j, x.1 < 4 ∧ x.2 < 4 := by
  intro x hx
  simp only [needed, List.mem_flatMap, List.mem_map, mem_others] at hx
  obtain ⟨g, hg, l, hl, rfl⟩ := hx
  exact ⟨(h.2 g hg).1, hl.1⟩
omit [Outside] in
theorem mem_needed {L : Listed} {j : ℕ} {x : ℕ × ℕ} :
    x ∈ needed L j ↔ (∃ g ∈ L, g.src = x.1) ∧ x.2 < 4 ∧ x.2 ≠ x.1 ∧ x.2 ≠ j := by
  simp only [needed, List.mem_flatMap, List.mem_map, mem_others]
  constructor
  · rintro ⟨g, hg, l, hl, rfl⟩; exact ⟨⟨g, hg, rfl⟩, hl⟩
  · rintro ⟨⟨g, hg, e⟩, hl⟩; exact ⟨g, hg, x.2, e ▸ hl, by rw [e]⟩
omit [Outside] in
theorem needed_nodup {L : Listed} (j : ℕ) (h : L.Pairwise (·.src < ·.src)) : (needed L j).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun g _ => ((List.nodup_range.filter _).map fun a b e => by simpa using e), h.imp ?_⟩
  intro a b lt
  simp only [Function.onFun, List.disjoint_left, List.mem_map]
  rintro _ ⟨l, -, rfl⟩ ⟨m, -, e⟩
  have := congrArg Prod.fst e
  simp only at this
  omega
omit [Outside] in
theorem mem_shared {L : Listed} {i j : ℕ} {x : ℕ × ℕ} :
    x ∈ shared L i j ↔ (∃ g ∈ L, g.src = x.1) ∧ x.2 < 4 ∧ x.2 ≠ x.1 ∧ x.2 ≠ i ∧ x.2 ≠ j := by
  simp only [shared, List.mem_flatMap, List.mem_map, mem_others, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨l, hl, g, ⟨hg, ne⟩, rfl⟩; exact ⟨⟨g, hg, rfl⟩, hl.1, ne.symm, hl.2⟩
  · rintro ⟨⟨g, hg, e⟩, h1, h2, h3⟩; exact ⟨x.2, ⟨h1, h3⟩, g, ⟨hg, e ▸ h2.symm⟩, by rw [e]⟩
omit [Outside] in
theorem shared_length (L : Listed) (i j : ℕ) : (shared L i j).length ≤ 4 * L.length := by
  exact (shared_count L i j).trans (Nat.mul_le_mul_right _ (others_le i j))
omit [Outside] in
/-- Two parties share two sets. -/
theorem shared_le (L : Listed) {i j : ℕ} (h : L.length ≤ 4) (hi : i < 4) (hj : j < 4) (ne : i ≠ j) : (shared L i j).length ≤ 8 := by
  have := shared_count L i j
  rw [others_two hi hj ne] at this
  omega
omit [Outside] in
theorem shared_lt {L : Listed} {i j : ℕ} (h : L.Fits) : ∀ x ∈ shared L i j, x.1 < 4 ∧ x.2 < 4 := by
  intro x hx
  obtain ⟨⟨g, hg, e⟩, h1, -⟩ := mem_shared.1 hx
  exact ⟨e ▸ (h.2 g hg).1, h1⟩
@[step] theorem needed_spec (L : alloc.vec.Vec keygen.seeds.Header) (j : Usize) (h : L.val.length ≤ 4) :
    keygen.seeds.needed L j ⦃ r => toPairs r.val = needed (toList L) j.val ∧ r.val.length ≤ 16 ⦄ := by
  unfold keygen.seeds.needed keygen.seeds.needed_loop0
  try unfold alloc.vec.Vec.deref
  have := usize_big
  have h4 := parties
  refine spec_mono (pairs_loop _ (fun k => (others (toList L)[k]!.src j.val).map ((toList L)[k]!.src, ·)) L.len _ 4
    (fun i _ => by simpa using others_le _ _) ?_ ?_) ?_
  · intro k it it' x hk e lx
    have hk : k.val < L.val.length := by simpa using hk
    simp only [keygen.seeds.needed_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, vec_at L k hk,
      keygen.seeds.needed_loop0_loop0]
    have lx : x.val.length ≤ 12 := by simp at lx; omega
    step with pairs_loop (fun y => keygen.seeds.needed_loop0_loop0.body j L.val[k.val].from y.1 y.2)
      (fun l => if l ≠ L.val[k.val].from.val ∧ l ≠ j.val then [(L.val[k.val].from.val, l)] else []) params.PARTIES x 1
      (fun l _ => by split <;> simp) (by
        intro l it it' y hl e ly
        simp only [keygen.seeds.needed_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
        split
        · split
          · step as ⟨z, ez⟩
            exact ⟨_, rfl, by simp_all [toPairs]⟩
          · simp_all
        · simp_all) (by intro it it' y e; simp [keygen.seeds.needed_loop0_loop0.body, e]) as ⟨y, ey, _⟩
    refine ⟨_, rfl, ?_⟩
    rw [ey, h4, toList_at hk, ← others_flatMap, List.map_eq_flatMap]; rfl
  · intro it it' x e; simp [keygen.seeds.needed_loop0.body, e]
  · rintro r ⟨e, l⟩
    have := range_flatMap (toList L) fun g => (others g.src j.val).map (g.src, ·)
    rw [show (toList L).length = L.len.val by simp [toList]] at this
    rw [this] at e
    exact ⟨e, by simp at l; omega⟩
@[step] theorem shared_spec (L : alloc.vec.Vec keygen.seeds.Header) (i j : Usize) (h : L.val.length ≤ 4) :
    keygen.seeds.shared L i j ⦃ r => toPairs r.val = shared (toList L) i.val j.val ∧ r.val.length ≤ 16 ⦄ := by
  unfold keygen.seeds.shared keygen.seeds.shared_loop0
  try unfold alloc.vec.Vec.deref
  have := usize_big
  have h4 := parties
  have lL : (toList L).length = L.val.length := by simp [toList]
  refine spec_mono (pairs_loop _ (fun l => if l ≠ i.val ∧ l ≠ j.val then ((toList L).filter (·.src ≠ l)).map (·.src, l) else [])
    params.PARTIES _ 4 (fun l _ => by
      have := List.length_filter_le (fun g : Header => decide (g.src ≠ l)) (toList L)
      split
      · rw [List.length_map]; omega
      · simp) ?_ ?_) ?_
  · intro l it it' x hl e lx
    simp only [keygen.seeds.shared_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, keygen.seeds.shared_loop0_loop0]
    have lx : x.val.length ≤ 12 := by simp at lx; omega
    split
    · split
      · step with pairs_loop (fun y => keygen.seeds.shared_loop0_loop0.body L l y.1 y.2)
          (fun k => if (toList L)[k]!.src ≠ l.val then [((toList L)[k]!.src, l.val)] else []) L.len x 1
          (fun l _ => by split <;> simp) (by
            intro k it it' y hk e ly
            have hk : k.val < L.val.length := by simpa using hk
            simp only [keygen.seeds.shared_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, vec_at L k hk, toList_at hk]
            split
            · step as ⟨z, ez⟩
              exact ⟨_, rfl, by simp_all [toPairs, toHeader]⟩
            · simp_all [toHeader]) (by intro it it' y e; simp [keygen.seeds.shared_loop0_loop0.body, e]) as ⟨y, ey, _⟩
        have c : l.val ≠ i.val ∧ l.val ≠ j.val := by constructor <;> scalar_tac
        refine ⟨_, rfl, ?_⟩
        rw [ey, if_pos c, vec_len_val, ← lL, range_flatMap (toList L) fun g => if g.src ≠ l.val then [(g.src, l.val)] else [],
          List.map_eq_flatMap, filter_flatMap _ fun g : Header => g.src ≠ l.val]
      · simp_all
    · simp_all
  · intro it it' x e; simp [keygen.seeds.shared_loop0.body, e]
  · rintro r ⟨e, l⟩
    rw [h4, ← others_flatMap] at e
    exact ⟨by simpa [toPairs, shared] using e, by simp at l; omega⟩
@[step] theorem bytes_default_spec :
    keygen.seeds.Bytes.Insts.CoreDefaultDefault.default ⦃ b => toHeld b = (fun _ _ => none) ∧ GoodHeld b ⦄ := by
  have e : toHeld ⟨Array.repeat 4#usize (Array.repeat 4#usize (Array.repeat 32#usize 0#u8)),
      Array.repeat 4#usize (Array.repeat 4#usize false)⟩ = fun _ _ => none := by
    funext i l
    refine if_neg ?_
    rintro ⟨hi, hl, h⟩
    interval_cases i <;> interval_cases l <;> simp at h
  have v : keygen.seeds.Bytes.Insts.CoreDefaultDefault.default = ok ⟨Array.repeat 4#usize (Array.repeat 4#usize
      (Array.repeat 32#usize 0#u8)), Array.repeat 4#usize (Array.repeat 4#usize false)⟩ := by
    simp [keygen.seeds.Bytes.Insts.CoreDefaultDefault.default, core.default.DefaultArray.default,
      core.default.DefaultBool.default]; rfl
  rw [v, spec_ok]
  refine ⟨e, fun i hi l hl => ?_⟩
  rw [e]
  interval_cases i <;> interval_cases l <;> rfl
@[step] theorem bytes_put_spec (b : keygen.seeds.Bytes) (i l : Usize) (x) (hi : i.val < 4) (hl : l.val < 4) :
    keygen.seeds.Bytes.put b i l x ⦃ r => toHeld r = (toHeld b).put (i.val, l.val) (bytes x.val) ∧ (GoodHeld b → GoodHeld r) ⦄ := by
  unfold keygen.seeds.Bytes.put
  try unfold alloc.vec.Vec.deref
  step as ⟨a, back, ea, eb⟩
  step as ⟨a1, e1⟩
  step as ⟨a2, back1, e2, eb1⟩
  step as ⟨a3, e3⟩
  have p1 : back a1 = b.b.set i (b.b.val[i.val]!.set l x) := by rw [eb, e1, ea]; simp [hi]
  have p2 : back1 a3 = b.held.set i (b.held.val[i.val]!.set l true) := by rw [eb1, e3, e2]; simp [hi]
  have eb := cell_put b.b i l x hi hl
  have eh := cell_put b.held i l true hi hl
  rw [← p1] at eb
  rw [← p2] at eh
  have e : toHeld ⟨back a1, back1 a3⟩ = (toHeld b).put (i.val, l.val) (bytes x.val) := by
    funext i' l'
    simp only [toHeld, Held.put, eb, eh]
    by_cases c : (i', l') = (i.val, l.val)
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 c
      simp [hi, hl]
    · simp only [c, if_false]
  refine ⟨e, fun g i' hi' l' hl' => ?_⟩
  rw [e, eb, Held.get, Held.put]
  split_ifs
  · rfl
  · exact g _ hi' _ hl'
@[step] theorem keep_part_spec (parts) (i : Usize) (x) (hi : i.val < 4) : keygen.seeds.keep_part parts i x ⦃ r s =>
    toParts s = (toParts parts).keep i.val (toPart x) ∧ (r = false → s = parts) ⦄ := by
  unfold keygen.seeds.keep_part
  try unfold alloc.vec.Vec.deref
  rw [array_at parts i hi, bind_tc_ok]
  have at' : toParts parts i.val = (parts.val[i.val]!).map toPart := by simp [toParts, hi]
  have up : toParts (parts.set i (some x)) = Function.update (toParts parts) i.val (some (toPart x)) := by
    funext j
    by_cases c : j = i.val
    · subst c; simp [toParts, hi]
    · simp [toParts, c, List.getElem?_set_ne (Ne.symm c)]
  simp only [Parts.keep, at']
  cases parts.val[i.val]! with
  | none =>
    simp only [bind_tc_ok, Std.uncurry_apply_pair, if_true]
    step as ⟨a, ea⟩
    simp [ea, up]
  | some old =>
    simp only [bind_tc_ok, Std.uncurry_apply_pair]
    split
    · step as ⟨a, ea⟩
      simp_all [toPart]
    · simp_all [toPart]
@[step] theorem item_for_spec (d : keygen.seeds.Dealing) (j : Usize) :
    keygen.seeds.Dealing.item_for d j ⦃ r => ∀ a ∈ r, a.val < d.items.val.length ⦄ := by
  unfold keygen.seeds.Dealing.item_for keygen.seeds.Dealing.item_for_loop
  try unfold alloc.vec.Vec.deref
  refine index_loop _ (fun _ (r : Option Usize) => ∀ a ∈ r, a.val < d.items.val.length) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' r hk e hr
    have hk : k.val < d.items.val.length := by simpa using hk
    simp only [keygen.seeds.Dealing.item_for_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, vec_at _ k hk]
    split_ifs
    · exact (spec_ok _).2 ⟨_, rfl, by simpa using hk⟩
    · exact (spec_ok _).2 ⟨_, rfl, hr⟩
    · exact (spec_ok _).2 ⟨_, rfl, hr⟩
  · intro it it' r e hr
    simp only [keygen.seeds.Dealing.item_for_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, hr⟩

section
variable {E : Setting} (law : Laws E.toCalls)
include law
@[step] theorem list_valid_spec (ids purpose L) (hi : owned ids.val = E.ids) (hp : bytes purpose.val = E.π) :
    keygen.seeds.list_valid ids purpose L ⦃ r => r = true ↔ E.ValidList (toList L) ⦄ := by
  unfold keygen.seeds.list_valid keygen.seeds.list_valid_loop
  try unfold alloc.vec.Vec.deref
  have h4 := parties
  have first : (if L.len > keygen.seeds.FAULTS then (let i1 := L.len; ok (decide (i1 <= params.PARTIES))) else ok false :
      Result Bool) ⦃ b => b = true ↔ 2 ≤ L.val.length ∧ L.val.length ≤ 4 ⦄ := by
    rw [faults]; split <;> simp only [spec_ok, decide_eq_true_eq, Bool.false_eq_true, false_iff] <;> scalar_tac
  step with first as ⟨b, eb⟩
  refine spec_mono (all_loop _ (fun k => E.ValidHeader (toList L)[k]! ∧ (0 < k → (toList L)[k - 1]!.src < (toList L)[k]!.src))
    0#usize L.len b (by simp) ?_ ?_) ?_
  · intro k it it' x _ hk e
    have hk : k.val < L.val.length := by simpa using hk
    simp only [keygen.seeds.list_valid_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, vec_at L k hk, toList_at hk]
    have two : (if x = true then keygen.seeds.Header.valid L.val[k.val] ids purpose else ok false : Result Bool) ⦃ c =>
        c = true ↔ x = true ∧ E.ValidHeader (toHeader L.val[k.val]) ⦄ := by
      split
      · step as ⟨c, ec⟩
        simp_all
      · simp_all
    step with two as ⟨c, ec⟩
    split
    · have k0 : 0 < k.val := by scalar_tac
      split
      · step as ⟨i, ei⟩
        step as ⟨g, eg⟩
        refine ⟨_, rfl, ?_⟩
        rw [toList_at (show k.val - 1 < _ by omega)]
        simp_all [toHeader]
      · simp_all
    · have k0 : ¬ 0 < k.val := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, by simp [ec, k0]⟩
  · intro it it' x e; simp [keygen.seeds.list_valid_loop.body, e]
  · intro r er
    have lL : (toList L).length = L.val.length := by simp [toList]
    rw [er, eb, Setting.ValidList, vec_len_val, ← lL, and_assoc, ← List.isChain_iff_pairwise, List.isChain_iff_getElem]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => ⟨fun g hg => ?_, fun i hi => ?_⟩, fun h j _ hj => ⟨?_, fun j0 => ?_⟩⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hg
      simpa [hj] using (h j (by simp) hj).1
    · have := (h (i + 1) (by simp) hi).2 (by omega)
      simpa [hi, show i < (toList L).length by omega] using this
    · rw [getElem!_pos _ j hj]; exact h.1 _ (List.getElem_mem hj)
    · have := h.2 (j - 1) (by omega)
      simp only [show j - 1 + 1 = j by omega] at this
      rwa [getElem!_pos _ j hj, getElem!_pos _ (j - 1) (by omega)]
@[step] theorem list_digest_spec (purpose) (L : alloc.vec.Vec keygen.seeds.Header) (hp : bytes purpose.val = E.π)
    (h : L.val.length ≤ 4) : keygen.seeds.list_digest purpose L ⦃ r => bytes r.val = E.lambda (toList L) ⦄ := by
  unfold keygen.seeds.list_digest keygen.seeds.list_digest_loop
  try unfold alloc.vec.Vec.deref
  have := usize_big
  step as ⟨c, ec⟩
  step as ⟨s, es⟩
  step as ⟨c1, e1, l1⟩
  step as ⟨n, en⟩
  step as ⟨c2, e2, l2⟩
  have l0 : c2.bytes.val.length = 68 := by simp_all
  have lp := append_to (fun c : bytes.Code => c.bytes.val)
    (fun (x : Span × bytes.Code) => keygen.seeds.list_digest_loop.body purpose L x.1 x.2)
    (fun k => n4 (toList L)[k]!.src ++ E.tableHash (toList L)[k]!.src (toList L)[k]!.table) L.len c2 68
    (fun _ _ => by simp [Setting.tableHash]) (by
      intro k it it' x hk e lx
      have hk : k.val < L.val.length := by simpa using hk
      simp only [keygen.seeds.list_digest_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, vec_at L k hk, toList_at hk]
      step*
      exact ⟨_, rfl, by simp_all [toHeader]⟩) (by intro it it' x e; simp [keygen.seeds.list_digest_loop.body, e])
  step with lp as ⟨c3, e3, l3⟩
  have lL : (toList L).length = L.val.length := by simp [toList]
  step*
  rw [r_post "list" (by rw [s1_post]; rfl), Seeds.from_val, e3, vec_len_val, ← lL,
    range_flatMap (toList L) fun g => n4 g.src ++ E.tableHash g.src g.table, Setting.lambda]
  simp_all
@[step] theorem set_seeds_spec (kd0 L) (me : Usize) (b) (hL : (toList L).Fits) (hb : GoodHeld b) :
    keygen.seeds.set_seeds kd0 L me b ⦃ r => IsSeeds me.val r (E.setSeed (bytes kd0.val) (toList L) (toHeld b)) ⦄ := by
  unfold keygen.seeds.set_seeds keygen.seeds.set_seeds_loop0
  try unfold alloc.vec.Vec.deref
  have := usize_big
  have h4 := parties
  have lL : (toList L).length = L.val.length := by simp [toList]
  have n4' : L.val.length ≤ 4 := lL ▸ hL.1
  refine index_loop _ (fun k (x : keygen.seeds.Bytes × Std.Array (Std.Array U8 32#usize) 4#usize) => x.1 = b ∧
    ∀ l < k, l ≠ me.val → bytes (x.2.val[l]!).val = E.setSeed (bytes kd0.val) (toList L) (toHeld b) l) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · rintro l it it' ⟨b', a⟩ hl e ⟨rfl, ha⟩
    have hl : l.val < 4 := by omega
    simp only [keygen.seeds.set_seeds_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    split
    · step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨c, ec⟩
      step as ⟨s, es⟩
      step as ⟨c1, ec1, l1⟩
      step as ⟨i3, e3⟩
      step as ⟨c2, ec2, l2⟩
      have l0 : c2.bytes.val.length = 68 := by simp_all
      have inner : keygen.seeds.set_seeds_loop0_loop0 ⟨0#usize, L.len⟩ L b' l c2 ⦃ y z => y = b' ∧ bytes z.bytes.val =
          bytes c2.bytes.val ++ ((toList L).filter (·.src ≠ l.val)).flatMap (fun g => n4 g.src ++ (toHeld b').get (g.src, l.val)) ∧
          z.bytes.val.length ≤ 212 ⦄ := by
        unfold keygen.seeds.set_seeds_loop0_loop0
        refine index_loop _ (fun k (z : bytes.Code) => bytes z.bytes.val = bytes c2.bytes.val ++
          (((toList L).take k).filter (·.src ≠ l.val)).flatMap (fun g => n4 g.src ++ (toHeld b').get (g.src, l.val)) ∧
          z.bytes.val.length ≤ 68 + 36 * k) _ _ _ _ (by simp) (by simp [l0]) ?_ ?_
        · rintro k it it' z hk e ⟨h1, h2⟩
          have hk : k.val < L.val.length := by simpa using hk
          have tk : (toList L).take (k.val + 1) = (toList L).take k.val ++ [toHeader L.val[k.val]] := by
            rw [List.take_succ_eq_append_getElem (by omega)]; simp [toList]
          have hf : L.val[k.val].from.val < 4 := (hL.2 _ (List.mem_map_of_mem (List.getElem_mem hk))).1
          simp only [keygen.seeds.set_seeds_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, vec_at L k hk,
            array_at b'.b _ hf, array_at (N := 4#usize) _ l hl]
          split
          · have ne : L.val[k.val].from.val ≠ l.val := by scalar_tac
            step*
            refine ⟨_, rfl, ?_, by simp_all; omega⟩
            rw [code2_post, c_post, h1, s_post, i_post, to_slice_val, hb _ hf _ hl, tk]
            simp [toHeader, ne]
          · have eq : L.val[k.val].from.val = l.val := by scalar_tac
            exact (spec_ok _).2 ⟨_, rfl, by rw [h1, tk]; simp [toHeader, eq], by omega⟩
        · rintro it it' z e ⟨h1, h2⟩
          simp only [keygen.seeds.set_seeds_loop0_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
          rw [vec_len_val] at h1 h2
          exact ⟨_, rfl, rfl, by rw [h1, List.take_of_length_le (by omega)], by omega⟩
      step with inner as ⟨y, z, ey, ez, lz⟩
      step as ⟨s1, es1⟩
      have dz : z.bytes.deref.val.length = z.bytes.val.length := by rw [deref_val]
      step as ⟨key, ek⟩
      step as ⟨a1, ea⟩
      step
      refine ⟨_, rfl, ey, fun i hi ne => ?_⟩
      by_cases q : i = l.val
      · subst q
        have := ek "set-seed" (by rw [es1]; rfl)
        simp_all [Setting.setSeed]
      · rw [← ha i (by omega) ne]
        simp [ea, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm q)]
    · have eq : l.val = me.val := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, rfl, fun i hi ne => ha i (by omega) ne⟩
  · rintro it it' ⟨b', a⟩ e ⟨-, ha⟩
    simp only [keygen.seeds.set_seeds_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, fun l hl ne => ha l (by omega) ne⟩
@[step] theorem pair_key_spec (kd0) (me j : Usize) (sigma) (x : keygen.seeds.Part) :
    keygen.seeds.pair_key kd0 me j sigma x ⦃ r => bytes r.val = (E.G "pair-key" (bytes kd0.val ++
      if me.val < j.val then E.part (bytes sigma.val) j.val ++ bytes x.p.val
      else bytes x.p.val ++ E.part (bytes sigma.val) j.val)).take 32 ⦄ := by
  unfold keygen.seeds.pair_key
  try unfold alloc.vec.Vec.deref
  have := usize_big
  step as ⟨mine, em⟩
  split
  · have c : me.val < j.val := by scalar_tac
    simp only [bind_assoc_eq]
    step*
    rw [key_post "pair-key" (by rw [s_post]; rfl)]
    simp_all
  · have c : ¬ me.val < j.val := by scalar_tac
    simp only [bind_assoc_eq]
    step*
    rw [key_post "pair-key" (by rw [s_post]; rfl), if_neg c]
    simp_all
@[step] theorem pair_keys_spec (kd0) (me : Usize) (sigma parts) : keygen.seeds.pair_keys kd0 me sigma parts ⦃ r =>
    toKeys r = E.pairKey (bytes kd0.val) (bytes sigma.val) (toParts parts) me.val ⦄ := by
  unfold keygen.seeds.pair_keys keygen.seeds.pair_keys_loop
  try unfold alloc.vec.Vec.deref
  have h4 := parties
  refine index_loop _ (fun k (a : Std.Array (Option (Std.Array U8 32#usize)) 4#usize) => ∀ i, toKeys a i =
    if i < k then E.pairKey (bytes kd0.val) (bytes sigma.val) (toParts parts) me.val i else none) _ _ _ _ (by simp)
    (by intro i; rcases i with _ | _ | _ | _ | i <;> simp [toKeys]) ?_ ?_
  · intro k it it' a hk e ha
    have hk : k.val < 4 := by omega
    simp only [keygen.seeds.pair_keys_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, array_at parts k hk]
    have at' : toParts parts k.val = (parts.val[k.val]!).map toPart := by simp [toParts, hk]
    have same : E.pairKey (bytes kd0.val) (bytes sigma.val) (toParts parts) me.val k.val = none → ∀ i, toKeys a i =
        if i < k.val + 1 then E.pairKey (bytes kd0.val) (bytes sigma.val) (toParts parts) me.val i else none := by
      intro n i
      rw [ha i]
      by_cases c : i = k.val
      · simp [c, n]
      · simp only [show i < k.val + 1 ↔ i < k.val by omega]
    cases ep : parts.val[k.val]! with
    | none => exact (spec_ok _).2 ⟨_, rfl, same (by simp [Setting.pairKey, Setting.partsOf, at', ep])⟩
    | some x =>
      dsimp only
      split
      · have ne : k.val ≠ me.val := by scalar_tac
        step as ⟨y, ey⟩
        step as ⟨a1, e1⟩
        refine ⟨_, rfl, fun i => ?_⟩
        by_cases c : i = k.val
        · subst c; rw [ep] at at'; simp [toKeys, e1, hk, ey, Setting.pairKey, Setting.partsOf, at', ne, toPart]
        · simp only [show i < k.val + 1 ↔ i < k.val by omega, ← ha i]
          simp [toKeys, e1, List.getElem?_set_ne (Ne.symm c)]
      · have eq : k.val = me.val := by scalar_tac
        exact (spec_ok _).2 ⟨_, rfl, same (by simp [Setting.pairKey, Setting.partsOf, eq])⟩
  · intro it it' a e ha
    simp only [keygen.seeds.pair_keys_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, funext fun i => ?_⟩
    rw [ha i, h4]
    split
    · rfl
    · simp [Setting.pairKey, Setting.partsOf, toParts, List.getElem?_eq_none (show parts.val.length ≤ i by simp; omega)]
end

end Refine.StatelessKeygen
