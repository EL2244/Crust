import Refine.Frazil.Proof.Keygen.Compare
/-! # The calls of tree.rs -/
noncomputable section
namespace Refine.Frazil.Keygen.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Classical
open Refine.SeedEngine.Large

abbrev Pair := Std.Array U64 2#usize
/-- The two words hold the node. -/
def IsNode (a : Pair) (x : Node) : Prop := nats a.val = [x.1.val, x.2.val]
def AreNodes (v : List Pair) (l : List Node) : Prop := v.map (nats ·.val) = l.map fun x => [x.1.val, x.2.val]
theorem AreNodes.length {v l} (h : AreNodes v l) : v.length = l.length := by simpa using congrArg List.length h
theorem AreNodes.get {v l} (h : AreNodes v l) {i : ℕ} (hi : i < v.length) : IsNode v[i] l[i]! := by
  have hl := h.length
  have := congrArg (·[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hl ▸ hi), Option.map_some] at this
  rw [getElem!_pos l i (hl ▸ hi)]
  exact Option.some.inj this
theorem areNodes_of {v : List Pair} {l : List Node} (hl : v.length = l.length) (h : ∀ i (hi : i < v.length), IsNode v[i] l[i]!) :
    AreNodes v l :=
  List.ext_getElem (by simpa using hl) fun i h1 h2 => by
    have := h i (by simpa using h1)
    rw [getElem!_pos l i (by simpa using h2)] at this
    simpa [IsNode] using this
theorem AreNodes.snoc {v l a x} (h : AreNodes v l) (h' : IsNode a x) : AreNodes (v ++ [a]) (l ++ [x]) := by
  simp only [AreNodes, List.map_append, List.map_cons, List.map_nil] at *
  rw [h, h']
theorem isNode_make {a b : U64} {x y : Fp} (ha : IsP a x) (hb : IsP b y) : IsNode (Array.make 2#usize [a, b]) (x, y) := by
  simp [IsNode, Array.make, nats, val_of ha, val_of hb]
theorem IsNode.parts {a : Pair} {x : Node} (h : IsNode a x) : IsP (a.val[0]'(by simp)) x.1 ∧ IsP (a.val[1]'(by simp)) x.2 := by
  have h0 := congrArg (·[0]?) h
  have h1 := congrArg (·[1]?) h
  simp only [nats, List.getElem?_map, List.getElem?_eq_getElem (show 0 < a.val.length by simp),
    List.getElem?_eq_getElem (show 1 < a.val.length by simp), Option.map_some] at h0 h1
  exact ⟨isP_of_val (Option.some.inj h0), isP_of_val (Option.some.inj h1)⟩
theorem isP_zero : IsP 0#u64 0 := isP_of_val rfl
theorem isP_one : IsP 1#u64 1 := isP_of_val (by decide +kernel)

theorem flatten_length {α : Type} {w : ℕ} : ∀ {rows : List (List α)}, (∀ r ∈ rows, r.length = w) → rows.flatten.length = rows.length * w
  | [], _ => by simp
  | r :: rows, h => by
    rw [List.flatten_cons, List.length_append, flatten_length fun x hx => h x (List.mem_cons_of_mem _ hx), h r List.mem_cons_self]
    simp [Nat.succ_mul, Nat.add_comm]
theorem flatten_get {α : Type} [Inhabited α] {w : ℕ} : ∀ {rows : List (List α)}, (∀ r ∈ rows, r.length = w) → ∀ c < rows.length, ∀ j < w,
    rows.flatten[c * w + j]! = (rows[c]!)[j]!
  | [], _, _, hc, _, _ => absurd hc (by simp)
  | r :: rows, h, c, hc, j, hj => by
    have hr := h r List.mem_cons_self
    rw [List.flatten_cons]
    cases c with
    | zero => simp [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (hr ▸ hj)]
    | succ c =>
      have := flatten_get (fun x hx => h x (List.mem_cons_of_mem _ hx)) c (by simpa using hc) j hj
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by rw [hr, Nat.succ_mul]; omega),
        show (c + 1) * w + j - r.length = c * w + j by rw [hr, Nat.succ_mul]; omega, ← List.getElem!_eq_getElem?_getD, this]
      simp
theorem place_lt {c n j w : ℕ} (hc : c < n) (hj : j < w) : c * w + j < n * w := by
  have : (c + 1) * w ≤ n * w := Nat.mul_le_mul_right _ hc
  rw [Nat.succ_mul] at this
  omega
theorem small_mul {a b : ℕ} (ha : a ≤ 64) (hb : b ≤ 64) : a * b ≤ 4096 := Nat.mul_le_mul ha hb

@[step] theorem new_spec (w n : Usize) (hw : w.val ≤ 64) (hn : n.val ≤ 64) : keygen.tree.Tree.new w n ⦃ t => IsLevel t ⟨w.val, []⟩ ⦄ := by
  unfold keygen.tree.Tree.new
  have := small_mul hw hn
  step as ⟨i, hi⟩
  exact ⟨⟨rfl, by simp⟩, rfl⟩
@[step] theorem products_spec (w : Usize) (h : 2 ≤ w.val) : keygen.tree.products w ⦃ r => r.val = products w.val ⦄ := by
  unfold keygen.tree.products products
  step*

theorem add_level (t T) (h : IsLevel t T) (hw : T.width ≤ 64) (hr : T.rows.length ≤ 64) (x : Slice U64) (y : U64)
    (hx : RedP (x.val.take T.width)) (hl : T.width ≤ x.val.length) :
    keygen.tree.Tree.add t x y ⦃ t' => IsLevel t' (T.add (residues x.val) y.val) ⦄ := by
  unfold keygen.tree.Tree.add
  have e0 := h.width.1
  have hn : t.nodes.val.length ≤ 4096 := by
    rw [AreNodes.length h.nodes, flatten_length h.width.2]; exact small_mul hr hw
  have : keygen.tree.Tree.add_loop ⟨0#usize, t.width⟩ t.nodes x y ⦃ v =>
      AreNodes v.val (T.rows.flatten ++ leaves T.width (residues x.val) y.val) ⦄ := by
    unfold keygen.tree.Tree.add_loop
    refine index_loop _ (fun k (v : alloc.vec.Vec Pair) => AreNodes v.val (T.rows.flatten ++ leaves k (residues x.val) y.val)) _ _ _ _
      (by simp) (by rw [show leaves _ _ _ = [] from rfl, List.append_nil]; exact h.nodes) ?_ ?_
    · intro i it it' v hi e hv
      have hvl := hv.length
      have := AreNodes.length h.nodes
      simp only [List.length_append, leaves, List.length_map, List.length_range] at hvl
      unfold keygen.tree.Tree.add_loop.body
      simp only [e, bind_tc_ok]
      step as ⟨b, hb⟩
      have hb' : b.val < P := hx _ (by rw [hb]; exact List.mem_iff_getElem.2 ⟨i.val, by simp; omega, by simp⟩)
      step with sub_spec 1#u64 b isP_one.1 hb' as ⟨o, ho⟩
      rw [isP_one.2] at ho
      step as ⟨s, hs⟩
      step as ⟨u, hu⟩
      have bit : u = 1#u64 ↔ y.val.testBit i.val := by
        rw [UScalar.eq_equiv, hu, UScalar.val_and, hs, Nat.testBit, Nat.and_comm 1]
        simp
      have eb : (residues x.val)[i.val]! = resP b := by rw [residues_get (by omega), hb]
      have step : leaves (i.val + 1) (residues x.val) y.val = leaves i.val (residues x.val) y.val ++
          [if y.val.testBit i.val then (1 - resP b, resP b) else (0, 1 - resP b)] := by simp [leaves, List.range_succ, ← eb]
      rw [step, ← List.append_assoc]
      split
      · rename_i c
        step as ⟨b', hb2⟩
        step as ⟨v', hv'⟩
        refine ⟨_, rfl, ?_⟩
        rw [hv', if_pos (bit.1 c), hb2, ← hb]
        exact hv.snoc (isNode_make ho (isP_self hb'))
      · rename_i c
        step as ⟨v', hv'⟩
        refine ⟨_, rfl, ?_⟩
        rw [hv', if_neg fun h => c (bit.2 h)]
        exact hv.snoc (isNode_make isP_zero ho)
    · intro it it' v e hv
      unfold keygen.tree.Tree.add_loop.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, e0 ▸ hv⟩
  step with this as ⟨v, hv⟩
  refine ⟨⟨e0, fun r hr => ?_⟩, by simpa [Level.add, AreNodes] using hv⟩
  rcases List.mem_append.1 hr with hr | hr
  · exact h.width.2 r hr
  · rw [List.mem_singleton.1 hr]; simp [leaves, Level.add]

/-- The three vectors hold these forms. -/
def HoldForms (f : keygen.tree.Forms) (l : List (Fp × Fp × Fp)) : Prop :=
  Hold f.left.val (l.map (·.1)) ∧ Hold f.right.val (l.map (·.2.1)) ∧ Hold f.linear.val (l.map (·.2.2))
theorem node_at {t T} (h : IsLevel t T) {c j : ℕ} (hc : c < T.rows.length) (hj : j < T.width) :
    ∃ hi : c * T.width + j < t.nodes.val.length, IsNode t.nodes.val[c * T.width + j] (T.rows[c]!)[j]! := by
  have hi : c * T.width + j < t.nodes.val.length := by
    rw [AreNodes.length h.nodes, flatten_length h.width.2]; exact place_lt hc hj
  exact ⟨hi, flatten_get h.width.2 c hc j hj ▸ AreNodes.get h.nodes hi⟩

theorem pair_spec (t T) (h : IsLevel t T) (hw : T.width ≤ 64) (hr : T.rows.length ≤ 64) (c i : Usize) (hc : c.val < T.rows.length)
    (hi : i.val < T.width / 2) (f l) (hf : HoldForms f l) (hl : l.length < 2 ^ 20) :
    keygen.tree.Tree.pair t c i f ⦃ f' => let v := T.rows[c.val]!
      HoldForms f' (l ++ ((v[2 * i.val + 1]!.2, v[2 * i.val]!.1, v[2 * i.val + 1]!.1) ::
        if i.val = 0 then [] else [(v[2 * i.val + 1]!.2, v[2 * i.val]!.2, 0)])) ⦄ := by
  unfold keygen.tree.Tree.pair
  have e0 := h.width.1
  obtain ⟨l1, n1⟩ := node_at h hc (j := 2 * i.val) (by omega)
  obtain ⟨l2, n2⟩ := node_at h hc (j := 2 * i.val + 1) (by omega)
  have := small_mul (hc.le.trans hr) hw
  have a1 := hf.1.length
  have a2 := hf.2.1.length
  have a3 := hf.2.2.length
  simp only [List.length_map] at a1 a2 a3
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  rw [e0] at h1
  step as ⟨low, hlow⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  rw [e0] at h4
  step as ⟨high, hhigh⟩
  have m1 : IsNode low (T.rows[c.val]!)[2 * i.val]! := by rw [hlow]; convert n1 using 2; omega
  have m2 : IsNode high (T.rows[c.val]!)[2 * i.val + 1]! := by rw [hhigh]; convert n2 using 2; omega
  step as ⟨x1, e1⟩
  step as ⟨v1, w1⟩
  step as ⟨x2, e2⟩
  step as ⟨v2, w2⟩
  step as ⟨x3, e3⟩
  step as ⟨v3, w3⟩
  have s1 := hf.1.snoc (e1 ▸ m2.parts.2)
  have s2 := hf.2.1.snoc (e2 ▸ m1.parts.1)
  have s3 := hf.2.2.snoc (e3 ▸ m2.parts.1)
  rw [← w1] at s1; rw [← w2] at s2; rw [← w3] at s3
  split
  · rename_i c0
    have b1 := s1.length
    have b2 := s2.length
    have b3 := s3.length
    simp only [List.length_append, List.length_map, List.length_singleton] at b1 b2 b3
    step as ⟨x4, e4⟩
    step as ⟨v4, w4⟩
    step as ⟨x5, e5⟩
    step as ⟨v5, w5⟩
    step as ⟨v6, w6⟩
    rw [if_neg (by scalar_tac)]
    exact ⟨by simpa only [w4, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append] using s1.snoc (e4 ▸ m2.parts.2),
      by simpa only [w5, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append] using s2.snoc (e5 ▸ m1.parts.2),
      by simpa only [w6, List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append] using s3.snoc isP_zero⟩
  · rename_i c0
    refine (spec_ok _).2 ?_
    rw [if_pos (by scalar_tac)]
    exact ⟨by simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append] using s1, by simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append] using s2,
      by simpa only [List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append] using s3⟩

theorem forms_length {T : Level} (h : ∀ r ∈ T.rows, r.length = T.width) : T.forms.length = T.rows.length * products T.width := by
  rw [Level.forms, List.flatMap_def, flatten_length (w := products T.width), List.length_map]
  intro r hr
  obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr
  rw [formsOf_length, h v hv]
theorem count_eq {t T} (h : IsLevel t T) (h2 : 2 ≤ T.width) : t.nodes.val.length / t.width.val = T.rows.length := by
  rw [AreNodes.length h.nodes, flatten_length h.width.2, h.width.1, Nat.mul_div_cancel _ (by omega)]

theorem forms_level (t T) (h : IsLevel t T) (hw : T.width ≤ 64) (hr : T.rows.length ≤ 64) (h2 : 2 ≤ T.width) :
    keygen.tree.Tree.forms t ⦃ f => HoldForms f T.forms ⦄ := by
  unfold keygen.tree.Tree.forms
  have e0 := h.width.1
  have hc := count_eq h h2
  step as ⟨n, hn⟩
  step as ⟨p, hp⟩
  have : n.val * p.val ≤ 4096 := small_mul (by simp at hn; omega) (by rw [hp, products]; omega)
  step as ⟨k, hk⟩
  step as ⟨m, hm⟩
  have em : m.val = T.rows.length := by simp at hm; omega
  unfold keygen.tree.Tree.forms_loop0
  refine index_loop _ (fun k f => HoldForms f ((T.rows.take k).flatMap formsOf)) _ _ _ _ (by simp) ⟨hold_nil, hold_nil, hold_nil⟩ ?_ ?_
  · intro c it it' f hc' e hf
    unfold keygen.tree.Tree.forms_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨q, hq⟩
    have before : ((T.rows.take c.val).flatMap formsOf).length ≤ 4096 := by
      have := forms_length (T := ⟨T.width, T.rows.take c.val⟩) fun r hr => h.width.2 r (List.mem_of_mem_take hr)
      rw [Level.forms] at this
      rw [this]
      exact small_mul (by simp; omega) (by simp [products]; omega)
    have inner : keygen.tree.Tree.forms_loop0_loop0 ⟨0#usize, q⟩ t.width t.nodes f c ⦃ f' =>
        HoldForms f' ((T.rows.take c.val).flatMap formsOf ++ pairs T.rows[c.val]! q.val) ⦄ := by
      unfold keygen.tree.Tree.forms_loop0_loop0
      refine index_loop _ (fun k f => HoldForms f ((T.rows.take c.val).flatMap formsOf ++ pairs T.rows[c.val]! k)) _ _ _ _ (by simp)
        (by simpa [pairs] using hf) ?_ ?_
      · intro i it it' f hi e hf
        unfold keygen.tree.Tree.forms_loop0_loop0.body
        simp only [e, bind_tc_ok]
        step with pair_spec t T h hw hr c i (by omega) (by omega) f _ hf (by rw [List.length_append, pairs_length]; omega) as ⟨f', hf'⟩
        exact ⟨_, rfl, by rwa [pairs_succ, ← List.append_assoc]⟩
      · intro it it' f e hf
        unfold keygen.tree.Tree.forms_loop0_loop0.body
        simp only [e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, hf⟩
    step with inner as ⟨f', hf'⟩
    refine ⟨_, rfl, ?_⟩
    have hc2 : c.val < T.rows.length := by omega
    rw [getElem!_pos T.rows c.val hc2] at hf'
    rw [List.take_succ_eq_append_getElem hc2, List.flatMap_append, List.flatMap_singleton, formsOf_eq,
      h.width.2 _ (List.getElem_mem hc2), ← e0, ← hq]
    exact hf'
  · intro it it' f e hf
    unfold keygen.tree.Tree.forms_loop0.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [em, List.take_length] at hf

theorem joined_spec (w : Usize) (v : alloc.vec.Vec Pair) (W : ℕ) (hW : w.val = W) (h2 : 2 ≤ W) (hw : W ≤ 64) (kept : Slice U64)
    (hk : RedP kept.val) (c i : Usize) (n : ℕ) (hc : c.val < n) (hn : n ≤ 64) (hl : n * products W ≤ kept.val.length) (hi : i.val < (W + 1) / 2)
    (row : List Node) (hrow : row.length = W)
    (last : 2 * i.val + 1 = W → ∃ h : c.val * W + 2 * i.val < v.val.length, IsNode v.val[c.val * W + 2 * i.val] row[2 * i.val]!) :
    keygen.tree.Tree.joined ⟨w, v⟩ kept c i ⦃ a => IsNode a (joinedOf row ((residues kept.val).drop (c.val * products W)))[i.val]! ⦄ := by
  unfold keygen.tree.Tree.joined
  have hp : products W ≤ 64 := by rw [products]; omega
  have h1 := small_mul (hc.le.trans hn) hp
  have h1' := small_mul (hc.le.trans hn) hw
  have get (j : ℕ) (hj : j < products W) : ∃ h : c.val * products W + j < kept.val.length,
      IsP kept.val[c.val * products W + j] ((residues kept.val).drop (c.val * products W))[j]! := by
    have := place_lt hc hj
    refine ⟨by omega, ?_⟩
    rw [getElem!_pos _ j (by simp [residues]; omega), List.getElem_drop]
    simpa [residues] using isP_self (hk _ (List.getElem_mem _))
  rw [getElem!_pos _ i.val (by simpa [joinedOf, hrow] using hi)]
  simp only [joinedOf, List.getElem_map, List.getElem_range, hrow]
  step as ⟨p, ep⟩
  rw [hW] at ep
  step as ⟨a, ea⟩
  rw [ep] at ea
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  by_cases c1' : 2 * i.val + 1 = W
  · rw [if_pos (show i3 = w from UScalar.eq_of_val_eq (by omega))]
    obtain ⟨l1, n1⟩ := last c1'
    step as ⟨i4, e4⟩
    rw [hW] at e4
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨x, ex⟩
    rw [if_pos c1', ex]
    convert n1 using 2; omega
  · rw [if_neg (show ¬ i3 = w from fun e => by rw [e] at e3; omega), if_neg c1']
    by_cases c2' : i.val = 0
    · obtain ⟨l0, g0⟩ := get 0 (by rw [products]; omega)
      rw [if_pos (show i = 0#usize from UScalar.eq_of_val_eq c2'), if_pos c2']
      step as ⟨x, ex⟩
      exact isNode_make (by rw [ex]; convert g0 using 2) isP_zero
    · rw [if_neg (show ¬ i = 0#usize from fun e => c2' (by rw [e]; rfl)), if_neg c2']
      obtain ⟨l0, g0⟩ := get (2 * i.val - 1) (by rw [products]; omega)
      obtain ⟨l1, g1⟩ := get (2 * i.val) (by rw [products]; omega)
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      step as ⟨i6, e6⟩
      step as ⟨x, ex⟩
      step as ⟨i8, e8⟩
      step as ⟨i9, e9⟩
      step as ⟨y, ey⟩
      exact isNode_make (by rw [ex]; convert g0 using 2; omega) (by rw [ey]; convert g1 using 2; omega)

/-- The first k places hold the new nodes, and the others are as they were. -/
def Upto (new : List Node) (old : List Pair) (k : ℕ) (v : List Pair) : Prop :=
  v.length = old.length ∧ (∀ j (h : j < v.length), j < k → IsNode v[j] new[j]!) ∧ ∀ j, k ≤ j → v[j]? = old[j]?

theorem take_level (t T) (h : IsLevel t T) (hw : T.width ≤ 64) (hr : T.rows.length ≤ 64) (h2 : 2 ≤ T.width) (kept : Slice U64)
    (hk : RedP kept.val) (hl : T.rows.length * products T.width ≤ kept.val.length) :
    keygen.tree.Tree.take t kept ⦃ t' => IsLevel t' (T.take (residues kept.val)) ⦄ := by
  unfold keygen.tree.Tree.take
  have e0 := h.width.1
  have hc := count_eq h h2
  have hn : t.nodes.val.length = T.rows.length * T.width := by rw [AreNodes.length h.nodes, flatten_length h.width.2]
  set N := T.take (residues kept.val) with hN
  have rowsN : ∀ r ∈ N.rows, r.length = N.width := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hr
    simp only [hN, Level.take, List.length_mapIdx] at hi
    simp [hN, Level.take, joinedOf, h.width.2 _ (List.getElem_mem hi)]
  have lenN : N.rows.length = T.rows.length := by simp [hN, Level.take]
  step as ⟨nx, enx⟩
  have enx' : nx.val = N.width := by rw [enx, e0]; simp [hN, Level.take]
  have nle : N.width ≤ T.width := by simp only [hN, Level.take]; omega
  step as ⟨n, en⟩
  have en' : n.val = T.rows.length := by simp at en; omega
  have outer : keygen.tree.Tree.take_loop0 ⟨0#usize, n⟩ t.width t.nodes kept nx ⦃ v =>
      Upto N.rows.flatten t.nodes.val (T.rows.length * N.width) v.val ⦄ := by
    unfold keygen.tree.Tree.take_loop0
    refine index_loop _ (fun c (v : alloc.vec.Vec Pair) => Upto N.rows.flatten t.nodes.val (c * N.width) v.val) _ _ _ _ (by simp)
      ⟨rfl, by simp, fun _ _ => rfl⟩ ?_ ?_
    · intro c it it' v hc' e hv
      unfold keygen.tree.Tree.take_loop0.body
      simp only [e, bind_tc_ok]
      have hc2 : c.val < T.rows.length := by omega
      have inner : keygen.tree.Tree.take_loop0_loop0 ⟨0#usize, nx⟩ t.width v kept nx c ⦃ v' =>
          Upto N.rows.flatten t.nodes.val (c.val * N.width + nx.val) v'.val ⦄ := by
        unfold keygen.tree.Tree.take_loop0_loop0
        refine index_loop _ (fun i (v : alloc.vec.Vec Pair) => Upto N.rows.flatten t.nodes.val (c.val * N.width + i) v.val) _ _ _ _
          (by simp) hv ?_ ?_
        · intro i it it' v hi e hv
          unfold keygen.tree.Tree.take_loop0_loop0.body
          simp only [e, bind_tc_ok]
          have m1 : c.val * N.width ≤ c.val * T.width := Nat.mul_le_mul_left _ nle
          have m2 := place_lt hc2 (show i.val < T.width by omega)
          have m3 := small_mul (hc2.le.trans hr) hw
          have := hv.1
          step with joined_spec t.width v T.width e0 h2 hw kept hk c i _ hc2 hr hl (by rw [enx'] at hi; exact hi) T.rows[c.val]!
            (by rw [getElem!_pos T.rows c.val hc2]; exact h.width.2 _ (List.getElem_mem _)) (fun e1 => by
              obtain ⟨l1, n1⟩ := node_at h hc2 (j := 2 * i.val) (by omega)
              have := hv.2.2 (c.val * T.width + 2 * i.val) (by omega)
              rw [List.getElem?_eq_getElem l1, List.getElem?_eq_getElem (by omega)] at this
              exact ⟨by omega, Option.some.inj this ▸ n1⟩) as ⟨a, ha⟩
          step as ⟨i2, e2⟩
          rw [enx'] at e2
          step as ⟨i3, e3⟩
          step as ⟨x, back, ex, eb⟩
          refine ⟨_, rfl, by simp [eb, hv.1], fun j hj hj' => ?_, fun j hj => ?_⟩
          · simp only [eb, alloc.vec.Vec.set_val_eq, List.getElem_set]
            split
            · rename_i c3
              rw [← c3, e3, e2, flatten_get rowsN c.val (by omega) i.val (by omega), getElem!_pos N.rows c.val (by omega)]
              simpa [hN, Level.take, getElem!_pos T.rows c.val hc2] using ha
            · exact hv.2.1 j _ (by omega)
          · simp only [eb, alloc.vec.Vec.set_val_eq]
            rw [List.getElem?_set_ne (by omega)]
            exact hv.2.2 j (by omega)
        · intro it it' v e hv
          unfold keygen.tree.Tree.take_loop0_loop0.body
          simp only [e, bind_tc_ok]
          exact (spec_ok _).2 ⟨_, rfl, hv⟩
      step with inner as ⟨v', hv'⟩
      exact ⟨_, rfl, by rw [Nat.succ_mul]; rw [enx'] at hv'; exact hv'⟩
    · intro it it' v e hv
      unfold keygen.tree.Tree.take_loop0.body
      simp only [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, en' ▸ hv⟩
  step with outer as ⟨v, hv⟩
  have m1 : T.rows.length * N.width ≤ T.rows.length * T.width := Nat.mul_le_mul_left _ nle
  have m2 := small_mul hr hw
  have := hv.1
  have m3 : n.val * nx.val = T.rows.length * N.width := by rw [en', enx']
  step as ⟨i1, e1⟩
  step as ⟨s, back, hs1, hs2, hs3⟩
  step with core.slice.Slice.fill.spec (core.clone.CloneArray 2#usize core.clone.CloneU64) s (Array.repeat 2#usize 0#u64)
    (spec_mono (core.array.CloneArray.clone_spec core.clone.CloneU64 _ fun _ _ => rfl) fun _ h => h.symm) as ⟨s1, hf, hf'⟩
  step as ⟨i2, e2⟩
  step as ⟨v2, hv2⟩
  have e : v2.val = v.val.take (T.rows.length * N.width) := by
    rw [hv2, hs3, e2, e1, m3, List.setSlice!, List.append_assoc, List.take_append_of_le_length (by simp; omega), List.take_take, min_self]
  refine ⟨⟨enx', rowsN⟩, areNodes_of (by rw [e, flatten_length rowsN, lenN, List.length_take]; omega) fun j hj => ?_⟩
  simp only [e, List.getElem_take]
  rw [← hN] at hv
  exact hv.2.1 j _ (by rw [e, List.length_take] at hj; omega)

theorem trees_holds : Trees :=
  ⟨new_spec, products_spec, fun t T h hw hr => ⟨fun x y hx hl => add_level t T h hw hr x y hx hl, fun h2 =>
    ⟨forms_level t T h hw hr h2, forms_length h.width.2, fun kept hk hl => take_level t T h hw hr h2 kept hk hl⟩⟩⟩

end Refine.Frazil.Keygen.Proof
