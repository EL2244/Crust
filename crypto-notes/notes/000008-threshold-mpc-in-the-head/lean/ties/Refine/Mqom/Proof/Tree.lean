import Refine.Mqom.Proof.Blocks
import Refine.Mqom.Proof.TreeCipher
import Refine.Mqom.Proof.TreeLevels
/-! tree.rs -/
namespace Refine.Mqom
open Faest hiding Params
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom Selection.Eval TfCore mqom
variable {P : Params} {p : params.Params} {D : K → K → K}

attribute [local step] encrypt_spec
attribute [local simp] alloc.vec.Vec.with_capacity alloc.vec.Vec.deref

theorem Set.tree_sizes (h : Set P p) : P.tau ≤ 17 ∧ 8 ≤ P.ell ∧ P.ell ≤ 11 ∧ 11 < System.Platform.numBits := by
  have := h.sizes; have := System.Platform.numBits_eq; omega

theorem deref_blocks (v : alloc.vec.Vec K) : v.deref.val = v.val := by simp

theorem ev_dm (k u : K) : ev (fns P D) (dm k u) = cipher k u + psi u := rfl

theorem node_key_spec (salt : K) {e depth : Usize} {h : Nat} (he : e.val < 64) (hd : depth.val ≤ 11)
    (hh : P.ell - h = depth.val) : tree.key salt e (.Derive depth) ⦃ r => r = nodeKey P salt e.val h ⦄ :=
  spec_mono (key_spec salt e _ (by simp only [useCode]; omega)) fun _ r => by rw [r, nodeKey, hh]; rfl

theorem roots_spec (h : Set P p) (salt seed : K) : tree.roots p salt seed ⦃ r =>
    r.val = (ev (fns P D) (tabulate P.tau fun e => dm (nodeKey P salt e P.ell) seed)).toList ⦄ := by
  have := h.tree_sizes
  have := h.tau
  refine spec_mono (state_loop (fun i (r : alloc.vec.Vec K) =>
    r.val = tab i fun e => ev (fns P D) (dm (nodeKey P salt e P.ell) seed)) (by simp) (by simp [tab])
    (fun i it it' s hi e hs => ?_) fun it it' s e => by simp [tree.roots_loop.body, e]) fun r hr => ?_
  · simp only [tree.roots_loop.body, e, bind_tc_ok]
    step with node_key_spec (P := P) (h := P.ell)
    step*
    · simp [*, tab]; scalar_tac
    · exact ⟨_, rfl, by simp [*, tab, List.range_succ, ev_dm]⟩
  · rw [hr, ev_tabulate]
    exact List.ext_getElem (by simp [tab, *]) (by simp [tab])

theorem children_spec (salt : K) {e depth : Usize} {h : Nat} (he : e.val < 64) (hd : depth.val ≤ 11)
    (hh : P.ell - h = depth.val) (l : Slice K) (hl : l.val.length ≤ 2 ^ 11) :
    tree.children salt e depth l ⦃ r => r.val = kids (child (fns P D) (nodeKey P salt e.val) h) l.val ⦄ := by
  unfold tree.children
  step with node_key_spec salt he hd hh
  step*
  refine spec_mono (state_loop (fun i (r : alloc.vec.Vec K) =>
    r.val = kids (child (fns P D) (nodeKey P salt e.val) h) (l.val.take i)) (by simp) (by simp [kids])
    (fun i it it' s hi e hs => ?_) fun it it' s e => by simp [tree.children_loop.body, e]) (by simp)
  simp only [tree.children_loop.body, e, bind_tc_ok]
  step*
  · simp [*]; scalar_tac
  · exact ⟨_, rfl, by
      rw [List.take_succ_eq_append_getElem (by simpa using hi), kids_append]; simp [*, kids, child, ev_dm]⟩

@[local step] theorem side_sum_spec (l : Slice K) (s : Usize) (hs : s.val < 2) :
    tree.side_sum l s ⦃ r => r = sideSum l.val s.val (l.val.length / 2) ⦄ := by
  unfold tree.side_sum
  step*
  refine spec_mono (state_loop (fun i r => r = sideSum l.val s.val i) (by simp) (by simp [sideSum, *])
    (fun i it it' s hi e hs => ?_) fun it it' s e => by simp [tree.side_sum_loop.body, e]) (by simp [*])
  simp only [tree.side_sum_loop.body, e, bind_tc_ok]
  step*
  rw [sideSum, ← i1_post, ← i2_post, List.getD_eq_getElem _ _ (by grind)]; simp [*]

theorem tree_expand_spec (h : Set P p) (salt root δ : K) {e : Usize} (he : e.val < P.tau) :
    tree.expand p salt e root δ ⦃ (leaves : alloc.vec.Vec K) (sums : alloc.vec.Vec K) =>
      let t := ev (fns P D) (correlated (nodeKey P salt e.val) P.ell δ root)
      leaves.val = t.toList ∧ sums.val = tab P.ell fun j => t.first (P.ell - 1 - j) ⦄ := by
  have := h.tree_sizes
  have := h.depth
  have top := levelOf_top (fns P D) (nodeKey P salt e.val) (P.ell - 1) δ root
  rw [show P.ell - 1 + 1 = P.ell by omega] at top
  generalize ev (fns P D) (correlated ..) = t at top ⊢
  unfold tree.expand
  step*
  iterate 2 rfl
  refine spec_mono (state_loop (fun i (r : alloc.vec.Vec K × alloc.vec.Vec K) => 0 < i ∧
    LevelOf (fns P D) (nodeKey P salt e.val) t (P.ell - i) r.1.val ∧ r.2.val = tab i fun j => t.first (P.ell - 1 - j))
    (by simp; omega) ⟨by simp, by simpa [index_mut_back_post, level_post, g1_post, g_post] using top.1, by simp [*, tab]⟩ ?_
    fun it it' s e => by simp [tree.expand_loop.body, e]) ?_
  · rintro i it it' ⟨level, sums⟩ hi en ⟨h0, h1, h2⟩
    dsimp only at h1 h2
    rw [show P.ell - i.val = P.ell - (i.val + 1) + 1 by omega] at h1
    obtain ⟨h3, h4⟩ := LevelOf.step _ _ h1 (by omega)
    have : level.val.length ≤ 2 ^ 11 := h1.1 ▸ Nat.pow_le_pow_right (by omega) (by omega)
    simp only [tree.expand_loop.body, en, bind_tc_ok]
    step with children_spec (P := P) (D := D) (h := P.ell - (i.val + 1) + 1) (depth := i) (e := e) salt
      (by omega) (by omega) (by omega) _ (by rwa [deref_blocks])
    step*
    · simp [*, tab]; scalar_tac
    · refine ⟨_, rfl, by omega, by simpa [*] using h3, ?_⟩
      simp [*, tab, List.range_succ, Nat.sub_sub, Nat.add_comm 1]
  · rintro ⟨level, sums⟩ ⟨-, h1, h2⟩
    rw [this] at h1 h2
    exact And.intro (by simpa [below_zero] using h1.2.1) h2

theorem expand_except_spec (h : Set P p) (salt : K) {e i : Usize} (he : e.val < P.tau) (hi : i.val < 2 ^ P.ell)
    (path : Slice K) (hp : path.val.length = P.ell) (sums : Bool) :
    tree.expand_except p salt e i path sums ⦃ (leaves : alloc.vec.Vec K) (path' : Slice K) =>
      let key := nodeKey P salt e.val
      let z := if sums then recovered (fns P D) key i.val P.ell (path.val.getD · 0) else (path.val.getD · 0)
      path'.val = tab P.ell z ∧ leaves.val = ((opened (fns P D) key i.val z P.ell).map (·.getD 0)).toList ⦄ := by
  have := h.tree_sizes
  have := h.depth
  have top := around_top (f := fns P D) (key := nodeKey P salt e.val) (sums := sums) (y := (path.val.getD · 0)) hi
  dsimp only
  generalize (if sums then _ else _ : Nat → K) = z at top ⊢
  generalize hy : (path.val.getD · 0) = y at top
  unfold tree.expand_except
  step
  step
  · rfl
  step as ⟨stop, hstop⟩
  refine index_loop _ (fun k (r : Slice K × alloc.vec.Vec K) => 0 < k ∧ ∃ a b,
    Around (fns P D) (nodeKey P salt e.val) i.val P.ell sums y z (P.ell + 1 - k) a b ∧
    r.1.val = tab P.ell (fun j => if j < P.ell + 1 - k then y j else z j) ∧
    if k = 1 then r.2.val = [0, 0] ∧ a = [] ∧ b = [] else r.2.val = a ++ 0 :: b) _ _ _ _
    (by simp; omega) ⟨by simp, [], [], top, ?_, by simp [*]⟩ ?_ ?_
  · exact List.ext_getElem (by simp [tab, hp]) fun j h1 h2 => by simp [tab, ← hy, ← hp, h1]
  · rintro k it it' ⟨path, level⟩ hk en ⟨h0, a, b, h1, h2, h3⟩
    dsimp only at h2 h3
    obtain ⟨n, hn⟩ : ∃ n, P.ell = n + k.val := ⟨P.ell - k.val, by omega⟩
    rw [show P.ell + 1 - k.val = n + 1 by omega] at h1 h2
    simp only [tree.expand_except_loop.body, en, bind_tc_ok]
    have first : (if k > 1#usize then (do
          let i1 ← k - 1#usize
          tree.children salt e i1 level.deref) else ok level) ⦃ r => ∃ u v, r.val =
        kids (child (fns P D) (nodeKey P salt e.val) (n + 1)) a ++
          u :: v :: kids (child (fns P D) (nodeKey P salt e.val) (n + 1)) b ⦄ := by
      split
      · rw [ite_eq_right (by scalar_tac)] at h3
        have := h1.size
        have : 2 ^ (P.ell - (n + 1)) ≤ 2 ^ 11 := Nat.pow_le_pow_right (by omega) (by omega)
        step
        refine spec_mono (children_spec (P := P) (D := D) (h := n + 1) salt (by omega) (by omega) (by omega) _
          (by simp [h3]; omega)) fun r hr => ⟨_, _, by rw [hr, deref_blocks, h3, kids_append]; rfl⟩
      · rw [ite_eq_left (by scalar_tac)] at h3
        exact (spec_ok _).2 ⟨0, 0, by simp [h3, kids]⟩
    step with first as ⟨u, v, level1, hl⟩
    obtain ⟨s1, s2, s3, s4, a', b', s5, s6⟩ := h1.step (by omega) u v
    rw [← hl] at s1 s2 s3 s4 s5
    simp only [List.length_set] at s2 s3
    have hv : path.val.length = P.ell ∧ path.val[n]? = some (y n) := by simp [h2, tab, show n < P.ell by omega]
    have next : path.val.set n (z n) = tab P.ell fun j => if j < n then y j else z j :=
      List.ext_getElem (by simp [h2, tab]) fun j _ _ => by simp [h2, tab, List.getElem_set]; grind
    step as ⟨height, hh⟩
    obtain rfl : n = height.val := by omega
    step as ⟨i1, hi1⟩
    step as ⟨o, ho⟩
    replace ho : o.val = i.val >>> height.val ^^^ 1 := by simp [ho, hi1]
    step as ⟨_, back, _, hb⟩
    step as ⟨o', ho'⟩
    replace ho' : o'.val = o.val ^^^ 1 := by simp [ho']
    simp only [← ho, ← ho'] at s2 s3 s4 s5
    subst hb
    step as ⟨_, back, _, hb⟩
    subst hb
    have second : (if sums then (do
          let (g1, back) ← path.index_mut_usize height
          let i3 ← Std.lift (o &&& 1#usize)
          let g2 ← tree.side_sum ((level1.set o g).set o' g).deref i3
          let g3 ← tf_core.gf128.Gf128.Insts.CoreOpsBitBitXorAssignGf128.bitxor_assign g1 g2
          ok (back g3, (level1.set o g).set o' g)) else ok (path, (level1.set o g).set o' g)) ⦃ path' level' =>
        path'.val = path.val.set height (z height) ∧ level' = (level1.set o g).set o' g ⦄ := by
      cases sums
      · simp [s4]; grind
      · step*
        · rw [i3_post, UScalar.val_and]; exact Nat.lt_succ_of_le Nat.and_le_right
        · simp [back_post, g3_post, g2_post, g1_post, i3_post, g_post, s4, (List.getElem?_eq_some_iff.1 hv.2).2]
    step with second as ⟨path1, level3, hp1, hl3⟩
    step*
    rw [show P.ell + 1 - (k.val + 1) = height.val by omega]
    refine ⟨_, rfl, by omega, a', b', s6, hp1.trans next, ?_⟩
    simp [index_mut_back2_post, hl3, g1_post, hp1, g_post, s5, h0.ne']
  · rintro it it' ⟨path, level⟩ en ⟨h0, a, b, h1, h2, h3⟩
    rw [show P.ell + 1 - _ = 0 by omega] at h1 h2
    rw [ite_eq_right (by omega), h1.bottom] at h3
    simp only [tree.expand_except_loop.body, en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa using h2, h3⟩

theorem TableOf.eq {l : List K} {x : Vector K P.entries} (h : TableOf l x) : l = x.toList.drop 1 ++ x.toList.take 1 := by
  have := Nat.mul_pos (Nat.lt_of_lt_of_le (by decide) (two_le_tau (P := P))) (ell_pos (P := P))
  have : 1 < P.entries := by unfold Params.entries; omega
  rw [h, List.rotateLeft]; simp [Nat.mod_eq_of_lt this, Nat.not_le.2 this]

theorem TableOf.length {l : List K} {x : Vector K P.entries} (h : TableOf l x) : l.length = P.tau * P.ell + 1 := by
  simp [h.eq, Params.entries]

theorem TableOf.phi {l : List K} {x : Vector K P.entries} (h : TableOf l x) (ch : (scheme P).Ch) :
    (scheme P).phi (some ch) x = tab (P.tau * P.ell) fun t => l[t]! +
      if (ch.2.toList.map (·.toNat))[t / P.ell]!.testBit (P.ell - 1 - t % P.ell) then 0 else l[P.tau * P.ell]! := by
  show (rows ch.2).map _ = _
  rw [rows, List.map_map]
  refine List.map_congr_left fun t ht => ?_
  have ht := List.mem_range.1 ht
  refine (select_row x t ht _).trans ?_
  simp [h.eq, Params.entries, List.getElem?_append, ht, div_lt ht, Vector.getD, BitVec.getLsbD, Nat.add_comm 1]

theorem select_spec (h : Set P p) {hidden : Slice Usize} {table : Slice K} {ch : (scheme P).Ch} {x}
    (hh : hidden.val.map (·.val) = ch.2.toList.map (·.toNat)) (ht : TableOf table.val x) :
    tree.select p hidden table ⦃ y => y.val = (scheme P).phi (some ch) x ⦄ := by
  have := h.tree_sizes
  have := h.depth
  have := h.tau
  have l1 : hidden.val.length = P.tau := by simpa using congrArg List.length hh
  have l2 := ht.length
  rw [ht.phi, ← hh]
  clear hh ht
  unfold tree.select
  step
  step with table_rows_spec h
  step*
  have l3 : rows.val = P.tau * P.ell := by scalar_tac
  rw [← l3]
  refine state_loop (fun k (r : alloc.vec.Vec K) => r.val = tab k _) (by simp) (by simp [tab])
    (fun k it it' s hk e hs => ?_) fun it it' s e => by simp [tree.select_loop.body, e]
  simp only [tree.select_loop.body, e, bind_tc_ok]
  have := div_lt (l3 ▸ hk)
  have := Nat.mod_lt k.val (ell_pos (P := P))
  have : s.val.length = k.val := by simp [hs, tab]
  step*
  all_goals
    have : i7.val = 0 ↔ ¬i2.val.testBit i5.val := by simp [i7_post, i6_post, Nat.testBit, Nat.and_comm]
    refine ⟨_, rfl, ?_⟩
    rw [selected1_post, hs, tab, tab, List.range_succ, List.map_append]
    rw [List.map_singleton, getElem!_pos table.val k.val (by omega)]
    simp_all [GF.add_zero]

theorem commit_spec (salt : K) {e : Usize} (he : e.val < 64) (l : Slice K) : tree.commit salt e l ⦃ r =>
    r.val.map pair = l.val.map fun u => (ev (fns P D) (leaf salt e.val u)).com ⦄ := by
  unfold tree.commit
  step with key_spec salt e (.Commit 0#u8) (by simp [useCode]; omega)
  step
  step with key_spec salt e (.Commit 1#u8) (by simp [useCode]; omega)
  step
  refine spec_mono (state_loop (fun i (r : alloc.vec.Vec (Std.Array K 2#usize)) =>
    r.val.map pair = (l.val.take i).map fun u => (ev (fns P D) (leaf salt e.val u)).com) (by simp) (by simp)
    (fun i it it' s hi e hs => ?_) fun it it' s e => by simp [tree.commit_loop.body, e]) (by simp)
  simp only [tree.commit_loop.body, e, bind_tc_ok]
  have := congrArg List.length hs
  step*
  exact ⟨_, rfl, by
    rw [List.take_succ_eq_append_getElem (by simpa using hi), List.map_append]; simp [*, pair, useCode, leaf, ev_dm]⟩

theorem streams_spec (salt : K) {e : Usize} (he : e.val < 64) (l : Slice K) : tree.streams salt e l ⦃ r =>
    r.val.map triple = l.val.map fun u => let s := ev (fns P D) (leaf salt e.val u); (s.seed, s.w, s.v) ⦄ := by
  unfold tree.streams
  step with key_spec salt e (.Expand 0#usize) (by simp [useCode]; omega)
  step
  step with key_spec salt e (.Expand 1#usize) (by simp [useCode]; omega)
  step
  step with key_spec salt e (.Expand 2#usize) (by simp [useCode]; omega)
  step
  refine spec_mono (state_loop (fun i (r : alloc.vec.Vec (Std.Array K 3#usize)) =>
    r.val.map triple = (l.val.take i).map fun u => let s := ev (fns P D) (leaf salt e.val u); (s.seed, s.w, s.v))
    (by simp) (by simp) (fun i it it' s hi e hs => ?_) fun it it' s e => by simp [tree.streams_loop.body, e]) (by simp)
  simp only [tree.streams_loop.body, e, bind_tc_ok]
  have := congrArg List.length hs
  step*
  exact ⟨_, rfl, by
    rw [List.take_succ_eq_append_getElem (by simpa using hi), List.map_append]; simp [*, triple, useCode, leaf, ev_enc]⟩

end Refine.Mqom
