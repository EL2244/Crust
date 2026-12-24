import Refine.Glaze.Proof.Base
/-! # The tree -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)

def treeOf (t : tree.Tree) : List (List Bytes) := t.levels.val.map fun l => strs l.val
/-- The shape of a tree of depth d. -/
def Shape (t : List (List Bytes)) (d : ℕ) : Prop := t.length = d + 1 ∧ ∀ j < t.length, (t[j]!).length = 2 ^ (d - j)

private theorem up_len (H : Hash) (l : List Bytes) : (up H l).length = l.length / 2 := by simp [up]
private theorem up_iter_length (H : Hash) (l : List Bytes) (d : ℕ) (h : l.length = 2 ^ d) (j : ℕ) (hj : j ≤ d) :
    ((up H)^[j] l).length = 2 ^ (d - j) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    rw [Function.iterate_succ_apply', up_len, ih (by omega), show d - j = d - (j + 1) + 1 by omega, pow_succ]
    omega
theorem le_pow_depth (n : ℕ) : n ≤ 2 ^ depth n := Nat.le_pow_clog (by norm_num) n
/-- The leaves with their fill. -/
private def filled (leaves : List Bytes) : List Bytes :=
  leaves ++ .replicate (2 ^ depth leaves.length - leaves.length) (.replicate 64 0)
private theorem filled_length (leaves : List Bytes) : (filled leaves).length = 2 ^ depth leaves.length := by
  have := le_pow_depth leaves.length
  simp only [filled, List.length_append, List.length_replicate]; omega
private theorem levels_length (H : Hash) (leaves : List Bytes) : (levels H leaves).length = depth leaves.length + 1 := by simp [levels]
private theorem levels_get (H : Hash) (leaves : List Bytes) (j : ℕ) (hj : j ≤ depth leaves.length) :
    (levels H leaves)[j]! = (up H)^[j] (filled leaves) := by
  rw [getElem!_pos _ _ (by rw [levels_length]; omega)]
  simp only [levels, filled, List.getElem_map, List.getElem_range]
theorem levels_shape (H : Hash) (leaves : List Bytes) : Shape (levels H leaves) (depth leaves.length) := by
  refine ⟨levels_length H leaves, fun j hj => ?_⟩
  rw [levels_length] at hj
  rw [levels_get H leaves j (by omega), up_iter_length H _ _ (filled_length leaves) j (by omega)]

@[step] theorem node_spec (a b) : tree.node a b ⦃ r => bytes r.val = node cshake (bytes a.val) (bytes b.val) ⦄ := by
  unfold tree.node
  simp only [lift, bind_tc_ok]
  refine spec_bind (Mldsa.labelled_spec _ (by rw [to_slice_val]; decide) (by simp)) fun x hx => ?_
  step with Mldsa.with_spec x _ hx as ⟨x1, h1⟩
  step with Mldsa.with_spec x1 _ h1 as ⟨x2, h2⟩
  refine spec_mono (Mldsa.digest64_spec x2 h2) fun r hr => ?_
  rw [hr, List.append_assoc, Mldsa.labelled_eq _ _ (by rw [to_slice_val]; decide), to_slice_val, to_slice_val, to_slice_val]
  unfold node cshake
  rw [show label "glaze/tree" = bytes [103#u8, 108#u8, 97#u8, 122#u8, 101#u8, 47#u8, 116#u8, 114#u8, 101#u8, 101#u8] by decide]
  rfl

private theorem strs_entry {N : Usize} (l : List (Std.Array U8 N)) (i : ℕ) (h : i < l.length) : (strs l)[i]! = bytes l[i].val := by
  rw [getElem!_pos _ _ (by simpa [strs] using h)]; simp [strs]
private theorem treeOf_at (t : tree.Tree) (j : ℕ) (h : j < t.levels.val.length) : (treeOf t)[j]! = strs t.levels.val[j].val := by
  rw [getElem!_pos _ _ (by simpa [treeOf] using h)]; simp [treeOf]

private theorem width_spec (hw : Words64) (leaves : Slice (Std.Array U8 64#usize)) (h : leaves.length < 2 ^ 40) :
    tree.Tree.new_loop0 leaves 1#usize ⦃ w => w.val = 2 ^ depth leaves.length ⦄ := by
  unfold tree.Tree.new_loop0
  have hm := hw.max
  refine loop.spec_decr_nat (fun w => 2 * leaves.length - w.val) (fun w => ∃ e ≤ depth leaves.length, w.val = 2 ^ e) _ _ _ ?_
    ⟨0, by simp, by simp⟩
  rintro w ⟨e, he, hw⟩
  unfold tree.Tree.new_loop0.body
  dsimp only
  split
  · rename_i c
    have c : w.val < leaves.length := by scalar_tac
    step as ⟨w1, h1⟩
    have p : 0 < 2 ^ e := by positivity
    refine ⟨⟨e + 1, ?_, by rw [h1, hw, pow_succ]⟩, by omega⟩
    exact (Nat.lt_clog_iff_pow_lt (by norm_num)).2 (hw ▸ c)
  · rename_i c
    have c : leaves.length ≤ w.val := by scalar_tac
    simp only [spec_ok]
    rw [hw]; congr 1
    exact le_antisymm he ((Nat.clog_le_iff_le_pow (by norm_num)).2 (hw ▸ c))
private theorem up_spec (last : Vec (Std.Array U8 64#usize)) (n : Usize) (hn : n.val = last.val.length / 2) (next) (h0 : next.val = []) :
    tree.Tree.new_loop1_loop0 ⟨0#usize, n⟩ last next ⦃ v => strs v.val = up cshake (strs last.val) ⦄ := by
  unfold tree.Tree.new_loop1_loop0
  refine index_loop _ (fun k v => strs v.val = (List.range k).map fun i =>
    node cshake (strs last.val)[2 * i]! (strs last.val)[2 * i + 1]!) _ _ _ _ (by simp) (by simp [h0, strs]) ?_ ?_
  · intro i it it' v hi e hv
    have hl : v.val.length = i.val := by simpa [strs] using congrArg List.length hv
    simp only [tree.Tree.new_loop1_loop0.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨a, ha⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨v1, h1⟩
    refine ⟨v1, rfl, ?_⟩
    rw [List.range_succ, List.map_append, ← hv, h1, List.map_singleton, strs_entry _ _ (by omega), strs_entry _ _ (by omega)]
    simp [strs, hc, ha, hb, e1, e2, e3]
  · intro it it' v e hv
    simp only [tree.Tree.new_loop1_loop0.body, e, bind_tc_ok]
    exact ⟨v, rfl, by rw [hv, hn]; simp [up, strs]⟩
private theorem stack_spec (hw : Words64) (L : List Bytes) (d : ℕ) (hd : d ≤ 40) (hL : L.length = 2 ^ d) (v : Vec (Vec (Std.Array U8 64#usize)))
    (h0 : v.val.map (fun l => strs l.val) = [L]) : tree.Tree.new_loop1 v ⦃ r =>
      r.val.map (fun l => strs l.val) = (List.range (d + 1)).map fun j => (up cshake)^[j] L ⦄ := by
  unfold tree.Tree.new_loop1
  have hm := hw.max
  refine loop.spec_decr_nat (fun v => d + 1 - v.val.length)
    (fun v => ∃ j ≤ d, v.val.map (fun l => strs l.val) = (List.range (j + 1)).map fun j => (up cshake)^[j] L) _ _ _ ?_
    ⟨0, by simp, by simpa using h0⟩
  rintro v ⟨j, hj, hv⟩
  have hl : v.val.length = j + 1 := by simpa using congrArg List.length hv
  have top : strs (v.val[j]'(by omega)).val = (up cshake)^[j] L := by
    have := congrArg (·[j]?) hv
    simp only [List.getElem?_map, List.getElem?_eq_getElem (show j < v.val.length by omega), List.getElem?_range (Nat.lt_succ_self j),
      Option.map_some, Option.some.injEq] at this
    exact this
  have tl : (v.val[j]'(by omega)).val.length = 2 ^ (d - j) := by
    rw [← up_iter_length cshake L d hL j hj, ← top]; simp [strs]
  unfold tree.Tree.new_loop1.body
  dsimp only
  step as ⟨i1, e1⟩
  step as ⟨a, ha⟩
  have ea : a = v.val[j]'(by omega) := by rw [ha]; congr 1; scalar_tac
  split
  · rename_i c
    have c : 1 < 2 ^ (d - j) := by rw [← tl, ← ea]; scalar_tac
    have hj' : j < d := by
      rcases Nat.lt_or_ge j d with h | h
      · exact h
      · rw [Nat.sub_eq_zero_of_le h] at c; omega
    step as ⟨i4, e4⟩
    step as ⟨b, hb⟩
    have eb : b = v.val[j]'(by omega) := by rw [hb]; congr 1; scalar_tac
    step as ⟨i6, e6⟩
    step as ⟨i8, e8⟩
    step with up_spec b i8 (by simpa using e8) (alloc.vec.Vec.with_capacity _ i6) rfl as ⟨nx, hn⟩
    step as ⟨v1, h1⟩
    refine ⟨⟨j + 1, hj', ?_⟩, by rw [h1]; simp; omega⟩
    rw [h1, List.map_append, hv, List.range_succ (n := j + 1), List.map_append, List.map_singleton, List.map_singleton, hn, eb, top,
      Function.iterate_succ_apply']
  · rename_i c
    have c : 2 ^ (d - j) ≤ 1 := by rw [← tl, ← ea]; scalar_tac
    have : d - j = 0 := by
      by_contra z
      have := Nat.one_lt_two_pow z
      omega
    obtain rfl : j = d := by omega
    simpa using hv
@[step] theorem tree_new_spec (hw : Words64) (leaves : Slice (Std.Array U8 64#usize)) (h : leaves.length < 2 ^ 40) :
    tree.Tree.new leaves ⦃ t => treeOf t = levels cshake (strs leaves.val) ⦄ := by
  unfold tree.Tree.new
  step with width_spec hw leaves h as ⟨w, ew⟩
  step with alloc.slice.Slice.to_vec_spec (core.clone.CloneArray 64#usize core.clone.CloneU8) leaves (fun x _ => array_clone x)
    as ⟨l0, e0⟩
  step with alloc.vec.Vec.resize_spec (core.clone.CloneArray 64#usize core.clone.CloneU8) l0 w _ (array_clone _) as ⟨l1, e1⟩
  simp only [lift, bind_tc_ok]
  have sl : (strs leaves.val).length = leaves.val.length := by simp [strs]
  have e2 : strs l1.val = filled (strs leaves.val) := by
    have := le_pow_depth leaves.val.length
    have v0 : l0.val = leaves.val := by rw [e0]; rfl
    have ew : w.val = 2 ^ depth leaves.val.length := ew
    rw [e1, v0, filled, sl, List.resize, if_pos (by omega), List.take_of_length_le (by omega), ew]
    simp only [strs, List.map_append, List.map_replicate]
    congr 2
  have hd : depth leaves.val.length ≤ 40 := (Nat.clog_le_iff_le_pow (by norm_num)).2 h.le
  step with stack_spec hw (filled (strs leaves.val)) (depth leaves.val.length) hd (by rw [filled_length, sl])
    (alloc.slice.Slice.into_vec (Array.make 1#usize [l1]).to_slice) (by simp [alloc.slice.Slice.into_vec, e2]) as ⟨r, hr⟩
  rw [treeOf, hr, levels, sl, filled, sl]

theorem root_spec (t : tree.Tree) {d} (h : Shape (treeOf t) d) : tree.Tree.root t ⦃ r => bytes r.val = root (treeOf t) ⦄ := by
  have hl : t.levels.val.length = d + 1 := by simpa [treeOf] using h.1
  have top := h.2 d (by rw [h.1]; omega)
  rw [treeOf_at t d (by omega), Nat.sub_self] at top
  have top : (t.levels.val[d]'(by omega)).val.length = 1 := by simpa [strs] using top
  unfold tree.Tree.root
  dsimp only
  step as ⟨i, hi⟩
  step as ⟨v, hv⟩
  have ev : v = t.levels.val[d]'(by omega) := by rw [hv]; congr 1; scalar_tac
  have : v.val.length = 1 := ev ▸ top
  step as ⟨r, hr⟩
  rw [root, h.1, Nat.add_sub_cancel, treeOf_at t d (by omega), strs_entry _ _ (by omega), hr]
  simp [ev]
private theorem xor_one_lt {a e : ℕ} (h : a < 2 ^ (e + 1)) : a ^^^ 1 < 2 ^ (e + 1) :=
  Nat.xor_lt_two_pow h (Nat.one_lt_two_pow (by omega))
theorem path_spec (t : tree.Tree) {d} (h : Shape (treeOf t) d) (i : Usize) (hi : i.val < 2 ^ d) :
    tree.Tree.path t i ⦃ r => strs r.val = path (treeOf t) i.val ∧ r.length = d ⦄ := by
  have hl : t.levels.val.length = d + 1 := by simpa [treeOf] using h.1
  unfold tree.Tree.path
  dsimp only
  step as ⟨i2, e2⟩
  step as ⟨i4, e4⟩
  have e4 : i4.val = d := by scalar_tac
  unfold tree.Tree.path_loop
  refine index_loop _ (fun k s => s.2.val = i.val / 2 ^ k ∧
    strs s.1.val = (List.range k).map fun j => ((treeOf t)[j]!)[(i.val / 2 ^ j) ^^^ 1]!) _ _ _ _ (by simp) (by simp [strs]) ?_ ?_
  · rintro k it it' ⟨out, a⟩ hk e ⟨ha, ho⟩
    dsimp only at ha ho
    have lo : out.val.length = k.val := by simpa [strs] using congrArg List.length ho
    have lv := h.2 k.val (by rw [h.1]; omega)
    rw [treeOf_at t _ (by omega)] at lv
    have lv : (t.levels.val[k.val]'(by omega)).val.length = 2 ^ (d - k.val) := by simpa [strs] using lv
    have la : a.val ^^^ 1 < 2 ^ (d - k.val) := by
      rw [show d - k.val = d - k.val - 1 + 1 by omega]
      refine xor_one_lt ?_
      rw [ha, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      rwa [show d - k.val - 1 + 1 + k.val = d by omega]
    simp only [tree.Tree.path_loop.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    step as ⟨x, hx⟩
    have vx : x.val = a.val ^^^ 1 := by rw [hx]; simp
    have : x.val < v.val.length := by rw [vx, hv]; omega
    step as ⟨y, hy⟩
    step as ⟨o1, h1⟩
    step as ⟨a1, h2⟩
    refine ⟨_, rfl, by rw [h2, ha, pow_succ, Nat.div_div_eq_div_mul], ?_⟩
    rw [List.range_succ, List.map_append, ← ho, h1, List.map_singleton, treeOf_at t _ (by omega), ← ha, ← vx, ← hv,
      strs_entry _ _ this]
    simp [strs, hy]
  · rintro it it' ⟨out, a⟩ e ⟨-, ho⟩
    simp only [tree.Tree.path_loop.body, e, bind_tc_ok]
    refine ⟨out, rfl, by rw [ho, path, h.1, e4]; rfl, ?_⟩
    simpa [strs, e4] using congrArg List.length ho

/-- One step up a path. -/
private def climb (H : Hash) (x : Bytes × ℕ) (s : Bytes) : Bytes × ℕ := (if x.2 % 2 = 0 then node H x.1 s else node H s x.1, x.2 / 2)
private theorem leads_iff (H : Hash) (r leaf : Bytes) (i : ℕ) (p : List Bytes) : Leads H r leaf i p ↔ p.foldl (climb H) (leaf, i) = (r, 0) :=
  Iff.rfl
@[step] theorem check_spec (r leaf) (i : Usize) (p : Slice (Std.Array U8 64#usize)) :
    tree.check r leaf i p ⦃ b => b = true ↔ Leads cshake (bytes r.val) (bytes leaf.val) i.val (strs p.val) ⦄ := by
  unfold tree.check
  simp only [bind_tc_ok, SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
  refine spec_bind (Pₘ := fun s => (bytes s.2.val, s.1.val) = (strs p.val).foldl (climb cshake) (bytes leaf.val, i.val)) ?_ ?_
  · unfold tree.check_loop
    refine yields_loop _ p.val (fun pre s => (bytes s.2.val, s.1.val) = (strs pre).foldl (climb cshake) (bytes leaf.val, i.val)) _
      ?_ ?_ (yields_slice_zero p) [] _ rfl rfl
    · rintro s s' ⟨a, x⟩ e hy
      simpa [tree.check_loop.body, e] using hy
    · rintro pre y rest s s' ⟨a, x⟩ - e hy
      simp only [tree.check_loop.body, e, bind_tc_ok, core.num.Usize.is_multiple_of]
      have em : UScalar.is_multiple_of a 2#usize ⦃ b => b = true ↔ a.val % 2 = 0 ⦄ := by
        simp [UScalar.is_multiple_of]
      step with em as ⟨b, hb⟩
      refine spec_bind (Pₘ := fun h => bytes h.val = (climb cshake (bytes x.val, a.val) (bytes y.val)).1) ?_ fun h hh => ?_
      · unfold climb
        split
        · rename_i c; rw [if_pos (hb.1 c)]; exact node_spec x y
        · rename_i c; rw [if_neg fun z => c (hb.2 z)]; exact node_spec y x
      · step as ⟨a1, h1⟩
        refine .inl ⟨_, rfl, ?_⟩
        simp only [strs, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil] at hy ⊢
        rw [← hy, hh, h1]; rfl
  · rintro ⟨a, x⟩ hy
    rw [leads_iff, ← hy]
    show (if a = 0#usize then _ else _) ⦃ _ ⦄
    split
    · rename_i c
      rw [array_eq, spec_ok, c]
      simp [Aeneas.Std.Array.eq_iff]
    · rename_i c
      have : a.val ≠ 0 := fun z => c (UScalar.eq_of_val_eq z)
      simp [this]
@[step] theorem depth_spec (hw : Words64) (n : Usize) (h : n.val < 2 ^ 40) :
    tree.depth n ⦃ d => d.val = depth n.val ∧ d.val ≤ 40 ⦄ := by
  unfold tree.depth tree.depth_loop
  have hm := hw.max
  have hd : depth n.val ≤ 40 := (Nat.clog_le_iff_le_pow (by norm_num)).2 h.le
  have nb : Usize.numBits = 64 := by rw [Usize.numBits, UScalarTy.numBits]; exact hw
  refine loop.spec_decr_nat (fun d => 41 - d.val) (fun d => d.val ≤ depth n.val) _ _ _ ?_ (by simp)
  intro d hle
  unfold tree.depth_loop.body
  have nb' : System.Platform.numBits = 64 := hw
  step as ⟨i, hi⟩
  have vi : i.val = 2 ^ d.val := by
    rw [hi, Nat.shiftLeft_eq, Nat.one_mul, Usize.size, nb]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))
  split
  · rename_i c
    have c : 2 ^ d.val < n.val := by rw [← vi]; exact c
    have := (Nat.lt_clog_iff_pow_lt (show 1 < 2 by norm_num)).2 c
    step as ⟨d1, h1⟩
    unfold depth at *; omega
  · rename_i c
    have c : n.val ≤ 2 ^ d.val := by rw [← vi]; scalar_tac
    have := (Nat.clog_le_iff_le_pow (show 1 < 2 by norm_num)).2 c
    simp only [spec_ok]
    unfold depth at *; omega

private theorem up_get (H : Hash) (l : List Bytes) (a : ℕ) (h : a / 2 < l.length / 2) :
    (up H l)[a / 2]! = (climb H (l[a]!, a) l[a ^^^ 1]!).1 := by
  rw [getElem!_pos _ _ (by rwa [up_len])]
  simp only [up, List.getElem_map, List.getElem_range, climb]
  rcases Nat.mod_two_eq_zero_or_one a with z | z
  · rw [if_pos z, Nat.xor_one_of_even (Nat.even_iff.2 z), show 2 * (a / 2) = a by omega]
  · rw [if_neg (by omega), Nat.xor_one_of_odd (Nat.odd_iff.2 z), show 2 * (a / 2) + 1 = a by omega, show 2 * (a / 2) = a - 1 by omega]
/-- Each leaf leads to the root along its path. -/
theorem leads_root (H : Hash) (leaves : List Bytes) (i : ℕ) (hi : i < leaves.length) :
    Leads H (root (levels H leaves)) leaves[i]! i (path (levels H leaves) i) := by
  have hi' : i < 2 ^ depth leaves.length := hi.trans_le (le_pow_depth _)
  have key : ∀ j ≤ depth leaves.length, ((List.range j).map fun j => ((levels H leaves)[j]!)[(i / 2 ^ j) ^^^ 1]!).foldl (climb H)
      (leaves[i]!, i) = (((levels H leaves)[j]!)[i / 2 ^ j]!, i / 2 ^ j) := by
    intro j
    induction j with
    | zero =>
      intro _
      rw [levels_get H leaves 0 (by omega)]
      simp [filled, hi, List.getElem?_append_left hi]
    | succ j ih =>
      intro hj
      rw [List.range_succ, List.map_append, List.foldl_append, ih (by omega), List.map_singleton, List.foldl_cons, List.foldl_nil,
        levels_get H leaves (j + 1) hj, levels_get H leaves j (by omega), Function.iterate_succ_apply', pow_succ,
        ← Nat.div_div_eq_div_mul, up_get]
      · rfl
      · rw [← up_len H, ← Function.iterate_succ_apply' (up H), up_iter_length H _ _ (filled_length leaves) _ hj,
          Nat.div_div_eq_div_mul, ← pow_succ, Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
        rwa [show depth leaves.length - (j + 1) + (j + 1) = depth leaves.length by omega]
  rw [leads_iff, path, root, levels_length, Nat.add_sub_cancel, key _ le_rfl, Nat.div_eq_of_lt hi']

end Refine.Glaze
