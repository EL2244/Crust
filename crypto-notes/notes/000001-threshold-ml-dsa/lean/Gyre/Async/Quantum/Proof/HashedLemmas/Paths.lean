import Gyre.Async.Quantum.Proof.Hashed.WitKit
import Gyre.Async.Quantum.Proof.Hashed.WitSpec
namespace Gyre.Async.Hashed
open Gyre.Async Gyre.Async.Ctx Gyre.Async.Dealing
namespace Play
variable {P A : Type} (D : Digs P A)
theorem climb_append (v n : ℕ) (ws : List ℕ) (w : ℕ) : climb D v n (ws ++ [w]) =
    if n / 2 ^ ws.length % 2 = 0 then D.node (climb D v n ws) w else D.node w (climb D v n ws) := by
  induction ws generalizing v n with
  | nil => simp [climb]
  | cons a ws ih => simp only [List.cons_append, climb, ih, List.length_cons, pow_succ', Nat.div_div_eq_div_mul]
theorem climb_high (v n d : ℕ) (ws : List ℕ) (h : ws.length ≤ d) : climb D v (n + 2 ^ d) ws = climb D v n ws := by
  induction ws generalizing v n d with
  | nil => rfl
  | cons a ws ih =>
    obtain ⟨d, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by simp at h; omega⟩
    simp only [climb, pow_succ, Nat.add_mul_mod_self_right, Nat.add_mul_div_right _ _ two_pos]
    exact ih _ _ _ (by simpa using h)
theorem top_mem (d : ℕ) (ds : List ℕ) : tree D d ds ∈ levels D d ds := by cases d <;> simp [tree, levels]
theorem path_spec (d : ℕ) : ∀ (ds : List ℕ) n, n < 2 ^ d → (path D d ds n).length = d ∧
    climb D (ds.getD n 0) n (path D d ds n) = tree D d ds ∧ ∀ w ∈ path D d ds n, w ∈ levels D d ds := by
  induction d with
  | zero =>
    intro ds n h
    obtain rfl : n = 0 := by simpa using h
    cases ds <;> simp [path, climb, tree]
  | succ d ih =>
    intro ds n h
    simp only [path, levels, List.mem_append]
    split_ifs with k
    · obtain ⟨h1, h2, h3⟩ := ih (ds.take (2 ^ d)) n k
      refine ⟨by simp [h1], ?_, fun w hw => ?_⟩
      · rw [climb_append, h1, Nat.div_eq_of_lt k, if_pos rfl, tree, ← h2, List.getD_eq_getElem?_getD,
          List.getD_eq_getElem?_getD, List.getElem?_take_of_lt k]
      · rcases List.mem_append.1 hw with hw | hw
        · exact .inl (.inl (h3 w hw))
        · exact .inl (.inr (List.mem_singleton.1 hw ▸ top_mem ..))
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 ^ d := ⟨n - 2 ^ d, by omega⟩
      have hm : m < 2 ^ d := by rw [pow_succ] at h; omega
      obtain ⟨h1, h2, h3⟩ := ih (ds.drop (2 ^ d)) m hm
      rw [Nat.add_sub_cancel]
      refine ⟨by simp [h1], ?_, fun w hw => ?_⟩
      · rw [climb_append, h1, Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hm, if_neg (by decide), tree,
          climb_high _ _ _ _ _ h1.le, ← h2, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop,
          Nat.add_comm]
      · rcases List.mem_append.1 hw with hw | hw
        · exact .inl (.inr (h3 w hw))
        · exact .inl (.inl (List.mem_singleton.1 hw ▸ top_mem ..))
theorem climb_inj (h : Function.Injective2 D.node) (ws : List ℕ) : ∀ ws' v v' n, ws.length = ws'.length →
    climb D v n ws = climb D v' n ws' → v = v' ∧ ws = ws' := by
  induction ws with
  | nil => intro ws' _ _ _ e k; cases ws' <;> simp_all [climb]
  | cons a ws ih =>
    rintro (_ | ⟨a', ws'⟩) v v' n e k
    · cases e
    obtain ⟨k1, rfl⟩ := ih ws' _ _ _ (by simpa using e) k
    split_ifs at k1 <;> obtain ⟨rfl, rfl⟩ := h k1 <;> exact ⟨rfl, rfl⟩
theorem tree_inj (h : Function.Injective2 D.node) (d : ℕ) : ∀ ds ds' : List ℕ, ds.length = ds'.length → ds.length ≤ 2 ^ d →
    tree D d ds = tree D d ds' → ds = ds' := by
  induction d with
  | zero =>
    rintro (_ | ⟨a, _ | _⟩) (_ | ⟨b, _ | _⟩) e k <;> simp_all [tree]
  | succ d ih =>
    intro ds ds' e k t
    obtain ⟨t1, t2⟩ := h t
    rw [← List.take_append_drop (2 ^ d) ds, ← List.take_append_drop (2 ^ d) ds', ih _ _ (by simp [e]) (by simp) t1,
      ih _ _ (by simp [e]) (by rw [List.length_drop]; omega) t2]
end Play
open Gyre.Async.Hashed.Play
section
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
omit [DecidableEq A] [DecidableEq P] in
theorem leafDig_eq (D : Digs P A) (lf : Leaf P A) :
    leafDig D lf = D.leaf { lf with frag := [] } (D.list { lf with part := 0 }) := by
  simp only [leafDig, stubDig, stub, Nat.unpair_pair]
theorem paths : Paths K A P := fun D c s i prev N keys sh l h hr hm hi hN hk hk' hl hli hh => by
  intro H item r zs
  have at' {j : ℕ} (hj : j ∈ s.members) : s.members.idxOf j < 2 ^ Plan.lg s.m :=
    (List.idxOf_lt_length_of_mem hj).trans_le (Plan.le_two_pow_lg _)
  obtain ⟨h1, h2, h3⟩ := path_spec D (Plan.lg s.m) (r.dropLast.map (leafDig D)) _ (at' hh)
  obtain ⟨g1, g2, g3⟩ := path_spec D (Plan.lg s.m) (totalDigs D zs) _ (at' hl)
  have hd : r.dropLast = s.members.map (c.mkLeaf s i prev N l (keyOf keys l) item) := List.dropLast_concat
  have hL : r.getLast? = some (keyLeaf s (prev.length + 1) i l ((keyOf keys l).headD 0)) := List.getLast?_concat
  have hb := members_bounds hl
  have ro : (s.positions.map fun l => if l ∈ s.members ∧ l ≠ i then rootOn D s (prev.length + 1) i l
      (c.mkRoot s i prev N l (keyOf keys l) (c.mkItem s i prev N keys sh l)) else []).length = s.n := by simp [positions_length]
  have hroot : rootOf H l = rootOn D s (prev.length + 1) i l r := by
    rw [rootOf, List.getD_eq_getElem?_getD]
    change (_ ++ _ : List _)[l - 1]?.getD [] = _
    rw [List.getElem?_append_left (by rw [ro]; omega), positions_map_get _ (members_positions hl), Option.getD_some, if_pos ⟨hl, hli⟩]
  have hW : c.weighs s i H = c.colW s i prev N _ := congrArg (c.colW s i prev N) (List.take_left' ro)
  have hsum : H.roots.getD s.n [] = root s (prev.length + 1) i (sumName c s i prev N) (tree D (Plan.lg s.m) (totalDigs D zs)) := by
    simp only [zs, hW]
    rw [List.getD_eq_getElem?_getD]
    change (_ ++ _ : List _)[s.n]?.getD [] = _
    rw [List.getElem?_append_right ro.le, ro, Nat.sub_self]
    rfl
  have hz (he : c.itemVals s i prev N l ≠ []) : zs[s.members.idxOf l]? =
      some (totLeaf s (prev.length + 1) i l (c.total (c.weighs s i H) s prev (c.itemAt s i prev N l item))) :=
    (members_map_get _ hl).trans (congrArg some (if_neg (by simp [hli, he])))
  refine ⟨⟨fun _ _ => path D (Plan.lg s.m) (r.dropLast.map (leafDig D)) (s.members.idxOf h) ++
      [D.leaf (keyLeaf s (prev.length + 1) i l ((keyOf keys l).headD 0)) 0],
    fun _ => c.total (c.weighs s i H) s prev (c.itemAt s i prev N l item),
    fun _ => path D (Plan.lg s.m) (totalDigs D zs) (s.members.idxOf l)⟩, ?_, ?_, fun d hd => ?_, fun he => ⟨?_, g3⟩⟩
  · simp only [valid, leads, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨rfl, ⟨⟨hl, hli, hh⟩, rfl, by simp [stub, mkLeaf, H, header, Header.b], rfl, rfl, rfl⟩,
      (List.length_append ..).trans (congrArg (· + 1) h1), ?_⟩, sliceOk_itemAt (H := H) item h⟩, ?_⟩, Slices.weighCols_slice ..⟩
    · rw [List.getD_eq_getElem?_getD, hd, List.map_map, members_map_get _ hh, Option.getD_some, ← List.map_map, ← hd] at h2
      rw [hroot, rootOn, hL, climb_append, h1]
      change _ = root s (prev.length + 1) i l (if s.members.idxOf h / _ % 2 = 0 then _ else _)
      rw [Nat.div_eq_of_lt (at' hh), if_pos rfl, ← h2]
      rfl
    · unfold rooted
      change (if c.itemVals s i prev N l = [] then _ else _) = true
      split_ifs with he
      · rw [decide_eq_true_eq, ← Slices.total_zero c s prev (c.weighs s i H)]
        exact Slices.total_congr c s prev _ fun v _ => by simp [itemAt, item, mkItem, he]
      · refine decide_eq_true ⟨Slices.total_length .., g1, hsum.trans ?_⟩
        rw [List.getD_eq_getElem?_getD, totalDigs, List.getElem?_map, hz he, Option.map_some, Option.getD_some,
          if_neg (by change ¬ l = 0; omega)] at g2
        exact congrArg _ g2.symm
  · have hs : H.shown.getD 3 [] = (List.range (s.f + 1)).map fun x => weighted (c.coefW s i prev N H.roots)
        (c.total (c.weighs s i H) s prev fun v => c.dealPt s i prev N keys sh v x) := by rw [hW]; rfl
    simp only [agree, scored, Bool.and_eq_true, decide_eq_true_eq, List.getLast?_concat, hs, score]
    refine ⟨rfl, ?_⟩
    rw [evalAt_map (f_le_N hr) (score_isPoly _ _ _ fun v => dealPt_isPoly hN v)]
    refine (Slices.weighted_total_add c s prev _ _ _ _).symm.trans (congrArg _ (Slices.total_congr c s prev _ fun v hv => ?_))
    rw [Pi.add_apply, itemAt_mkItem hr hm hi hN hv]
    exact sub_add_cancel _ _
  · rw [hL]
    exact List.mem_append.2 ((List.mem_append.1 hd).imp (h3 d) fun e => by simpa using e)
  · exact List.mem_map.2 ⟨_, List.mem_of_getElem? (hz he), rfl⟩
theorem binds : Binds K A P := fun D c ⟨h1, h0, h2, h3⟩ => by
  have lead : ∀ way way' s i H l z z', leads D way s i H l z → leads D way' s i H l z' → z.h = z'.h →
      z = z' ∧ way.leaf l z.h = way'.leaf l z.h := fun way way' s i H l z z' e e' eh => by
    simp only [leads, Bool.and_eq_true, decide_eq_true_eq] at e e'
    have k := e.2.2.symm.trans e'.2.2
    simp only [root, List.cons.injEq, Leaf.mk.injEq, true_and, and_true, Nat.add_right_inj, ← eh] at k e'
    refine (climb_inj D h2 _ _ _ _ _ (e.2.1.trans e'.2.1.symm) k).imp_left fun k => ?_
    obtain ⟨⟨-, a1, a2, a3, a4, a5⟩, -⟩ := e
    obtain ⟨⟨-, b1, b2, b3, b4, b5⟩, -⟩ := e'
    obtain ⟨k1, k2⟩ := h1 _ _ _ _ (by simp [a1, a2, a3, a4, a5, b1, b2, b3, b4, b5, eh]) k
    have kb : z.b = z'.b := by rw [← Nat.pair_unpair z.b, ← Nat.pair_unpair z'.b, a2, b2, k2]
    cases z
    cases z'
    simp_all
  refine ⟨lead, fun way way' s i H l h lf lf' e e' => ?_, fun way way' s i H l e e' => ?_,
    fun way way' s i H l key item key' item' e e' => ?_, fun x x' s st k ds ds' m m' j pf xs xs' e e' => ?_⟩
  · simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at e e'
    have k := (lead _ _ _ _ _ _ _ _ e.1.1.1.2 e'.1.1.1.2 (e.1.1.1.1.trans e'.1.1.1.1.symm)).1
    cases lf
    cases lf'
    simp only [stub, Leaf.mk.injEq, Nat.pair_eq_pair] at k
    obtain ⟨rfl, ⟨rfl, k⟩, rfl, rfl, rfl, rfl, -⟩ := k
    cases h0 _ _ rfl k
    rfl
  · unfold rooted at e e'
    split_ifs at e e'
    · exact (of_decide_eq_true e).trans (of_decide_eq_true e').symm
    · obtain ⟨-, a, e⟩ := of_decide_eq_true e
      obtain ⟨-, b, e'⟩ := of_decide_eq_true e'
      have k := e.symm.trans e'
      simp only [root, List.cons.injEq, Leaf.mk.injEq, true_and, and_true, Nat.add_right_inj] at k
      exact congrArg Leaf.frag (h0 _ _ rfl (climb_inj D h2 _ _ _ _ _ (a.trans b.symm) k).1)
  · simp only [pass, Bool.and_eq_true, decide_eq_true_eq] at e e'
    have k := e.1.1.2.symm.trans e'.1.1.2
    simp only [rootOn, root, mkRoot, List.dropLast_concat, List.getLast?_concat, Option.elim_some, List.cons.injEq,
      Leaf.mk.injEq, true_and, and_true, Nat.add_right_inj] at k
    have t := tree_inj D h2 _ _ _ (by simp) (by simp only [List.length_map]; exact Plan.le_two_pow_lg s.m) (h2 k).1
    simp only [mkRoot, List.map_map] at t ⊢
    rw [(h1 _ _ _ _ rfl (h2 k).2).1]
    refine congrArg (· ++ _) (List.map_congr_left fun h hh => ?_)
    have t := List.map_inj_left.1 t h hh
    simp only [Function.comp, leafDig_eq] at t
    obtain ⟨t1, t2⟩ := h1 _ _ _ _ rfl t
    have t3 := h0 _ _ rfl t2
    simp only [mkLeaf, Leaf.mk.injEq, true_and, and_true] at t1 t3 ⊢
    exact ⟨t1, t3⟩
  · simp only [takeVec, Option.bind_eq_some_iff] at e e'
    obtain ⟨y, -, e⟩ := e
    obtain ⟨y', -, e'⟩ := e'
    split at e
    swap; · cases e
    split at e'
    swap; · cases e'
    simp only [Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Bool.and_eq_true, decide_eq_true_eq, Option.some.injEq,
      Prod.mk.injEq] at e e'
    obtain ⟨_, -, ⟨⟨-, a⟩, -⟩, rfl, rfl⟩ := e
    obtain ⟨_, -, ⟨⟨-, b⟩, -⟩, rfl, rfl⟩ := e'
    exact congrArg Prod.fst (h3 _ _ _ _ (Prod.mk.inj (Option.some.inj (a.symm.trans b))).2)
end
end Gyre.Async.Hashed
