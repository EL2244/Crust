import Gyre.Async.Quantum.Proof.Hashed.FollowFit
import Gyre.Async.Quantum.Proof.Hashed.FollowFixBase
open Gyre.Async.Coupling Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Follow.Mir
open Gyre.Async.Arith Gyre.Async Gyre.Async.Rename Gyre.Async.Both Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Classical Gyre.Async.Hashed.Opening Gyre.Async.Opening
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Z Z' : Pairing I}
def testPts (p : Game.Setup L) (h : In (V L) → Ans L) (c : Ctx Fq (V L) ℕ) (x : Proc ℕ (V L)) (way : Way (V L))
    (b : Async.Local ℕ (V L)) : List (In (V L)) :=
  wayPts p h c x way b ++ woodPts p h c x way b ++ totPts p h c x b ++ vecPts c x b
theorem mem_test {p : Game.Setup L} {h c x way b y} :
    y ∈ actPts p h c x way b ↔ y ∈ testPts p h c x way b ∨ y ∈ chainPts p h c x b := by
  simp only [mem_actPts, testPts, List.mem_append, or_assoc]
theorem test_send {p : Game.Setup L} {h c x way s l y} : testPts p h c x way (.send s l y) = [] := by
  simp only [testPts, wayPts, woodPts, totPts, vecPts, tested, stubs, summed, keyed, trees, sums, vecs, List.flatMap_nil,
    List.map_nil, List.append_nil, ite_self]
attribute [local irreducible] own Scene.mid Scene.c Setup.circuit Pairing.sh
theorem test_mid {S : Scene L} {x way b} : testPts S.p S.h S.mid x way b = testPts S.p S.h S.c x way b := by
  simp only [testPts, wayPts, woodPts, totPts, vecPts, tested_mid, summed_mid, keyed_mid, trees_mid, sums_mid, vecs_mid, guard_mid]
theorem mix_open (B : Z.Base) {x} (h : ¬ Veiled Z.S.p x) : mix Z x = Z.S.h x := (if_neg h).trans (B.ok.open' x h)
theorem path_moved (B : Z.Base) : ∀ ws v n, (pathPts Z.S.h v n ws).map Z.moved = pathPts (mix Z) v n ws
  | [], _, _ => rfl
  | w :: ws, v, n => by
    simp only [pathPts, List.map_cons, path_moved B ws]
    split_ifs <;> rw [mix_open B (x := .node _ _) id] <;> rfl
theorem node_moved (B : Z.Base) : ∀ d ds, (nodePts Z.S.p Z.S.h d ds).map Z.moved = nodePts Z.S.p (mix Z) d ds
  | 0, _ => rfl
  | d + 1, ds => by
    simp only [nodePts, List.map_append, node_moved B d, ← dig_mix, tree_node (dig_node B)]
    rfl
theorem moved_list (z) : Z.moved (.list z) = .list z := rfl
theorem moved_node (a b) : Z.moved (.node a b) = .node a b := rfl
theorem stub_moved (B : Z.Base) (lf) :
    Z.moved (stubIn (stub Z.S.dig lf)) = stubIn (stub (digs Z.S.p (mix Z) (mix Z)) (Z.sh.m.leaf lf)) := by
  rw [stubIn_stub, stubIn_stub, moved_leaf, leaf_slice, mix_open B (x := .list _) id]
  congr 5
  conv_lhs => rw [← leaf_part Z.sh.m lf]
theorem leaf_moved (B : Z.Base) (lf) : (leafPts Z.S.p Z.S.h lf).map Z.moved = leafPts Z.S.p (mix Z) (Z.sh.m.leaf lf) := by
  simp only [leafPts, List.map_cons, List.map_nil, moved_list, ← stub_moved B]
  congr 2
  conv_lhs => rw [← leaf_part Z.sh.m lf]
theorem root_moved (B : Z.Base) {s r} (h : ∀ w ∈ rootPts Z.S.p Z.S.h s r, w ∈ (Z.S.at' Z.n).2) :
    (rootPts Z.S.p Z.S.h s r).map Z.moved = rootPts Z.S.p (mix Z) s (r.map Z.sh.m.leaf) := by
  obtain ⟨h1, h2⟩ := dig_leaves B h
  simp only [rootPts, List.map_append, node_moved B, ← dig_mix, h1, tree_node (dig_node B), List.map_flatMap, leaf_moved B]
  rw [← List.map_dropLast, List.flatMap_map, List.getLast?_map] at *
  cases e : r.getLast? with
  | none => rfl
  | some z =>
    rw [e] at h2
    simp only [Option.toList_some, Option.map_some, List.flatMap_singleton, List.map_cons, List.map_nil, moved_leaf, moved_node,
      Option.some.inj h2]
theorem sum_moved (B : Z.Base) (s zs) : (sumPts Z.S.p Z.S.h s zs).map Z.moved = sumPts Z.S.p (mix Z) s zs := by
  simp only [sumPts, List.map_append, node_moved B, ← dig_mix, totalDigs_list (dig_list B), List.map_map, Function.comp_def,
    moved_list]
theorem test_moved (B : Z.Base) {k y pid x b c' x' b'} (hA : Z.Acts k y pid x b) (M : Z.Mirror Z.S.mid c' x x' b b')
    (g : guard c' x' y.2 Z.dig b' ↔ guard Z.S.c x y.2 Z.S.dig b) :
    (testPts Z.S.p Z.S.h Z.S.c x y.2 b).map Z.moved = testPts Z.S.p (mix Z) c' x' y.2 b' := by
  obtain ⟨w, ht, hw⟩ := M.tested
  rw [← test_mid]
  simp only [testPts, List.map_append]
  refine congrArg₂ _ (congrArg₂ _ (congrArg₂ _ ?_ ?_) ?_) ?_
  · simp only [wayPts, List.map_append, ht, M.stubs.1, M.summed, List.flatMap_map, List.map_flatMap]
    refine congrArg₂ _ (congrArg₂ _ (List.flatMap_congr fun z hz => ?_) (List.flatMap_congr fun z hz => ?_))
      (List.flatMap_congr fun ⟨s, i, H, l⟩ _ => ?_)
    · obtain ⟨h1, h2⟩ := hw z hz
      have h3 := leaf_mem hA hz
      generalize w z = v at h1 h2
      obtain ⟨s, i, H, l, lf⟩ := z
      have e : v.sid = lf.sid ∧ v.b = lf.b ∧ v.i = lf.i ∧ v.l = lf.l ∧ v.h = lf.h :=
        ⟨(congrArg Leaf.sid h1 :), (congrArg Leaf.b h1 :), (congrArg Leaf.i h1 :), (congrArg Leaf.l h1 :), (congrArg Leaf.h h1 :)⟩
      simp only [e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2]
      split_ifs with n
      · rw [List.map_append, leaf_moved B, path_moved B, show v = _ from h2 n, ← stub_moved B, mix_moved B (h3 n)]
      · rfl
    · have h2 := M.stubs.2 z hz
      have h3 := stub_mem hA hz
      obtain ⟨s, i, H, l, t⟩ := z
      dsimp only at h2 h3 ⊢
      split_ifs with n
      · have e : Z.moved (stubIn t) = stubIn t := by
          rw [stubIn, moved_leaf, Alg.leaf_other (by rw [← n.1, ← n.2.2.1, ← n.2.2.2] at h2; exact h2)]
        have := mix_moved B (h3 n)
        rw [e] at this
        rw [List.map_cons, path_moved B, e, this]
      · rfl
    · simp only [List.map_cons, path_moved B, moved_list, mix_open B (x := .list _) id]
  · simp only [woodPts, ← dig_mix, g, ← guard_mid (S := Z.S)]
    split_ifs with g'
    swap
    · rfl
    rw [M.keyed y.2 g', M.trees y.2 g', List.map_append, List.map_map, List.map_map, List.map_flatMap, List.flatMap_map]
    exact congrArg₂ _ (List.map_congr_left fun z _ => (moved_leaf ..).trans (by rw [Alg.keyLeaf_key]; rfl))
      (List.flatMap_congr fun z hz => root_moved B ((wood_mem hA g').2 z hz))
  · simp only [totPts, ← dig_mix, M.sums, List.map_flatMap, sum_moved B]
  · simp only [vecPts, M.vecs, List.map_map]
    exact List.map_congr_left fun _ _ => moved_vec ..
theorem record_iff {S : Scene L} {x} : ∀ {n}, x ∈ (S.at' n).2 → ∃ k y, S.l[k]? = some y ∧
    x ∈ reads S.p S.u S.H S.h S.τ S.ς S.π (.act y.1 y.2) (S.at' k).1
  | 0, h => nomatch h
  | n + 1, h => by
    cases e : S.l[n]? with
    | none =>
      have := List.getElem?_eq_none_iff.1 e
      rw [at_stay (by omega), ← at_stay this] at h
      exact record_iff h
    | some y =>
      rw [S.at_succ e] at h
      exact (List.mem_append.1 h).elim (fun h => ⟨n, y, e, h⟩) record_iff
theorem test_of_record {x} (h : x ∈ (Z.S.at' Z.n).2) (t : Test x) :
    ∃ k y pid z b, Z.Acts k y pid z b ∧ x ∈ testPts Z.S.p Z.S.h Z.S.c z y.2 b := by
  obtain ⟨k, y, e, h⟩ := record_iff h
  simp only [reads] at h
  split at h
  · rename_i pid b e'
    cases e2 : (Z.S.at' k).1.running pid with
    | none => rw [e2] at h; cases h
    | some z =>
      rw [e2, Option.elim_some, mem_test] at h
      refine ⟨k, y, pid, z, b, ⟨e, e', e2⟩, ?_⟩
      unfold Scene.c
      exact h.resolve_right fun h => chain_free x h t
  · rename_i n _
    cases e2 : (Z.S.at' k).1.net[n]? <;> rw [e2] at h
    exacts [(nomatch h), (msg_free x h t).elim]
  · exact (msg_free x h t).elim
  · cases h
theorem test_moved_iff {x} : Test (Z.moved x) ↔ Test x := by cases x <;> rfl

structure Twin (Z Z' : Pairing I) : Prop where
  (p : Z.S.p = Z'.S.p) (u : Z.S.u = Z'.S.u) (H : Z.S.H = Z'.S.H) (l : Z.S.l = Z'.S.l) (g : Z.g = Z'.g) (g' : Z.g' = Z'.g')
  (τ : Z.τ = Z'.τ) (τ' : Z.ω'.τ' = Z'.ω'.τ') (ς : Z.ω'.ς = Z'.ω'.ς) (π : Z.ω'.π = Z'.ω'.π) (tape : Z.ω'.2 = Z'.ω'.2)
theorem Twin.symm (t : Twin Z Z') : Twin Z' Z :=
  ⟨t.p.symm, t.u.symm, t.H.symm, t.l.symm, t.g.symm, t.g'.symm, t.τ.symm, t.τ'.symm, t.ς.symm, t.π.symm, t.tape.symm⟩
theorem plain_congr {E E' : Coupling.Env L} {ω ω' : Ω I} (h : E.u = E'.u) (h' : ω.2 = ω'.2) :
    plain E ω = plain E' ω' := by
  obtain ⟨_, _, _⟩ := E
  obtain ⟨_, _, _⟩ := E'
  obtain ⟨_, _⟩ := ω
  obtain ⟨_, _⟩ := ω'
  cases h
  cases h'
  rfl
variable (t : Twin Z Z')
include t
theorem Twin.at' : Z.at' = Z'.at' := funext fun k => by
  have e : Z.step = Z'.step := funext₂ fun y z => by
    simp only [Pairing.step, plain_congr (E := Z.E) (E' := Z'.E) t.u t.tape, t.p, t.u, t.H, t.g, t.g', t.τ, t.τ', t.ς, t.π]
  simp only [Pairing.at', e, t.l]
theorem Twin.own : Z.own = Z'.own := funext₂ fun _ _ => by simp only [Pairing.own, t.p, t.u, t.g, t.τ, t.τ', t.π]
theorem Twin.circ : Z.circ = Z'.circ := by
  funext m σ x b
  cases b <;> simp only [Pairing.circ, Pairing.own, t.p, t.u, t.H, t.g, t.τ, t.τ', t.π]
theorem Twin.mix : Mir.mix Z = Mir.mix Z' := funext fun _ => by simp only [Mir.mix, t.p, t.g, t.g']
theorem Twin.dig : Z.dig = Z'.dig := by simp only [Pairing.dig, t.p, t.g, t.g']
theorem Twin.n : Z.n = Z'.n := congrArg List.length t.l
variable (T : Tracks L) (h : Z.Ok) (h' : Z'.Ok)
include T h h'
theorem Twin.state {k} (hk : k ≤ Z.n) : Z.σ' k = Z'.σ' k := by
  rw [← (T I Z h).2.1 k hk, ← (T I Z' h').2.1 k (t.n ▸ hk), t.at']
theorem Twin.acts {k y pid x b} (hA : Z.Acts k y pid x b) (hb : ∀ s l y, b ≠ .send s l y) : ∃ x' b', Z'.Acts k y pid x' b' ∧
    (testPts Z.S.p Z.S.h Z.S.c x y.2 b).map Z.moved = (testPts Z'.S.p Z'.S.h Z'.S.c x' y.2 b').map Z'.moved ∧
    (guard Z.S.c x y.2 Z.S.dig b ↔ guard Z'.S.c x' y.2 Z'.S.dig b') ∧ (Changed b ↔ Changed b') := by
  have e := t.state T h h' (le_n hA).le
  have r := congrArg (·.running pid) e
  simp only [running_state, hA.2.2, Option.map_some] at r
  obtain ⟨x', hx', e1⟩ := Option.map_eq_some_iff.1 r.symm
  obtain ⟨b', hb'⟩ := named_loc (τ' := Z'.S.τ) (ς' := Z'.S.ς) hA.2.1 hb hx'
  have hA' : Z'.Acts k y pid x' b' := ⟨t.l ▸ hA.1, t.p ▸ hb', hx'⟩
  obtain ⟨a, n1, M1, g1, c1⟩ := (T I Z h).2.2 k y pid x b hA
  obtain ⟨a', n2, M2, g2, c2⟩ := (T I Z' h').2.2 k y pid x' b' hA'
  rw [← t.p, ← t.τ, ← t.ς, ← e, n1] at n2
  obtain rfl : a = a' := (Act.loc.inj (Option.some.inj n2)).2
  refine ⟨x', b', hA', ?_, g1.symm.trans (.trans ?_ g2), c1.symm.trans c2⟩
  · rw [test_moved (T I Z h).1 hA M1 g1, test_moved (T I Z' h').1 hA' M2 g2, e1, ← e, t.own, t.circ, t.at', t.mix, t.p]
  · rw [e1, ← e, t.own, t.circ, t.at', t.dig]
theorem Twin.sub {x y} (e : Test x) (m : (x, y) ∈ rec' Z) : (x, y) ∈ rec' Z' := by
  have e1 := tabled' (T I Z h).1 _ m
  obtain ⟨x₀, h1, rfl⟩ := mem_moved.1 m
  rw [onIn_eq] at e e1 ⊢
  obtain ⟨k, w, pid, z, b, hA, h2⟩ := test_of_record (mem_D.1 h1).1 (test_moved_iff.1 e)
  obtain ⟨z', b', hA', h3, -⟩ := t.acts T h h' hA (by rintro s l v rfl; rw [test_send] at h2; cases h2)
  obtain ⟨x₁, h4, h5⟩ := List.mem_map.1 (h3 ▸ List.mem_map_of_mem h2)
  have h6 := pts_mem hA' x₁ (mem_test.2 (.inl h4))
  exact mem_moved.2 ⟨x₁, mem_D.2 ⟨h6, by rw [← mix_moved (T I Z' h').1 h6, h5, ← t.mix]; exact e1⟩, (onIn_eq _).trans h5⟩
theorem Twin.entries (x y) (e : Test x) : (x, y) ∈ rec' Z ↔ (x, y) ∈ rec' Z' := ⟨t.sub T h h' e, t.symm.sub T h' h e⟩
end Gyre.Async.Hashed.Follow.Mir
