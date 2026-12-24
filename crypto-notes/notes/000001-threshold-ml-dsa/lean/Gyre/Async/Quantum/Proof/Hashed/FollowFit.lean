import Gyre.Async.Quantum.Proof.Hashed.FollowFitBase
import Gyre.Async.Quantum.Proof.Hashed.FollowMirror
open Gyre.Async.Hashed.Follow.Mir Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Follow.Mir
open Gyre.Async.Arith Gyre.Async Gyre.Async.Rename Gyre.Async.Rename.Alg Gyre.Async.Both Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Coupling.Idx L} {Z : Pairing I}
attribute [local irreducible] own Scene.mid Scene.c Setup.circuit Pairing.sh
variable {k y pid x b}
theorem way_mem (h : Z.Acts k y pid x b) : ∀ w ∈ wayPts Z.S.p Z.S.h Z.S.c x y.2 b, w ∈ (Z.S.at' Z.n).2 :=
  fun _ hw => pts_mem h _ ((mem_actPts ..).2 (.inl hw))
theorem leaf_mem (h : Z.Acts k y pid x b) {z} (hz : z ∈ tested Z.S.mid x b) (e : z.2.2.2.2.sid = z.1 ∧
    z.2.2.2.2.b = z.2.2.1.b ∧ z.2.2.2.2.i = z.2.1 ∧ z.2.2.2.2.l = z.2.2.2.1) :
    stubIn (stub Z.S.dig z.2.2.2.2) ∈ (Z.S.at' Z.n).2 := by
  refine way_mem h _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.2 ⟨z, tested_mid (S := Z.S) ▸ hz, ?_⟩)))
  obtain ⟨s, i, H, l, lf⟩ := z
  dsimp only at e ⊢
  rw [if_pos e]
  exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)
theorem stub_mem (h : Z.Acts k y pid x b) {z} (hz : z ∈ stubs x b) (e : z.2.2.2.2.sid = z.1 ∧
    z.2.2.2.2.b.unpair.1 = z.2.2.1.b ∧ z.2.2.2.2.i = z.2.1 ∧ z.2.2.2.2.l = z.2.2.2.1) : stubIn z.2.2.2.2 ∈ (Z.S.at' Z.n).2 := by
  refine way_mem h _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2 ⟨z, hz, ?_⟩)))
  obtain ⟨s, i, H, l, lf⟩ := z
  dsimp only at e ⊢
  rw [if_pos e]
  exact List.mem_cons_self
theorem wood_mem (h : Z.Acts k y pid x b) (g : guard Z.S.mid x y.2 Z.S.dig b) :
    (∀ z ∈ keyed Z.S.mid x b, .leaf (keyLeaf z.1 z.2.2.1.b z.2.1 z.2.2.2.1 z.2.2.2.2.2) 0 ∈ (Z.S.at' Z.n).2) ∧
      ∀ z ∈ trees Z.S.mid x b, ∀ w ∈ rootPts Z.S.p Z.S.h z.1 z.2.2.2.2, w ∈ (Z.S.at' Z.n).2 := by
  have k {w} (hw : w ∈ woodPts Z.S.p Z.S.h Z.S.c x y.2 b) := pts_mem h w ((mem_actPts ..).2 (.inr (.inl hw)))
  rw [woodPts, if_pos (guard_mid.1 g)] at k
  exact ⟨fun z hz => k (List.mem_append_left _ (List.mem_map.2 ⟨z, keyed_mid (S := Z.S) ▸ hz, rfl⟩)),
    fun z hz w hw => k (List.mem_append_right _ (List.mem_flatMap.2 ⟨z, trees_mid (S := Z.S) ▸ hz, hw⟩))⟩
theorem vec_mem (h : Z.Acts k y pid x b) {s st j n e} (hz : (s, st, j, n, e) ∈ vecs Z.S.mid x b) :
    .vec (s, st, j, n) e ∈ (Z.S.at' Z.n).2 :=
  pts_mem h _ ((mem_actPts ..).2 (.inr (.inr (.inr (.inl (List.mem_map.2 ⟨_, vecs_mid (S := Z.S) ▸ hz, rfl⟩))))))
theorem rootOn_moved (B : Z.Base) {s n i l} {r : List (Leaf ℕ (V L))} (h : ∀ w ∈ rootPts Z.S.p Z.S.h s r, w ∈ (Z.S.at' Z.n).2) :
    rootOn Z.dig s n i l (r.map Z.sh.m.leaf) = rootOn Z.S.dig s n i l r := by
  obtain ⟨h1, h2⟩ := dig_leaves B h
  have e (D : Digs ℕ (V L)) (o : Option (Leaf ℕ (V L))) : o.elim 0 (D.leaf · 0) = (o.map (D.leaf · 0)).getD 0 := by
    cases o <;> rfl
  rw [rootOn, rootOn, h1, e, e, h2, tree_node (dig_node B), dig_node B]
theorem stubDig_still (B : Z.Base) {z : Leaf ℕ (V L)} (a : ¬ Z.sh.m.At z.sid z.i z.l) (h : stubIn z ∈ (Z.S.at' Z.n).2) :
    stubDig Z.dig z = stubDig Z.S.dig z := by
  rw [stubDig, stubDig, ← dig_leaf B h, Alg.leaf_other (lf := { z with b := z.b.unpair.1 }) a]
theorem stub_open (B : Z.Base) {lf : Leaf ℕ (V L)} (h : Z.S.O.S (stub Z.S.dig lf) = lf) :
    Z.O.S (stub Z.dig (Z.sh.m.leaf lf)) = Z.sh.m.leaf lf := by
  have e : stub Z.dig (Z.sh.m.leaf lf) = Z.sh.stub true (stub Z.S.dig lf) := by
    have k : bareOf (stub Z.S.dig lf) = { lf with frag := [] } := by simp only [bareOf, stub, Nat.unpair_pair, if_true]
    rw [Sh.stub, k, whole_slice]
    obtain ⟨a, e⟩ : ∃ a, Z.sh.m.leaf lf = { lf with part := a } := ⟨_, by conv_rhs => rw [← leaf_part Z.sh.m lf]⟩
    simp only [Mv.whole, if_true, e, stub, dig_list B]
  rw [e]
  exact (stub_eq (T := Z.sh) (O := Z.S.O) ..).trans (by rw [h, Mv.whole, if_pos rfl])
theorem sound_moved (B : Z.Base) (c : Ctx Fq (V L) ℕ) : Sound c Z.dig Z.O := by
  have h := Opening.sound (p := Z.S.p) (c := c) (tabled' B)
  rw [dig_mix]
  exact ⟨fun r s i prev N l key item hl e => h.root r s i prev N l key item hl ((open_rec B r).trans e),
    fun s st j k d xs salt n e => h.vec s st j k d xs salt n ((vec_rec B s st j k d).trans e)⟩
end Gyre.Async.Hashed.Follow.Mir
namespace Gyre.Async.Hashed
open Gyre.Async.Arith Gyre.Async Gyre.Async.Rename Gyre.Async.Rename.Alg Gyre.Async.Hashed.Follow Gyre.Async.Hashed.Follow.Mir
attribute [local irreducible] own Scene.mid Scene.c Game.Setup.circuit Pairing.sh
theorem fitted {L : Type} [Field L] [Algebra Fq L] : Fitted L := by
  refine fun I Z B => ⟨fun _ _ => sound_moved B _, fun k y pid x b b' σ m hA => ?_⟩
  intro c' x' M h1 h2 h3
  obtain ⟨w, ht, hw⟩ := M.tested
  have F := (B.lifted.fit k y pid b x hA.1 hA.2.1 hA.2.2).1
  have E : Same Z.S.mid c' := own_same B ..
  clear_value c'
  have val z (hz : z ∈ tested Z.S.mid x b) : valid Z.dig c' y.2 z.1 z.2.1 z.2.2.1 z.2.2.2.1 (w z).h (w z) =
      valid Z.S.dig Z.S.mid y.2 z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.h z.2.2.2.2 :=
    valid_congr E (dig_node B) (dig_list B) (hw z hz).1 fun e => by rw [(hw z hz).2 e, leafDig_moved B (leaf_mem hA hz e)]
  have led z (hz : z ∈ stubs x b) : leads Z.dig y.2 z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 =
      leads Z.S.dig y.2 z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 :=
    leads_congr (dig_node B) rfl fun e => stubDig_still B (by rw [e.1, e.2.2.1, e.2.2.2]; exact M.stubs.2 z hz) (stub_mem hA hz e)
  have hh z (hz : z ∈ tested Z.S.mid x b) : (w z).h = z.2.2.2.2.h := (congrArg Leaf.h (hw z hz).1 :)
  have g : guard c' x' y.2 Z.dig b' ↔ guard Z.S.mid x y.2 Z.S.dig b := by
    simp only [guard, ht, M.stubs.1, M.summed, List.forall_mem_map, x', Mir.live_proc _ _ Z.S.mid c', Mir.frame_proc, countedHere_proc,
      rooted_congr E (dig_node B) (dig_list B), E.total, E.weighs, E.itemAt]
    refine and_congr (forall₂_congr fun z hz => by rw [val z hz]) (and_congr (forall₂_congr fun z hz => by rw [led z hz])
      (and_congr .rfl (and_congr (forall₄_congr fun s n i l =>
      imp_congr (h1 _ fun _ _ _ _ => nofun) ⟨fun ⟨_, e, _, e1, e2⟩ => ?_, fun ⟨z, hz, v, e1, e2⟩ => ?_⟩)
        ⟨fun q s i H v H' key item e1 e2 e3 => ?_, fun q s i H v H' key item e1 e2 e3 => ?_⟩)))
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 e
      obtain ⟨v, e3, rfl⟩ := Option.map_eq_some_iff.1 e1
      exact ⟨z, hz, v, e3, (hh z hz).symm.trans e2⟩
    · exact ⟨_, List.mem_map_of_mem hz, _, Option.mem_map_of_mem _ e1, (hh z hz).trans e2⟩
    · exact q s i H (v.1, Z.sh.μ.share s v.1 v.2) H' _ item ((h1 (.good s i H) fun _ _ _ _ => nofun).2 e1) (by rw [e2]; rfl)
        (by rw [e3]; rfl)
    · obtain ⟨v', e4, rfl⟩ := Option.map_eq_some_iff.1 e2
      obtain ⟨u, e5, e6⟩ := Option.map_eq_some_iff.1 e3
      cases u <;> cases e6
      exact q s i H v' _ _ _ ((h1 (.good s i H) fun _ _ _ _ => nofun).1 e1) e4 e5
  refine ⟨g.trans guard_mid, fun g' z' hz' hl => ?_, fun z hz => ?_, fun z' hz' v => ?_, fun z hz v => ?_,
    fun z hz a1 a2 v => ?_, fun g' z' hz' => ?_, fun z' hz' n => ?_, h3, fun s z e => ?_, fun s st j pf e => ?_⟩
  · rw [M.trees y.2 (g.1 g')] at hz'
    obtain ⟨⟨s, n, i, l, r⟩, hz, rfl⟩ := List.mem_map.1 hz'
    have e1 := F.tree (g.1 g') _ hz hl
    dsimp only at e1 ⊢
    rw [rootOn_moved B ((wood_mem hA (g.1 g')).2 _ hz)]
    exact congrArg (List.map Z.sh.m.leaf) e1
  · rw [M.sums] at hz
    rw [totalDigs_list (dig_list B), tree_node (dig_node B)]
    exact (congrArg (List.map Z.sh.m.leaf) (F.sum z hz)).trans (sums_fixed _ hz)
  · rw [ht] at hz'
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hz'
    rw [val z hz] at v
    obtain ⟨e, e'⟩ := F.leaf z hz v
    dsimp only
    rw [hd_eq, leafAt_key, hh z hz, e, (hw z hz).2 (valid_names v).1]
    exact ⟨rfl, stub_open B e'⟩
  · rw [M.stubs.1] at hz
    rw [led z hz] at v
    obtain ⟨e, e'⟩ := F.stub z hz v
    refine ⟨?_, e'⟩
    simp only [leads, Bool.and_eq_true, decide_eq_true_eq] at v
    obtain ⟨⟨-, n1, -, n2, n3, -⟩, -⟩ := v
    rw [hd_eq, leafAt_key, e, Option.map_some, Alg.leaf_other]
    · rfl
    · rw [show _ = z.1 from (congrArg Leaf.sid e' :).trans n1, show _ = z.2.1 from (congrArg Leaf.i e' :).trans n2,
        show (Z.S.O.S z.2.2.2.2).l = z.2.2.2.1 from (congrArg Leaf.l e' :).trans n3]
      exact M.stubs.2 z hz
  · rw [M.summed] at hz
    rw [rooted_congr E (dig_node B) (dig_list B)] at v
    rw [hd_eq, totalAt_moved E.itemVals]
    exact F.total z hz a1 a2 v
  · rw [M.keyed y.2 (g.1 g')] at hz'
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hz'
    have e := F.key (g.1 g') z hz
    dsimp only at e ⊢
    rw [← keyLeaf_key, dig_leaf B ((wood_mem hA (g.1 g')).1 z hz), e, hd_eq, root_hd, List.getElem?_map]
    cases (Ctx.rootOf (Z.S.O.hd z.2.2.1) z.2.2.2.1)[z.1.m]? <;> simp [Alg.leaf_inj.eq_iff]
  · rw [M.vecs] at hz'
    obtain ⟨⟨s, st, j, l, e⟩, hz, rfl⟩ := List.mem_map.1 hz'
    have e1 := F.vec _ hz (mt (entry_ne _ _ _ _ _ e).2 n)
    dsimp only at e1 ⊢
    rw [dig_vec B (vec_mem hA hz)]
    exact congrArg (Z.sh.μ.entry s st j l) e1
  · obtain ⟨v, e1, rfl⟩ := Option.map_eq_some_iff.1 ((Mir.joinedAt_proc _ _ s).symm.trans e)
    exact F.position s v e1
  · obtain ⟨v, hv, e1⟩ := of_mem _ _ e
    cases v <;> simp only [Sh.fact, Both.Move₃.fact, Both.Move₂.fact, reduceCtorEq] at e1
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := Fact.proofHeld.inj e1
    exact F.bare _ _ _ _ hv
end Gyre.Async.Hashed
