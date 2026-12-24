import Gyre.Async.Proof.Digests.View
import Gyre.Async.Quantum.Proof.Hashed.FollowMirrorBase
import Gyre.Async.Quantum.Proof.Hashed.OpensMove
open Gyre.Async.Coupling Gyre.Async.Digests Gyre.Async.Game Common
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Hashed.Follow.Mir
open Gyre.Async.Arith Gyre.Async Gyre.Async.Rename Gyre.Async.Rename.Alg Gyre.Async.Both Gyre.Async.Ctx Gyre.Async.Base Gyre.Async.Game Gyre.Async.Luck Classical
section
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P] {c : Ctx K A P} {W l}
  {x : Proc P A} {b : Async.Local P A} {D D' : Digs P A}
theorem tested_set : tested (Vec.setMul c W l) x b = tested c x b := rfl
theorem guard_set {way} : guard (Vec.setMul c W l) x way D b ↔ guard c x way D b := Iff.rfl
theorem summed_set : summed (Vec.setMul c W l) x b = summed c x b := rfl
theorem keyed_set : keyed (Vec.setMul c W l) x b = keyed c x b := rfl
theorem sums_set : sums (Vec.setMul c W l) x D b = sums c x D b := rfl
theorem trees_set : trees (Vec.setMul c W l) x b = trees c x b := rfl
theorem mkRoot_set : (Vec.setMul c W l).mkRoot = c.mkRoot := rfl
theorem totals_set {s i H} : totals (Vec.setMul c W l) ((Vec.setMul c W l).weighs s i H) = totals c (c.weighs s i H) := rfl
theorem vecs_set : vecs (Vec.setMul c W l) x b = vecs c x b := by
  unfold vecs
  split
  · simp only [Luck.mulSend_isSome, Mul.live_set, Mul.gate_set, Mul.myPt_set, Vec.colsOn_set, Vec.masksOn_set]
  · rfl
  · rfl
theorem tree_node (h : D'.node = D.node) : ∀ d ds, tree D' d ds = tree D d ds
  | 0, _ => rfl
  | d + 1, _ => by simp only [tree, tree_node h d, h]
theorem levels_node (h : D'.node = D.node) : ∀ d ds, levels D' d ds = levels D d ds
  | 0, _ => rfl
  | d + 1, _ => by simp only [levels, levels_node h d, tree_node h]
theorem climb_node (h : D'.node = D.node) : ∀ ws v n, climb D' v n ws = climb D v n ws
  | [], _, _ => rfl
  | _ :: ws, _, _ => by simp only [climb, climb_node h ws, h]
theorem leafDig_eq (lf : Leaf P A) : leafDig D lf = D.leaf { lf with frag := [] } (D.list { lf with part := 0 }) := by
  simp only [leafDig, stubDig, stub, Nat.unpair_pair]
theorem totalDigs_list (h : D'.list = D.list) (zs) : totalDigs D' zs = totalDigs D zs := by simp only [totalDigs, h]
theorem rooted_congr {c' : Ctx K A P} (e : Same c c') (h : D'.node = D.node) (h' : D'.list = D.list) (way s i H l) :
    rooted D' c' way s i H l = rooted D c way s i H l := by
  have e1 : sumName c' = sumName c := by
    funext s i prev N
    unfold sumName
    rw [e.itemVals]
  unfold rooted
  rw [e.itemVals, e1, climb_node h, h']
theorem leads_congr (h : D'.node = D.node) {way s i H l} {z z' : Leaf P A} (h1 : { z' with part := z.part } = z)
    (h2 : z.sid = s ∧ z.b.unpair.1 = H.b ∧ z.i = i ∧ z.l = l → stubDig D' z' = stubDig D z) :
    leads D' way s i H l z' = leads D way s i H l z := by
  have e : z'.sid = z.sid ∧ z'.b = z.b ∧ z'.i = z.i ∧ z'.l = z.l ∧ z'.h = z.h ∧ z'.frag = z.frag := by
    rw [← h1]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := e
  simp only [leads, e1, e2, e3, e4, e5, e6, climb_node h]
  by_cases e : z.sid = s ∧ z.b.unpair.1 = H.b ∧ z.i = i ∧ z.l = l
  · rw [h2 e]
  · rw [decide_eq_false fun k : _ ∧ _ ∧ _ ∧ _ ∧ z.frag = [] => e ⟨k.1, k.2.1, k.2.2.1, k.2.2.2.1⟩]
    simp only [Bool.and_false, Bool.false_and]
theorem valid_congr {c' : Ctx K A P} (e : Same c c') (h : D'.node = D.node) (h' : D'.list = D.list) {way s i H l}
    {lf lf' : Leaf P A} (h1 : { lf' with part := lf.part } = lf)
    (h2 : lf.sid = s ∧ lf.b = H.b ∧ lf.i = i ∧ lf.l = l → leafDig D' lf' = leafDig D lf) :
    valid D' c' way s i H l lf'.h lf' = valid D c way s i H l lf.h lf := by
  obtain ⟨a, rfl⟩ : ∃ a, lf' = { lf with part := a } := ⟨lf'.part, by rw [← h1]⟩
  have k : leads D' way s i H l (stub D' { lf with part := a }) = leads D way s i H l (stub D lf) :=
    leads_congr h (by simp only [stub, h']) fun n => h2 (by simpa only [stub, Nat.unpair_pair] using n)
  simp only [valid, k, e.sliceOk, e.weighs, rooted_congr e h h']
theorem totalAt_moved {c' : Ctx K A P} (e : c'.itemVals = c.itemVals) (m : Mv K A P) (s i H l) :
    c'.totalAt s i (onHd m.leaf H) l = c.totalAt s i H l := by
  have k : (H.roots.map (·.map m.leaf)).getD s.n [] = (H.roots.getD s.n []).map m.leaf := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases H.roots[s.n]? <;> rfl
  simp only [Ctx.totalAt, e, onHd, Header.b, k, List.getElem?_map]
  congr 1
  cases (H.roots.getD s.n [])[s.members.idxOf l]? with
  | none => rfl
  | some lf =>
    have f := (Alg.leaf_names (m := m) lf).2.2.2.2.2
    have g : m.leaf lf = Ctx.totLeaf s (H.prev.length + 1) i l lf.frag ↔ lf = Ctx.totLeaf s (H.prev.length + 1) i l lf.frag := by
      rw [← totLeaf_key (m := m), Alg.leaf_inj.eq_iff, totLeaf_key]
    simp only [Option.map_some, Option.filter_some]
    split_ifs with a b b
    exacts [congrArg some f, (b (decide_eq_true (by have := of_decide_eq_true a; rwa [f, g] at this))).elim,
      (a (decide_eq_true (by rw [f, g]; exact of_decide_eq_true b))).elim, rfl]
theorem totals_fixed (m : Mv K A P) (W' s i prev N ks sh) :
    (totals c W' s i prev N ks sh).map m.leaf = totals c W' s i prev N ks sh := by
  simp only [totals, List.map_map]
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp_apply]
  split_ifs <;> exact totLeaf_key ..
theorem sums_fixed (m : Mv K A P) {z} (h : z ∈ sums c x D b) : z.2.2.2.2.map m.leaf = z.2.2.2.2 := by
  unfold sums at h
  split at h
  · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 (Option.mem_toList.1 h)
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact totals_fixed ..
  · cases h
theorem leaf_slice (m : Mv K A P) (lf : Leaf P A) (xs) : m.leaf { lf with frag := xs } = { m.leaf lf with frag := xs } :=
  whole_slice m true lf xs
theorem leaf_part (m : Mv K A P) (lf : Leaf P A) : { m.leaf lf with part := lf.part } = lf := whole_names m true lf
theorem leaf_zero (m : Mv K A P) (lf : Leaf P A) : { m.leaf lf with part := 0 } = { lf with part := 0 } :=
  congrArg (fun z : Leaf P A => { z with part := 0 }) (leaf_part m lf)
theorem entry_nil (μ : Move₂ K A P) (s st j k d) : μ.entry s st j k ([], d) = ([], d) := by
  simp [Move₂.entry, Move₂.vec]
theorem entry_ne (μ : Move₂ K A P) (s st j k) (e : List A × ℕ) : (μ.entry s st j k e).1 = [] ↔ e.1 = [] := by
  simp only [Move₂.entry, Move₂.vec]
  split <;> simp
theorem entry_off (μ : Move₂ K A P) {s j k} (h : ¬ (μ.hon s j && μ.hon s k) = true) (st e) : μ.entry s st j k e = e := by
  simp only [Move₂.entry, Move₂.vec, h, Bool.false_eq_true, if_false, Bool.false_and]
end
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {Z : Pairing I} {S : Scene L}
theorem params_set (p : Game.Setup L) (u τ υ υ' π z S f) :
    let c υ : Ctx Fq (V L) ℕ := { p.params u τ υ π z S with cor := f }
    c υ' = Vec.setMul (c υ) (c υ').weight ((c υ').mulMasked, (c υ').mulForms) := rfl
theorem mid_set : S.mid = Vec.setMul S.c S.mid.weight (S.mid.mulMasked, S.mid.mulForms) :=
  params_set { S.p with cor := fun _ => true } S.u _ _ _ S.π _ _ S.p.cor
theorem hon_pair (s : Sd L) (j k : ℕ) : (Z.sh.μ.hon s j && Z.sh.μ.hon s k) = true ↔ Z.S.p.pair s j k :=
  both_iff (p := Z.S.p.toSetup) (fun _ _ => rfl) s j k
theorem hidden_iff {lf : Leaf ℕ (V L)} : Hidden Z.S.p lf ↔ Z.sh.m.c.honest lf.sid lf.i = true ∧
    Z.sh.m.c.honest lf.sid lf.l = true ∧ (lf.h = 0 ∨ Z.sh.m.c.honest lf.sid lf.h = true) := View.hidden_iff (p := Z.S.q) (t := Z.S.t)
theorem moved_leaf (lf d) : Z.moved (.leaf lf d) = .leaf (Z.sh.m.leaf lf) d := rfl
theorem stubIn_stub {p : Game.Setup L} {h : In (V L) → Ans L} (lf : Leaf ℕ (V L)) :
    stubIn (stub (digs p h h) lf) = .leaf { lf with frag := [] } (h (.list { lf with part := 0 })).1 := by
  simp only [stubIn, stub, Nat.unpair_pair]
  rfl
theorem moved_vec (s st j k e) : Z.moved (.vec (s, st, j, k) e) = .vec (s, st, j, k) (Z.sh.μ.entry s st j k e) := rfl
theorem digest_leaf (lf) : Digests.digest Z.S.p (Z.sh.m.leaf lf) = Digests.digest Z.S.p lf :=
  Digests.digest_leaf (p := Z.S.q) (t := Z.S.t) lf
attribute [local irreducible] own Scene.mid Scene.c Setup.circuit Pairing.sh
theorem tested_mid {x b} : tested S.mid x b = tested S.c x b := by rw [mid_set, tested_set]
theorem guard_mid {x way D b} : guard S.mid x way D b ↔ guard S.c x way D b := by rw [mid_set, guard_set]
theorem trees_mid {x b} : trees S.mid x b = trees S.c x b := by rw [mid_set, trees_set]
theorem summed_mid {x b} : summed S.mid x b = summed S.c x b := by rw [mid_set, summed_set]
theorem keyed_mid {x b} : keyed S.mid x b = keyed S.c x b := by rw [mid_set, keyed_set]
theorem sums_mid {x D b} : sums S.mid x D b = sums S.c x D b := by rw [mid_set, sums_set]
theorem vecs_mid {x b} : vecs S.mid x b = vecs S.c x b := by rw [mid_set, vecs_set]
theorem mkRoot_mid : S.mid.mkRoot = S.c.mkRoot := by rw [mid_set, mkRoot_set]
theorem totals_mid {s i H} : totals S.mid (S.mid.weighs s i H) = totals S.c (S.c.weighs s i H) := by rw [mid_set, totals_set]
theorem at_stay {k} (h : S.l.length ≤ k) : S.at' k = S.at' S.l.length := by
  simp only [Scene.at', List.take_of_length_le h, List.take_length]
theorem record_mono {k} : ∀ {n}, k ≤ n → ∀ x ∈ (S.at' k).2, x ∈ (S.at' n).2 := by
  intro n h
  induction h with
  | refl => exact fun _ h => h
  | @step n _ ih =>
    intro x hx
    cases e : S.l[n]? with
    | none =>
      have := List.getElem?_eq_none_iff.1 e
      rw [at_stay (by omega), ← at_stay this]
      exact ih x hx
    | some y => rw [S.at_succ e]; exact List.mem_append_right _ (ih x hx)
theorem pts_mem {k y pid x b} (h : Z.Acts k y pid x b) : ∀ z ∈ actPts Z.S.p Z.S.h Z.S.c x y.2 b, z ∈ (Z.S.at' Z.n).2 := fun z hz => by
  refine record_mono (le_n h) z ?_
  rw [Z.S.at_succ h.1]
  refine List.mem_append_left _ ?_
  simp only [reads, h.2.1, h.2.2, Option.elim_some]
  unfold Scene.c at hz
  exact hz
theorem mem_D {x y} : (x, y) ∈ S.D ↔ x ∈ (S.at' S.l.length).2 ∧ y = S.h x := by
  simp only [Scene.D, Link.graph, List.mem_toFinset, List.mem_map, Prod.mk.injEq]
  exact ⟨fun ⟨_, h, e, e'⟩ => e ▸ ⟨h, e'.symm⟩, fun ⟨h, e⟩ => ⟨_, h, rfl, e.symm⟩⟩
theorem tabled : Opening.Tabled S.h S.D := fun _ h => (mem_D.1 h).2
theorem veiled_moved (x) : Veiled Z.S.p (Z.moved x) ↔ Veiled Z.S.p x := by
  rcases x with ⟨lf, d⟩ | _ | _ | _ | ⟨⟨s, st, j, k⟩, e⟩ | _ | _ | _ | _ | _ <;> try rfl
  obtain ⟨h1, -, h3, h4, h5, -⟩ := Alg.leaf_names (m := Z.sh.m) lf
  simp only [moved_leaf, Veiled, Hidden, h1, h3, h4, h5]
theorem moved_open (B : Z.Base) {x} (h : ¬ Veiled Z.S.p x) : Z.moved x = x := by
  rcases x with ⟨lf, d⟩ | _ | _ | _ | ⟨⟨s, st, j, k⟩, e⟩ | _ | _ | _ | _ | _ <;> try rfl
  · rw [moved_leaf, View.leaf_open (rel B) (mt hidden_iff.2 h)]
  · rw [moved_vec, entry_off _ (mt (hon_pair s j k).1 h)]
variable (Z) in
def mix (x : In (V L)) : Ans L := if Veiled Z.S.p x then Z.g' x else Z.g x
variable (Z) in
abbrev rec' : Finset (In (V L) × Ans L) :=
  Opening.moved Z.S.D Z.sh.m.leaf fun y e => Z.sh.μ.entry y.1 y.2.1 y.2.2.1 y.2.2.2 e
theorem onIn_eq (x) : Opening.onIn Z.sh.m.leaf (fun y e => Z.sh.μ.entry y.1 y.2.1 y.2.2.1 y.2.2.2 e) x = Z.moved x := by
  rcases x with ⟨lf, d⟩ | _ | _ | _ | ⟨⟨s, st, j, k⟩, e⟩ | _ | _ | _ | _ | _ <;> first | rfl | exact (moved_leaf ..).symm | exact (moved_vec ..).symm
theorem mix_moved (B : Z.Base) {x} (h : x ∈ (Z.S.at' Z.n).2) : mix Z (Z.moved x) = Z.S.h x := by
  unfold mix
  split_ifs with e
  · exact B.ok.veiled x h ((veiled_moved x).1 e)
  · have := mt (veiled_moved x).2 e
    rw [moved_open B this, B.ok.open' x this]
theorem dig_mix : Z.dig = digs Z.S.p (mix Z) (mix Z) := by
  have on {x} (e : Veiled Z.S.p x) : mix Z x = Z.g' x := if_pos e
  have off {x} (e : ¬ Veiled Z.S.p x) : mix Z x = Z.g x := if_neg e
  simp only [digs, ite_self, Digs.mk.injEq]
  refine ⟨funext₂ fun lf d => ?_, funext fun z => by rw [off (x := .list z) id], funext₂ fun a b => by rw [off (x := .node a b) id],
    funext fun s => funext fun st => funext fun j => funext fun k => funext fun e => ?_⟩ <;> split_ifs with h
  exacts [by rw [on (x := .leaf lf d) h], by rw [off (x := .leaf lf d) h], by rw [on (x := .vec (s, st, j, k) e) h],
    by rw [off (x := .vec (s, st, j, k) e) h]]
theorem tabled' (B : Z.Base) : Opening.Tabled (mix Z) (rec' Z) := fun ⟨_, y⟩ h => by
  obtain ⟨x, h1, rfl⟩ := Opening.mem_moved.1 h
  rw [onIn_eq, mix_moved B (mem_D.1 h1).1]
  exact (mem_D.1 h1).2
theorem keeps_leaf : Opening.Keeps Z.sh.m.leaf where
  names lf := let ⟨a, b, c, d, e, _⟩ := Alg.leaf_names (m := Z.sh.m) lf; ⟨a, b, c, d, e⟩
  frag := leaf_slice _
  zero lf e := Alg.leaf_other fun a => by have := (View.honest_position a.2.2).1; omega
  high lf e := if_neg fun a => a.2.elim (fun h => by omega) fun h => by have := (Dealing.mem_positions.1 h).2; omega
theorem open_rec (B : Z.Base) (r) : openRoot (rec' Z) r = Z.O.G r := Opening.openRoot_moved B.ok.ok.apart keeps_leaf r
theorem vec_rec (B : Z.Base) (s st j k d) : openVec (rec' Z) s st j k ([], d) = Z.O.V s st j k ([], d) :=
  Opening.openVec_moved B.ok.ok.apart (fun _ => entry_nil ..) (fun e n => mt (entry_ne _ _ _ _ _ e).1 n) d
theorem dig_node (B : Z.Base) : Z.dig.node = Z.S.dig.node :=
  funext₂ fun a b => congrArg (fun y : Ans L => (y.1 : ℕ)) (B.ok.open' (.node a b) id)
theorem dig_list (B : Z.Base) : Z.dig.list = Z.S.dig.list :=
  funext fun z => congrArg (fun y : Ans L => (y.1 : ℕ)) (B.ok.open' (.list z) id)
theorem dig_leaf (B : Z.Base) {z d} (h : .leaf z d ∈ (Z.S.at' Z.n).2) : Z.dig.leaf (Z.sh.m.leaf z) d = Z.S.dig.leaf z d := by
  have e {p : Game.Setup L} {h : In (V L) → Ans L} (z d) : (digs p h h).leaf z d = (h (.leaf z d)).1 := by
    simp only [digs, ite_self]
  rw [dig_mix, e, e, ← moved_leaf, mix_moved B h]
theorem leafDig_moved (B : Z.Base) {lf} (h : stubIn (stub Z.S.dig lf) ∈ (Z.S.at' Z.n).2) :
    leafDig Z.dig (Z.sh.m.leaf lf) = leafDig Z.S.dig lf := by
  rw [stubIn_stub] at h
  rw [leafDig_eq, leafDig_eq, dig_list B, ← leaf_slice, leaf_zero]
  exact dig_leaf B h
theorem dig_vec (B : Z.Base) {s st j k e} (h : .vec (s, st, j, k) e ∈ (Z.S.at' Z.n).2) :
    Z.dig.vec s st j k (Z.sh.μ.entry s st j k e) = Z.S.dig.vec s st j k e := by
  rw [dig_mix, Opening.vec_eq, Opening.vec_eq, ← moved_vec, mix_moved B h]
theorem dig_leaves (B : Z.Base) {s} {r : List (Leaf ℕ (V L))} (h : ∀ w ∈ rootPts Z.S.p Z.S.h s r, w ∈ (Z.S.at' Z.n).2) :
    (r.map Z.sh.m.leaf).dropLast.map (leafDig Z.dig) = r.dropLast.map (leafDig Z.S.dig) ∧
      (r.map Z.sh.m.leaf).getLast?.map (Z.dig.leaf · 0) = r.getLast?.map (Z.S.dig.leaf · 0) := by
  constructor
  · rw [← List.map_dropLast, List.map_map]
    exact List.map_congr_left fun lf hl => leafDig_moved B (h _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.2 ⟨lf, hl, List.mem_cons_of_mem _ List.mem_cons_self⟩))))
  · rw [List.getLast?_map]
    cases e : r.getLast? with
    | none => rfl
    | some z => exact congrArg some (dig_leaf B (h _ (List.mem_append_right _ (by simp [e]))))
end Gyre.Async.Hashed.Follow.Mir
