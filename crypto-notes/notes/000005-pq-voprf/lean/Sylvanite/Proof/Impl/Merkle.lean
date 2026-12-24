import Sylvanite.Gen.Merkle
import Sylvanite.Proof.Impl.Xof
import Sylvanite.Proof.Math.Merkle
import Sylvanite.Proof.Math.Hash
/-! The Rust Merkle tree computes `Spec.Merkle`. -/
open Aeneas Aeneas.Std sylvanite_core
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl.Merkle
open Sylvanite.Merkle

abbrev Dg := Array U64 num(digestWords)#usize

/-- Node `i` of a tree held in a slice. -/
def treeV (t : List Dg) (i : ℕ) : Digest := digestV t[i]!

def idsV (l : List Usize) : List ℕ := l.map (·.val)

def nodesV (l : List (Usize × Dg)) : List (ℕ × Digest) := l.map fun e => (e.1.val, digestV e.2)

abbrev nodeF (tag : U64) : ℕ → Digest → Digest → Digest := Hash.node hashFn tag.bv

theorem ofFn_digestV (d : Dg) : List.ofFn (digestV d) = wordsV d.val := by
  apply List.ext_getElem (by simp [wordsV])
  intro i h1 h2
  have hi : i < d.val.length := by simpa [wordsV] using h2
  simp only [List.getElem_ofFn, digestV, wordsV, List.getElem_map]
  rw [getElem!_pos d.val i hi]

theorem usize_big : 2 ^ 32 - 1 ≤ Usize.max := by scalar_tac

theorem sidx {α} [Inhabited α] (a : Slice α) (i : Usize) (h : i.val < a.val.length) :
    a.index_usize i ⦃ x => x = a.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩; rw [hx, getElem!_pos]

theorem aidx {α} [Inhabited α] {n : Usize} (a : Array α n) (i : Usize) (h : i.val < n.val) :
    a.index_usize i ⦃ x => x = a.val[i.val]! ⦄ := by
  rw [Keccak.index_ok a i h]; simp

theorem vidx {α} [Inhabited α] (a : alloc.vec.Vec α) (i : Usize) (h : i.val < a.val.length) :
    a.index_usize i ⦃ x => x = a.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩; rw [hx, getElem!_pos]

theorem set_get {α} [Inhabited α] (a : List α) (i : ℕ) (x : α) (h : i < a.length) (k : ℕ) :
    (a.set i x)[k]! = if k = i then x else a[k]! := by
  split_ifs with e
  · subst e; simp [h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]

theorem supd (a : Slice Dg) (i : Usize) (x : Dg) (h : i.val < a.val.length) :
    a.update i x ⦃ r => r.val.length = a.val.length ∧
      treeV r.val = Function.update (treeV a.val) i.val (digestV x) ⦄ := by
  step as ⟨r, hr⟩
  subst hr
  refine ⟨by simp, funext fun k => ?_⟩
  simp only [treeV, Slice.set_val_eq, set_get _ _ _ h, Function.update_apply]
  split <;> rfl

@[step] theorem at_spec (tag : U64) (i : Usize) :
    merkle.at tag i ⦃ r => r.bv = tag.bv + BitVec.ofNat 64 i.val ⦄ := by
  unfold merkle.at
  simp only [lift, bind_tc_ok, WP.spec_ok, core.num.U64.wrapping_add, UScalar.wrapping_add_bv_eq]
  congr 1
  apply BitVec.eq_of_toNat_eq
  exact (UScalar.cast_val_eq ..).trans (BitVec.toNat_ofNat ..).symm

@[step] theorem node_spec (tag : U64) (i : Usize) (a b : Dg) :
    merkle.node tag i a b ⦃ d => digestV d = nodeF tag i.val (digestV a) (digestV b) ⦄ := by
  unfold merkle.node
  step as ⟨w, hw⟩
  simp only [lift, bind_tc_ok]
  step as ⟨d, hd⟩
  rw [hd, hw, nodeF, Hash.node, ofFn_digestV, ofFn_digestV]
  simp

/-! ## Building -/

@[step] theorem gather_spec (t : Slice Dg) (c w : Usize) (hc : c.val + 6 < t.val.length)
    (hw : w.val < num(digestWords)) :
    merkle.gather t c w ⦃ r => ∀ l < 4, r.val[l]! = (t.val[c.val + 2 * l]!).val[w.val]! ⦄ := by
  unfold merkle.gather
  have := t.property
  step with sidx as ⟨a, ha⟩
  step with aidx as ⟨x, hx⟩
  iterate 3
    step as ⟨j, hj⟩
    step with sidx as ⟨a, ha⟩
    step with aidx as ⟨x, hx⟩
    rw [hj] at ha
  intro l hl
  subst_vars
  rw [Array.make_val]
  interval_cases l <;> rfl

theorem node4_loop_spec (t : Slice Dg) (c : Usize) (m : Array (Array U64 4#usize) num(2 * digestWords)#usize)
    (hc : c.val + 7 < t.val.length) :
    merkle.node4_loop t c m 0#usize ⦃ r => ∀ l < 4, laneV r.val l =
      List.ofFn (treeV t.val (c.val + 2 * l)) ++ List.ofFn (treeV t.val (c.val + 2 * l + 1)) ⦄ := by
  unfold merkle.node4_loop
  have := t.property
  apply loop.spec_decr_nat (fun (p : Array (Array U64 4#usize) num(2 * digestWords)#usize × Usize) => num(digestWords) - p.2.val)
    (fun p => p.2.val ≤ num(digestWords) ∧ ∀ l < 4, ∀ k < p.2.val, (p.1.val[k]!).val[l]! = (t.val[c.val + 2 * l]!).val[k]! ∧
      (p.1.val[num(digestWords) + k]!).val[l]! = (t.val[c.val + 2 * l + 1]!).val[k]!)
  · rintro ⟨a, w⟩ ⟨h1, h2⟩
    dsimp only at h1 h2 ⊢
    unfold merkle.node4_loop.body params.HW
    split
    · have hw : w.val < num(digestWords) := by scalar_tac
      step as ⟨g, hg⟩
      step as ⟨a1, ha1⟩
      step as ⟨d, hd⟩
      step as ⟨g', hg'⟩
      step as ⟨v, hv⟩
      step as ⟨a2, ha2⟩
      step as ⟨j, hj⟩
      refine ⟨by omega, fun l hl k hk => ?_, by omega⟩
      have q (x) : a2.val[x]! = if x = v.val then g' else if x = w.val then g else a.val[x]! := by
        rw [ha2, Keccak.get_set _ _ _ (by simp; omega), ha1, Keccak.get_set _ _ _ (by simp; omega)]
      rw [q, q, if_neg (by omega)]
      by_cases e : k = w.val
      · rw [if_pos e, if_pos (by omega), hg l hl, hg' l hl, hd, e, Nat.add_right_comm]
        exact ⟨rfl, rfl⟩
      · rw [if_neg e, if_neg (by omega), if_neg (by omega)]
        exact h2 l hl k (by omega)
    · have e : w.val = num(digestWords) := by scalar_tac
      simp only [WP.spec_ok]
      intro l hl
      apply List.ext_getElem (by simp [laneV])
      intro k k1 k2
      have hk : k < a.val.length := by simpa [laneV] using k1
      have hk' : k < num(2 * digestWords) := by simpa using hk
      simp only [laneV, List.getElem_map, ← getElem!_pos a.val k hk, List.getElem_append, List.length_ofFn,
        List.getElem_ofFn, treeV, digestV]
      split
      · rw [(h2 l hl k (by omega)).1]
      · rw [← (h2 l hl (k - num(digestWords)) (by omega)).2, show num(digestWords) + (k - num(digestWords)) = k by omega]
  · simp

@[step] theorem node4_spec (tag : U64) (t : Slice Dg) (i : Usize)
    (hi : 2 * i.val + 7 < t.val.length) :
    merkle.node4 tag t i ⦃ d => ∀ l < 4, digestV d.val[l]! =
      nodeF tag (i.val + l) (treeV t.val (2 * (i.val + l))) (treeV t.val (2 * (i.val + l) + 1)) ⦄ := by
  unfold merkle.node4
  have := t.property
  step as ⟨c, hc⟩
  step with node4_loop_spec t c _ (by omega) as ⟨m, hm⟩
  step as ⟨w0, e0⟩
  step as ⟨i1, f1⟩
  step as ⟨w1, e1⟩
  step as ⟨i2, f2⟩
  step as ⟨w2, e2⟩
  step as ⟨i3, f3⟩
  step as ⟨w3, e3⟩
  simp only [lift, bind_tc_ok]
  step as ⟨r, hr⟩
  rename_i l hl
  rw [hr l hl, nodeF, Hash.node]
  congr 1
  · rw [Array.make_val]
    interval_cases l
    exacts [e0, f1 ▸ e1, f2 ▸ e2, f3 ▸ e3]
  · have a1 : c.val + 2 * l = 2 * (i.val + l) := by omega
    rw [Array.val_to_slice, hm l hl, a1]

theorem build_loop_spec (tag : U64) (t : Slice Dg) (n : ℕ) (i : Usize) (hn : t.val.length = 2 * n)
    (h4 : 4 ∣ n) (hp : 0 < n) (hi : i.val = n) :
    merkle.build_loop tag t i ⦃ r => r.val.length = 2 * n ∧
      (∀ k, n ≤ k → treeV r.val k = treeV t.val k) ∧ ∀ k, 4 ≤ k → k < n →
        treeV r.val k = nodeF tag k (treeV r.val (2 * k)) (treeV r.val (2 * k + 1)) ⦄ := by
  unfold merkle.build_loop
  apply loop.spec_decr_nat (fun (p : Slice Dg × Usize) => p.2.val)
    (fun p => p.1.val.length = 2 * n ∧ 4 ∣ p.2.val ∧ 4 ≤ p.2.val ∧ p.2.val ≤ n ∧
      (∀ k, n ≤ k → treeV p.1.val k = treeV t.val k) ∧ ∀ k, p.2.val ≤ k → k < n →
        treeV p.1.val k = nodeF tag k (treeV p.1.val (2 * k)) (treeV p.1.val (2 * k + 1)))
  · rintro ⟨u, j⟩ ⟨a1, a2, a3, a4, a5, a6⟩
    dsimp only at a1 a2 a3 a4 a5 a6 ⊢
    have := u.property
    unfold merkle.build_loop.body
    split
    · have hj : 4 < j.val := by scalar_tac
      step as ⟨j0, e0⟩
      step as ⟨d, hd⟩
      step with aidx as ⟨d0, f0⟩
      step with supd as ⟨u0, l0, g0⟩
      step with aidx as ⟨d1, f1⟩
      step as ⟨j1, e1⟩
      step with supd as ⟨u1, l1, g1⟩
      step with aidx as ⟨d2, f2⟩
      step as ⟨j2, e2⟩
      step with supd as ⟨u2, l2, g2⟩
      step with aidx as ⟨d3, f3⟩
      step as ⟨j3, e3⟩
      step with supd as ⟨u3, l3, g3⟩
      have key : ∀ k, j.val ≤ k → treeV u3.val k = treeV u.val k := fun k hk => by
        rw [g3, g2, g1, g0]
        iterate 4 rw [Function.update_of_ne (by omega)]
      refine ⟨by omega, by omega, by omega, by omega, fun k hk => ?_, fun k h1 h2 => ?_, by omega⟩
      · rw [key k (by omega), a5 k hk]
      · rw [key (2 * k) (by omega), key (2 * k + 1) (by omega)]
        by_cases hk : j.val ≤ k
        · rw [key k hk, a6 k hk h2]
        · obtain ⟨l, rfl⟩ : ∃ l, k = j0.val + l := ⟨k - j0.val, by omega⟩
          have hl : l < 4 := by omega
          rw [← hd l hl, g3, g2, g1, g0, e1, e2, e3, f0, f1, f2, f3]
          interval_cases l <;> simp
    · have hj : j.val = 4 := by scalar_tac
      simp only [WP.spec_ok]
      exact ⟨a1, a5, hj ▸ a6⟩
  · dsimp only
    exact ⟨hn, hi ▸ h4, by omega, hi.le, fun _ _ => rfl, fun k h1 h2 => by omega⟩

/-- `build` keeps the leaves and fills in the tree above them. -/
@[step] theorem build_spec (tag : U64) (t : Slice Dg) (logN : ℕ) (h2 : 2 ≤ logN)
    (hn : t.val.length = 2 * 2 ^ logN) :
    merkle.build tag t ⦃ r => r.val.length = t.val.length ∧
      IsTree (nodeF tag) logN (fun x => treeV t.val (2 ^ logN + x)) (treeV r.val) ⦄ := by
  have h4 : 4 ∣ 2 ^ logN := Nat.pow_dvd_pow 2 h2
  have h4' : 4 ≤ 2 ^ logN := Nat.le_of_dvd (by positivity) h4
  unfold merkle.build
  step as ⟨i, hi⟩
  step with build_loop_spec (n := 2 ^ logN) as ⟨u, a1, a2, a3⟩
  step with sidx as ⟨x6, e6⟩
  step with sidx as ⟨x7, e7⟩
  step as ⟨d3, f3⟩
  step with supd as ⟨u3, l3, g3⟩
  step with sidx as ⟨x4, e4⟩
  step with sidx as ⟨x5, e5⟩
  step as ⟨d2, f2⟩
  step with supd as ⟨u2, l2, g2⟩
  step with sidx as ⟨x2, e2⟩
  step with sidx as ⟨x3, e3⟩
  step as ⟨d1, f1⟩
  step with supd as ⟨u1, l1, g1⟩
  subst e6 e7 e4 e5 e2 e3
  change _ = nodeF tag 3 (treeV u.val 6) (treeV u.val 7) at f3
  change _ = nodeF tag 2 (treeV u3.val 4) (treeV u3.val 5) at f2
  change _ = nodeF tag 1 (treeV u2.val 2) (treeV u2.val 3) at f1
  change _ = Function.update _ 3 _ at g3
  change _ = Function.update _ 2 _ at g2
  change _ = Function.update _ 1 _ at g1
  have key : ∀ k, 4 ≤ k → treeV u1.val k = treeV u.val k := fun k hk => by
    rw [g1, g2, g3]
    iterate 3 rw [Function.update_of_ne (by omega)]
  refine ⟨by omega, fun x _ => by rw [key _ (by omega), a2 _ (by omega)], fun k h1 h2 => ?_⟩
  by_cases hk : 4 ≤ k
  · rw [key k hk, key _ (by omega), key _ (by omega), a3 k hk h2]
  · have : k < 4 := by omega
    interval_cases k <;> simp [g1, f1, g2, f2, g3, f3]

/-! ## Opening -/

/-- The first two entries are the children of one node. -/
def Paired (i : ℕ) (r : List ℕ) : Prop := i % 2 = 0 ∧ r.head? = some (i + 1)

theorem openLevel_lone {i : ℕ} {r : List ℕ} (h : ¬Paired i r) :
    openLevel (i :: r) = (sibling i :: (openLevel r).1, i / 2 :: (openLevel r).2) := by
  cases r with
  | nil => rfl
  | cons j r => rw [openLevel, if_neg (by simpa [Paired] using h)]

theorem openLevel_paired {i : ℕ} {r : List ℕ} (h : Paired i r) :
    openLevel (i :: r) = ((openLevel r.tail).1, i / 2 :: (openLevel r.tail).2) := by
  cases r with
  | nil => simp [Paired] at h
  | cons j r => rw [openLevel, if_pos (by simpa [Paired] using h)]; rfl

theorem drop_map_cons {α β} [Inhabited α] (f : α → β) (l : List α) (k : ℕ) (h : k < l.length) :
    (l.map f).drop k = f l[k]! :: (l.map f).drop (k + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h), List.getElem_map, getElem!_pos]

@[step] theorem push_digest_spec (out : alloc.vec.Vec U64) (d : Dg)
    (h : out.val.length + num(digestWords) ≤ Usize.max) :
    merkle.push_digest out d ⦃ r => r.val = out.val ++ d.val ⦄ := by
  unfold merkle.push_digest
  simp only [lift, bind_tc_ok, alloc.vec.Vec.extend_from_slice]
  obtain ⟨s', e, rfl⟩ := WP.spec_imp_exists
    (Slice.clone_spec (clone := core.clone.CloneU64.clone) (s := d.to_slice) (fun _ _ => rfl))
  rw [dif_pos (by simpa using h)]
  split <;> rename_i hm <;> rw [e] at hm <;> simp_all
  rw [← hm, Array.val_to_slice]

@[step] theorem sibling_spec (i : Usize) (h : i.val < Usize.max) :
    merkle.sibling i ⦃ r => r.val = sibling i.val ⦄ := by
  unfold merkle.sibling sibling
  step as ⟨m, hm⟩
  split
  · have : i.val % 2 = 0 := by scalar_tac
    step as ⟨r, hr⟩
    rw [if_pos this, hr]
  · have : ¬i.val % 2 = 0 := by scalar_tac
    step as ⟨r, hr⟩
    rw [if_neg this, hr]

@[step] theorem paired_ids_spec (cur : alloc.vec.Vec Usize) (k : Usize) (hk : k.val < cur.val.length)
    (hb : (cur.val[k.val]!).val < Usize.max) :
    merkle.paired_ids cur k ⦃ b =>
      (b = true ↔ Paired (cur.val[k.val]!).val ((idsV cur.val).drop (k.val + 1))) ⦄ := by
  unfold merkle.paired_ids Paired
  have := cur.property
  step with vidx as ⟨i, hi⟩
  rw [← hi] at hb ⊢
  step as ⟨m, hm⟩
  split
  · have : i.val % 2 = 0 := by scalar_tac
    step as ⟨k1, hk1⟩
    split
    · have : k1.val < cur.val.length := by scalar_tac
      step with vidx as ⟨j, hj⟩
      step as ⟨i1, hi1⟩
      rw [idsV, ← hk1, drop_map_cons _ _ _ this, ← hj, ← hi1]
      simp [‹i.val % 2 = 0›, UScalar.eq_equiv]
    · have : cur.val.length ≤ k.val + 1 := by scalar_tac
      rw [List.drop_of_length_le (by simpa [idsV] using this)]
      simp
  · have : ¬i.val % 2 = 0 := by scalar_tac
    simp [this]

/-- The words of the nodes `ids` of `t`. -/
def nodeWords (t : ℕ → Digest) (ids : List ℕ) : List Word := (ids.map t).flatMap List.ofFn

theorem mem_get {α} [Inhabited α] {l : List α} {k : ℕ} (h : k < l.length) : l[k]! ∈ l := by
  rw [getElem!_pos l k h]; exact List.getElem_mem h

@[step] theorem open_level_spec (t : Slice Dg) (cur : alloc.vec.Vec Usize) (out : alloc.vec.Vec U64)
    (he : t.val.length % 2 = 0) (hb : ∀ i ∈ cur.val, i.val < t.val.length)
    (ho : out.val.length + num(digestWords) * cur.val.length ≤ Usize.max) :
    merkle.open_level t cur out ⦃ next out' => idsV next.val = (openLevel (idsV cur.val)).2 ∧
      wordsV out'.val = wordsV out.val ++ nodeWords (treeV t.val) (openLevel (idsV cur.val)).1 ⦄ := by
  unfold merkle.open_level merkle.open_level_loop
  apply loop.spec_decr_nat
    (fun (p : alloc.vec.Vec U64 × alloc.vec.Vec Usize × Usize) => cur.val.length - p.2.2.val)
    (fun p => p.2.2.val ≤ cur.val.length ∧ p.2.1.val.length ≤ p.2.2.val ∧
      p.1.val.length ≤ out.val.length + num(digestWords) * p.2.2.val ∧
      idsV p.2.1.val ++ (openLevel ((idsV cur.val).drop p.2.2.val)).2 = (openLevel (idsV cur.val)).2 ∧
      wordsV p.1.val ++ nodeWords (treeV t.val) (openLevel ((idsV cur.val).drop p.2.2.val)).1 =
        wordsV out.val ++ nodeWords (treeV t.val) (openLevel (idsV cur.val)).1)
  · rintro ⟨o, nx, k⟩ ⟨a1, a2, a3, a4, a5⟩
    dsimp only at a1 a2 a3 a4 a5 ⊢
    have := cur.property
    have := t.property
    unfold merkle.open_level_loop.body
    dsimp only
    split
    · have hk : k.val < cur.val.length := by scalar_tac
      have hi := hb _ (mem_get hk)
      step with vidx as ⟨i, ei⟩
      step as ⟨b, eb⟩
      have ed : (idsV cur.val).drop k.val = i.val :: (idsV cur.val).drop (k.val + 1) := by
        rw [ei]; exact drop_map_cons _ _ _ hk
      rw [← ei] at eb hi
      rw [ed] at a4 a5
      split
      · have hp := eb.1 ‹_›
        have : k.val + 1 < cur.val.length := by
          by_contra hc
          have := hp.2
          rw [List.drop_of_length_le (by simp [idsV]; omega)] at this
          simp at this
        rw [openLevel_paired hp, List.tail_drop] at a4 a5
        step as ⟨k2, e2⟩
        step as ⟨h, eh⟩
        step as ⟨n1, en⟩
        refine ⟨by omega, by simp [en]; omega, by omega, ?_, by rw [e2]; exact a5, by omega⟩
        rw [← a4, e2, en]; simp [idsV, eh]
      · have hp : ¬_ := fun h => ‹¬b = true› (eb.2 h)
        rw [openLevel_lone hp] at a4 a5
        step as ⟨s, es⟩
        have : s.val < t.val.length := by rw [es, sibling]; split <;> omega
        step with sidx as ⟨d, ed⟩
        step as ⟨o1, eo⟩
        step as ⟨k2, e2⟩
        step as ⟨h, eh⟩
        step as ⟨n1, en⟩
        refine ⟨by omega, by simp [en]; omega, by simp [eo]; omega, ?_, ?_, by omega⟩
        · rw [← a4, e2, en]; simp [idsV, eh]
        · rw [← a5, e2, eo, nodeWords, nodeWords, List.map_cons, List.flatMap_cons, ← es, treeV,
            ← ed, ofFn_digestV]
          simp [wordsV]
    · have : k.val = cur.val.length := by scalar_tac
      rw [List.drop_of_length_le (by simp [idsV, this])] at a4 a5
      simp only [WP.spec_ok]
      exact ⟨by simpa [openLevel] using a4, by simpa [openLevel, nodeWords] using a5⟩
  · exact ⟨by simp, by simp, by simp, by simp [idsV], by simp⟩

theorem shl_spec (logn : U32) (h : logn.val < 31) :
    (1#usize <<< logn : Result Usize) ⦃ n => n.val = 2 ^ logn.val ⦄ := by
  have hb : 32 ≤ System.Platform.numBits := by cases System.Platform.numBits_eq <;> omega
  step as ⟨n, hn⟩
  rw [hn, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt]
  rw [Usize.size, Usize.numBits_eq]
  exact Nat.pow_lt_pow_right (by omega) (by omega)

theorem two_pow_le {k : ℕ} (h : k < 31) : 2 * 2 ^ k ≤ Usize.max := by
  have := usize_big
  have : 2 ^ k ≤ 2 ^ 30 := Nat.pow_le_pow_right (by omega) (by omega)
  omega

@[step] theorem heap_ids_spec (logn : U32) (pos : Slice Usize) (h : logn.val < 31)
    (hb : ∀ x ∈ pos.val, x.val < 2 ^ logn.val) :
    merkle.heap_ids logn pos ⦃ r => idsV r.val = (idsV pos.val).map (2 ^ logn.val + ·) ⦄ := by
  unfold merkle.heap_ids merkle.heap_ids_loop
  step with shl_spec as ⟨n, hn⟩
  apply loop.spec_decr_nat (fun (p : alloc.vec.Vec Usize × Usize) => pos.val.length - p.2.val)
    (fun p => p.2.val ≤ pos.val.length ∧
      idsV p.1.val = ((idsV pos.val).map (2 ^ logn.val + ·)).take p.2.val)
  · rintro ⟨c, k⟩ ⟨a1, a2⟩
    dsimp only at a1 a2 ⊢
    have := pos.property
    have := two_pow_le h
    have hl : c.val.length = k.val := by simpa [idsV, a1] using congrArg List.length a2
    unfold merkle.heap_ids_loop.body
    dsimp only
    split
    · have hk : k.val < pos.val.length := by scalar_tac
      step as ⟨x, ex⟩
      have := hb x (ex ▸ List.getElem_mem hk)
      step as ⟨i, ei⟩
      step as ⟨c1, ec⟩
      step as ⟨k1, ek⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ek, List.take_succ_eq_append_getElem (by simpa [idsV] using hk), ← a2, ec]
      simp [idsV, ei, hn, ex]
    · have : k.val = pos.val.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [a2, List.take_of_length_le (by simp [idsV, this])]
  · exact ⟨by simp, by simp [idsV]⟩

/-- `open` appends the words of the siblings. -/
@[step] theorem open_spec (t : Slice Dg) (logn : U32) (pos : Slice Usize) (out : alloc.vec.Vec U64)
    (h : logn.val < 31) (ht : t.val.length = 2 * 2 ^ logn.val)
    (hb : ∀ x ∈ pos.val, x.val < 2 ^ logn.val)
    (ho : out.val.length + num(digestWords) * (pos.val.length * logn.val) ≤ Usize.max) :
    merkle.open t logn pos out ⦃ r => wordsV r.val =
      wordsV out.val ++ (siblings logn.val (treeV t.val) (idsV pos.val)).flatMap List.ofFn ⦄ := by
  unfold merkle.open merkle.open_loop
  step as ⟨c0, e0⟩
  apply loop.spec_decr_nat
    (fun (p : alloc.vec.Vec U64 × alloc.vec.Vec Usize × U32) => logn.val - p.2.2.val)
    (fun p => p.2.2.val ≤ logn.val ∧ p.2.1.val.length ≤ pos.val.length ∧
      (∀ i ∈ idsV p.2.1.val, i < t.val.length) ∧
      p.1.val.length ≤ out.val.length + num(digestWords) * (pos.val.length * p.2.2.val) ∧
      wordsV p.1.val ++ nodeWords (treeV t.val) (openFrom (logn.val - p.2.2.val) (idsV p.2.1.val)) =
        wordsV out.val ++ nodeWords (treeV t.val) (openFrom logn.val (idsV c0.val)))
  · rintro ⟨o, c, j⟩ ⟨a1, a2, a3, a4, a5⟩
    dsimp only at a1 a2 a3 a4 a5 ⊢
    unfold merkle.open_loop.body
    split
    · have hj : j.val < logn.val := by scalar_tac
      have hm : pos.val.length * (j.val + 1) ≤ pos.val.length * logn.val := Nat.mul_le_mul_left _ hj
      rw [Nat.mul_succ] at hm
      have h3 : ∀ i ∈ c.val, i.val < t.val.length := fun i hi => a3 _ (List.mem_map_of_mem hi)
      step as ⟨c1, o1, ec, eo⟩
      step as ⟨j1, ej⟩
      have hl := length_openLevel (idsV c.val)
      have l1 := congrArg List.length ec
      have l2 := congrArg List.length eo
      rw [List.length_append, nodeWords, Fips202.length_flatMap_const _ num(digestWords) (by simp)] at l2
      simp only [idsV, wordsV, List.length_map] at hl l1 l2
      refine ⟨by omega, by omega, fun i hi => ?_, by rw [ej, Nat.mul_succ]; omega, ?_, by omega⟩
      · obtain ⟨a, ha, rfl⟩ := mem_openLevel_snd.1 (ec ▸ hi)
        have := a3 a ha
        omega
      · rw [← a5, show logn.val - j.val = logn.val - j1.val + 1 by omega, openFrom, eo, ec]
        simp [nodeWords]
    · have : j.val = logn.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [this, Nat.sub_self, e0] at a5
      simpa [openFrom, nodeWords, siblings] using a5
  · have l1 := congrArg List.length e0
    simp only [idsV, List.length_map] at l1
    refine ⟨by simp, l1.le, fun i hi => ?_, by simp, by simp⟩
    rw [e0, idsV, List.map_map] at hi
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
    have := hb x hx
    simp only [Function.comp]
    omega

/-! ## Checking -/

theorem rootLevel_lone {D : Type} (f : ℕ → D → D → D) {x : ℕ × D} {r : List (ℕ × D)}
    (h : ¬Paired x.1 (r.map (·.1))) (c : D) (s : List D) :
    rootLevel (m := Id) f (x :: r) (c :: s) = (rootLevel (m := Id) f r s).map
      fun o => ((x.1 / 2, parent (m := Id) f x.1 x.2 c) :: o.1, o.2) := by
  cases r with
  | nil => rfl
  | cons y r => rw [rootLevel, if_neg (by simpa [Paired] using h)]; rfl

theorem rootLevel_short {D : Type} (f : ℕ → D → D → D) {x : ℕ × D} {r : List (ℕ × D)}
    (h : ¬Paired x.1 (r.map (·.1))) : rootLevel (m := Id) f (x :: r) [] = none := by
  cases r with
  | nil => rfl
  | cons y r => simp only [rootLevel]; rw [if_neg (by simpa [Paired] using h)]; rfl

theorem rootLevel_paired {D : Type} (f : ℕ → D → D → D) {x y : ℕ × D} {r : List (ℕ × D)}
    (h : Paired x.1 ((y :: r).map (·.1))) (s : List D) :
    rootLevel (m := Id) f (x :: y :: r) s = (rootLevel (m := Id) f r s).map
      fun o => ((x.1 / 2, f (x.1 / 2) x.2 y.2) :: o.1, o.2) := by
  rw [rootLevel.eq_def]; dsimp only; rw [if_pos (by simpa [Paired] using h)]; rfl

/-- The digest at word `p`. -/
def digestAt (w : List Word) (p : ℕ) : Digest := fun i => w.getD (p + i) 0

theorem digests_drop (w : List Word) (p : ℕ) (h : p + num(digestWords) ≤ w.length) :
    Hash.digests (w.drop p) = digestAt w p :: Hash.digests (w.drop (p + num(digestWords))) := by
  rw [← Hash.digests_cons]
  congr 1
  rw [← List.drop_drop, ← List.take_append_drop num(digestWords) (w.drop p), List.drop_left' (by simp; omega)]
  congr 1
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  rw [List.getElem_ofFn, List.getElem_take, List.getElem_drop, digestAt, Fips202.getD_of_lt]

theorem digests_short {w : List Word} (h : w.length < num(digestWords)) : Hash.digests w = [] :=
  List.eq_nil_of_length_eq_zero (by rw [Hash.length_digests]; omega)

@[step] theorem paired_spec (cur : alloc.vec.Vec (Usize × Dg)) (k : Usize)
    (hk : k.val < cur.val.length) (hb : (cur.val[k.val]!).1.val < Usize.max) :
    merkle.paired cur k ⦃ b => (b = true ↔
      Paired (cur.val[k.val]!).1.val (((nodesV cur.val).drop (k.val + 1)).map (·.1))) ⦄ := by
  unfold merkle.paired Paired
  have := cur.property
  step with vidx as ⟨i, a, hi⟩
  rw [← hi] at hb ⊢
  dsimp only at hb ⊢
  step as ⟨m, hm⟩
  split
  · have : i.val % 2 = 0 := by scalar_tac
    step as ⟨k1, hk1⟩
    split
    · have : k1.val < cur.val.length := by scalar_tac
      step with vidx as ⟨j, b, hj⟩
      step as ⟨i1, hi1⟩
      rw [nodesV, ← hk1, drop_map_cons _ _ _ this, ← hj, ← hi1]
      simp [‹i.val % 2 = 0›, UScalar.eq_equiv]
    · have : cur.val.length ≤ k.val + 1 := by scalar_tac
      rw [List.drop_of_length_le (by simpa [nodesV] using this)]
      simp
  · have : ¬i.val % 2 = 0 := by scalar_tac
    simp [this]

theorem getD_wordsV (l : List U64) (i : ℕ) : (wordsV l).getD i 0 = (l[i]!).bv := by
  by_cases h : i < l.length
  · rw [Fips202.getD_of_lt _ (by simpa [wordsV] using h), getElem!_pos l i h]; simp [wordsV]
  · rw [Fips202.getD_of_ge _ (by simpa [wordsV] using h), getElem!_neg l i h]; rfl

@[step] theorem parent_spec (tag : U64) (i : Usize) (a : Dg) (sibs : Slice U64) (p : Usize)
    (h : p.val + num(digestWords) ≤ sibs.val.length) :
    merkle.parent tag i a sibs p ⦃ d => digestV d =
      parent (m := Id) (nodeF tag) i.val (digestV a) (digestAt (wordsV sibs.val) p.val) ⦄ := by
  unfold merkle.parent parent params.HW
  have := sibs.property
  step as ⟨q, hq⟩
  step as ⟨s, hs, hn⟩
  step with digest_at_get s (by scalar_tac) as ⟨x, hx⟩
  have hd : digestV x = digestAt (wordsV sibs.val) p.val := by
    funext k
    have := k.2
    rw [digestV, digestAt, getD_wordsV, hx, hs, hq]
    simp [List.slice, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt this]
  step as ⟨m, hm⟩
  split
  · have : i.val % 2 = 0 := by scalar_tac
    step as ⟨j, hj⟩
    step as ⟨d, e⟩
    rw [if_pos this, e, hd, hj]
  · have : ¬i.val % 2 = 0 := by scalar_tac
    step as ⟨j, hj⟩
    step as ⟨d, e⟩
    rw [if_neg this, e, hd, hj]

/-- What is left of the siblings after `p` words. -/
abbrev rest (sibs : Slice U64) (p : ℕ) : List Digest := Hash.digests ((wordsV sibs.val).drop p)

@[step] theorem root_level_spec (tag : U64) (cur : alloc.vec.Vec (Usize × Dg)) (sibs : Slice U64)
    (p : Usize) (hb : ∀ e ∈ cur.val, e.1.val < Usize.max) (hp : p.val ≤ sibs.val.length)
    (h6 : p.val % num(digestWords) = 0) :
    merkle.root_level tag cur sibs p ⦃ o =>
      rootLevel (m := Id) (nodeF tag) (nodesV cur.val) (rest sibs p.val) =
        o.map (fun o => (nodesV o.1.val, rest sibs o.2.val)) ∧
      ∀ r ∈ o, (∀ e ∈ r.1.val, e.1.val < Usize.max) ∧ r.2.val ≤ sibs.val.length ∧ r.2.val % num(digestWords) = 0 ⦄ := by
  unfold merkle.root_level
  have loop : merkle.root_level_loop tag cur sibs p (alloc.vec.Vec.new _) true 0#usize ⦃ q nx ok =>
      (∀ e ∈ nx.val, e.1.val < Usize.max) ∧ q.val ≤ sibs.val.length ∧ q.val % num(digestWords) = 0 ∧
      rootLevel (m := Id) (nodeF tag) (nodesV cur.val) (rest sibs p.val) =
        if ok then some (nodesV nx.val, rest sibs q.val) else none ⦄ := by
    unfold merkle.root_level_loop
    apply loop.spec_decr_nat
      (fun (s : Usize × alloc.vec.Vec (Usize × Dg) × Bool × Usize) => cur.val.length - s.2.2.2.val)
      (fun s => s.2.2.2.val ≤ cur.val.length ∧ s.2.1.val.length ≤ s.2.2.2.val ∧
        (∀ e ∈ s.2.1.val, e.1.val < Usize.max) ∧ s.1.val ≤ sibs.val.length ∧ s.1.val % num(digestWords) = 0 ∧
        (s.2.2.1 = false → s.2.2.2.val = cur.val.length) ∧
        rootLevel (m := Id) (nodeF tag) (nodesV cur.val) (rest sibs p.val) =
          if s.2.2.1 then Option.map (fun o => (nodesV s.2.1.val ++ o.1, o.2))
            (rootLevel (m := Id) (nodeF tag) ((nodesV cur.val).drop s.2.2.2.val) (rest sibs s.1.val))
          else none)
    · rintro ⟨q, nx, ok, k⟩ ⟨a1, a2, a3, a4, a5, a6, a7⟩
      dsimp only at a1 a2 a3 a4 a5 a6 a7 ⊢
      have := cur.property
      have := sibs.property
      have hw : (wordsV sibs.val).length = sibs.val.length := by simp [wordsV]
      unfold merkle.root_level_loop.body params.HW
      dsimp only
      split
      · have hk : k.val < cur.val.length := by scalar_tac
        obtain rfl : ok = true := by cases ok; exacts [by have := a6 rfl; omega, rfl]
        have hi := hb _ (mem_get hk)
        step with vidx as ⟨i, a, ei⟩
        step as ⟨b, eb⟩
        have ed : (nodesV cur.val).drop k.val =
            (i.val, digestV a) :: (nodesV cur.val).drop (k.val + 1) := by
          rw [nodesV, drop_map_cons _ _ _ hk, ← ei]
        rw [← ei] at eb hi
        dsimp only at eb hi
        rw [ed, if_pos rfl] at a7
        have hn : ∀ (j : Usize) (d : Dg), j.val = i.val / 2 →
            ∀ e ∈ nx.val ++ [(j, d)], e.1.val < Usize.max := by
          intro j d hj e he
          rcases List.mem_append.1 he with he | he
          · exact a3 e he
          · obtain rfl := List.mem_singleton.1 he
            dsimp only; omega
        split
        · have hp := eb.1 ‹_›
          have hk1 : k.val + 1 < cur.val.length := by
            by_contra hc
            have := hp.2
            rw [List.drop_of_length_le (by simp [nodesV]; omega)] at this
            simp at this
          step as ⟨j, ej⟩
          step as ⟨k1, e1⟩
          step with vidx as ⟨i', a', ei'⟩
          have ed' : (nodesV cur.val).drop (k.val + 1) =
              (i'.val, digestV a') :: (nodesV cur.val).drop (k.val + 2) := by
            rw [nodesV, drop_map_cons _ _ _ hk1, ← e1, ← ei', e1]
          rw [ed'] at hp a7
          rw [rootLevel_paired (x := (i.val, digestV a)) _ hp] at a7
          step as ⟨d, ed⟩
          step as ⟨n1, en⟩
          step as ⟨k2, e2⟩
          refine ⟨by omega, by simp [en]; omega, en ▸ hn _ _ ej, a4, a5, by simp, ?_, by omega⟩
          rw [a7, e2, en, Option.map_map]
          congr 1
          funext o
          simp [nodesV, ed, ej]
        · have hp : ¬_ := fun h => ‹¬b = true› (eb.2 h)
          step as ⟨m, em⟩
          split
          · have h6 : q.val + num(digestWords) ≤ sibs.val.length := by scalar_tac
            rw [show rest sibs q.val = _ from digests_drop _ _ (by omega),
              rootLevel_lone (x := (i.val, digestV a)) _ hp] at a7
            step as ⟨j, ej⟩
            step as ⟨d, ed⟩
            step as ⟨n1, en⟩
            step as ⟨q1, eq⟩
            step as ⟨k1, e1⟩
            refine ⟨by omega, by simp [en]; omega, en ▸ hn _ _ ej, by omega, by omega, by simp, ?_,
              by omega⟩
            rw [a7, e1, en, eq, Option.map_map]
            congr 1
            funext o
            simp [nodesV, ed, ej]
          · have h6 : sibs.val.length < q.val + num(digestWords) := by scalar_tac
            rw [show rest sibs q.val = _ from digests_short (by rw [List.length_drop]; omega),
              rootLevel_short (x := (i.val, digestV a)) _ hp] at a7
            simp only [WP.spec_ok]
            exact ⟨by simp, by simp; omega, a3, a4, a5, by simp, a7, by simp; omega⟩
      · have : k.val = cur.val.length := by scalar_tac
        rw [List.drop_of_length_le (by simp [nodesV, this])] at a7
        simp only [WP.spec_ok]
        refine ⟨a3, a4, a5, ?_⟩
        rw [a7]
        cases ok
        · rfl
        · exact congrArg (fun l => some (l, _)) (List.append_nil _)
    · refine ⟨by simp, by simp, by simp, hp, h6, by simp, ?_⟩
      simp [nodesV]
  step with loop as ⟨q, nx, ok, a1, a2, a3, a4⟩
  cases ok
  · simpa using a4
  · simp only [if_true, WP.spec_ok] at a4 ⊢
    exact ⟨a4, by rintro _ ⟨⟩; exact ⟨a1, a2, a3⟩⟩

@[step] theorem heap_leaves_spec (logn : U32) (pos : Slice Usize) (leaves : Slice Dg)
    (h : logn.val < 31) (hb : ∀ x ∈ pos.val, x.val < 2 ^ logn.val)
    (hl : leaves.val.length = pos.val.length) :
    merkle.heap_leaves logn pos leaves ⦃ r => nodesV r.val =
      (nodesV (pos.val.zip leaves.val)).map fun p => (2 ^ logn.val + p.1, p.2) ⦄ := by
  unfold merkle.heap_leaves merkle.heap_leaves_loop
  step with shl_spec as ⟨n, hn⟩
  apply loop.spec_decr_nat
    (fun (p : alloc.vec.Vec (Usize × Dg) × Usize) => pos.val.length - p.2.val)
    (fun p => p.2.val ≤ pos.val.length ∧ nodesV p.1.val =
      ((nodesV (pos.val.zip leaves.val)).map fun p => (2 ^ logn.val + p.1, p.2)).take p.2.val)
  · rintro ⟨c, k⟩ ⟨a1, a2⟩
    dsimp only at a1 a2 ⊢
    have := pos.property
    have := two_pow_le h
    have hc : c.val.length = k.val := by simpa [nodesV, a1, hl] using congrArg List.length a2
    unfold merkle.heap_leaves_loop.body
    dsimp only
    split
    · have hk : k.val < pos.val.length := by scalar_tac
      step as ⟨x, ex⟩
      have := hb x (ex ▸ List.getElem_mem hk)
      step as ⟨i, ei⟩
      step as ⟨a, ea⟩
      step as ⟨c1, ec⟩
      step as ⟨k1, ek⟩
      refine ⟨by omega, ?_, by omega⟩
      rw [ek, List.take_succ_eq_append_getElem (by simpa [nodesV, hl] using hk), ← a2, ec]
      simp [nodesV, ei, hn, ex, ea]
    · have : k.val = pos.val.length := by scalar_tac
      simp only [WP.spec_ok]
      rw [a2, List.take_of_length_le (by simp [nodesV, this])]
  · exact ⟨by simp, by simp [nodesV]⟩

theorem root_none {f : ℕ → Digest → Digest → Digest} {logN : ℕ} {o l : List (ℕ × Digest)}
    {s s' : List Digest}
    (e : climb (m := Id) f logN (o.map fun p => (2 ^ logN + p.1, p.2)) s = some (l, s'))
    (h : ¬(l.length = 1 ∧ s'.length = 0)) : root (m := Id) f logN o s = none := by
  rw [root, e]
  match l, s' with
  | [], _ | [_], _ :: _ | _ :: _ :: _, _ => rfl
  | [_], [] => simp at h

/-- `root` never fails and returns what the specification returns;
`none` if the sibling words are not whole digests. -/
@[step] theorem root_spec (tag : U64) (logn : U32) (pos : Slice Usize) (leaves : Slice Dg)
    (sibs : Slice U64) (h : logn.val < 31) (hb : ∀ x ∈ pos.val, x.val < 2 ^ logn.val)
    (hl : leaves.val.length = pos.val.length) :
    merkle.root tag logn pos leaves sibs ⦃ r => r.map digestV =
      if num(digestWords) ∣ sibs.val.length then root (m := Id) (nodeF tag) logn.val
        (nodesV (pos.val.zip leaves.val)) (Hash.digests (wordsV sibs.val)) else none ⦄ := by
  unfold merkle.root
  step as ⟨c0, e0⟩
  have hw : (wordsV sibs.val).length = sibs.val.length := by simp [wordsV]
  have loop : merkle.root_loop tag logn sibs c0 0#usize true 0#u32 ⦃ c q ok =>
      q.val ≤ sibs.val.length ∧ q.val % num(digestWords) = 0 ∧
      climb (m := Id) (nodeF tag) logn.val (nodesV c0.val) (rest sibs 0) =
        if ok then some (nodesV c.val, rest sibs q.val) else none ⦄ := by
    unfold merkle.root_loop
    apply loop.spec_decr_nat
      (fun (s : alloc.vec.Vec (Usize × Dg) × Usize × Bool × U32) => logn.val - s.2.2.2.val)
      (fun s => s.2.2.2.val ≤ logn.val ∧ (∀ e ∈ s.1.val, e.1.val < Usize.max) ∧
        s.2.1.val ≤ sibs.val.length ∧ s.2.1.val % num(digestWords) = 0 ∧
        (s.2.2.1 = false → s.2.2.2.val = logn.val) ∧
        climb (m := Id) (nodeF tag) logn.val (nodesV c0.val) (rest sibs 0) =
          if s.2.2.1 then climb (m := Id) (nodeF tag) (logn.val - s.2.2.2.val) (nodesV s.1.val)
            (rest sibs s.2.1.val) else none)
    · rintro ⟨c, q, ok, j⟩ ⟨a1, a2, a3, a4, a5, a6⟩
      dsimp only at a1 a2 a3 a4 a5 a6 ⊢
      unfold merkle.root_loop.body
      split
      · have hj : j.val < logn.val := by scalar_tac
        obtain rfl : ok = true := by cases ok; exacts [by have := a5 rfl; omega, rfl]
        step as ⟨o, e1, e2⟩
        rw [if_pos rfl, show logn.val - j.val = logn.val - (j.val + 1) + 1 by omega, climb, e1] at a6
        rcases o with _ | ⟨nx, q1⟩
        · simp only [WP.spec_ok]
          exact ⟨le_rfl, a2, a3, a4, by simp, a6, by omega⟩
        · obtain ⟨b1, b2, b3⟩ := e2 _ rfl
          dsimp only
          step as ⟨j1, ej⟩
          exact ⟨by omega, b1, b2, b3, by simp, ej ▸ a6, by omega⟩
      · have : j.val = logn.val := by scalar_tac
        simp only [WP.spec_ok]
        rw [this, Nat.sub_self] at a6
        exact ⟨a3, a4, a6⟩
    · refine ⟨by simp, fun e he => ?_, by simp, by simp, by simp, rfl⟩
      have : (e.1.val, digestV e.2) ∈ nodesV c0.val := List.mem_map_of_mem he
      rw [e0, nodesV, List.map_map] at this
      obtain ⟨x, hx, hx'⟩ := List.mem_map.1 this
      have h1 := hb _ (List.of_mem_zip hx).1
      have h2 : 2 ^ logn.val + x.1.val = e.1.val := congrArg Prod.fst hx'
      have := two_pow_le h
      omega
  step with loop as ⟨c, q, ok, a1, a2, a3⟩
  rw [e0, show rest sibs 0 = Hash.digests (wordsV sibs.val) from rfl] at a3
  have hr : (rest sibs q.val).length = (sibs.val.length - q.val) / num(digestWords) := by
    rw [Hash.length_digests, List.length_drop, hw]
  have hc : (nodesV c.val).length = c.val.length := by simp [nodesV]
  cases ok
  · simp only [Bool.false_eq_true, if_false, WP.spec_ok]
    rw [root, a3]
    split <;> rfl
  · simp only [if_true] at a3 ⊢
    split
    · have h1 : c.val.length = 1 := by scalar_tac
      split
      · have h2 : q.val = sibs.val.length := by scalar_tac
        step with vidx as ⟨i, a, e⟩
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.1 h1
        rw [if_pos (by omega), root, a3, List.eq_nil_of_length_eq_zero (l := rest sibs q.val) (by omega), hx]
        rw [hx] at e
        obtain rfl : (i, a) = x := e
        rfl
      · have h2 : q.val ≠ sibs.val.length := by scalar_tac
        simp only [WP.spec_ok]
        split
        · exact (root_none a3 (by omega)).symm
        · rfl
    · have h1 : c.val.length ≠ 1 := by scalar_tac
      simp only [WP.spec_ok]
      split
      · exact (root_none a3 (by omega)).symm
      · rfl

end Sylvanite.Impl.Merkle
