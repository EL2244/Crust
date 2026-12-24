import Gyre.Async.Proof.Digests.Base
import Gyre.Async.Proof.Model.DealingAlg
import Gyre.Async.Statement.Model.Knowledge
open Gyre.Async.Dealing
set_option linter.unusedSectionVars false
namespace Gyre.Async.Rename
open Classical Gyre.Async.Rename.Mv Function
variable {K A P : Type} [CommRing K] [CommRing A] [Algebra K A] [DecidableEq A] [DecidableEq P]
  {m : Mv K A P} {c' : Ctx K A P}

namespace Alg
@[simp] theorem hd_b (H : Header P A) : (onHd m.leaf H).b = H.b := rfl
@[simp] theorem hd_prev (H : Header P A) : (onHd m.leaf H).prev = H.prev := rfl
@[simp] theorem hd_N (H : Header P A) : (onHd m.leaf H).N = H.N := rfl
@[simp] theorem hd_masked (H : Header P A) : (onHd m.leaf H).masked = H.masked := rfl
@[simp] theorem hd_shown (H : Header P A) : (onHd m.leaf H).shown = H.shown := rfl
@[simp] theorem hd_roots (H : Header P A) : (onHd m.leaf H).roots = H.roots.map (·.map m.leaf) := rfl
theorem same_I (R : Rel m c') : c'.I = m.c.I := by rw [R.same]; rfl
theorem same_itemVals (R : Rel m c') : c'.itemVals = m.c.itemVals := by rw [R.same]; rfl
theorem same_layout (R : Rel m c') : c'.layout = m.c.layout := by rw [R.same]; rfl
theorem same_mkRoot (R : Rel m c') : c'.mkRoot = m.c.mkRoot := by rw [R.same]; rfl
theorem same_evalAt (R : Rel m c') : c'.evalAt = m.c.evalAt := by rw [R.same]; rfl
theorem same_cols (R : Rel m c') : c'.cols = m.c.cols := by rw [R.same]; rfl
theorem same_slice (R : Rel m c') : c'.slice = m.c.slice := by rw [R.same]; rfl
theorem same_total (R : Rel m c') : c'.total = m.c.total := by rw [R.same]; rfl
theorem same_itemAt (R : Rel m c') : c'.itemAt = m.c.itemAt := by rw [R.same]; rfl
theorem same_mkLeaf (R : Rel m c') : c'.mkLeaf = m.c.mkLeaf := by rw [R.same]; rfl
theorem same_fromSlices (R : Rel m c') : c'.fromSlices = m.c.fromSlices := by rw [R.same]; rfl
theorem same_atPosition (R : Rel m c') : c'.atPosition = m.c.atPosition := by rw [R.same]; rfl
theorem same_onDeg (R : Rel m c') : c'.onDeg = m.c.onDeg := by rw [R.same]; rfl

theorem neg_leaf (lf : Leaf P A) : m.neg.leaf (m.leaf lf) = lf := Mv.neg_leaf lf

theorem leaf_inj : Injective m.leaf := LeftInverse.injective neg_leaf

theorem leaf_names (lf : Leaf P A) : (m.leaf lf).sid = lf.sid ∧ (m.leaf lf).b = lf.b ∧ (m.leaf lf).i = lf.i ∧
    (m.leaf lf).l = lf.l ∧ (m.leaf lf).h = lf.h ∧ (m.leaf lf).frag = lf.frag := by
  unfold Mv.leaf; split <;> simp

theorem leaf_other {lf : Leaf P A} (h : ¬ m.At lf.sid lf.i lf.l) : m.leaf lf = lf := if_neg fun e => h e.1

theorem key_length (s : Sid P A) (b i l : ℕ) (k : List A) : (m.key s b i l k).length = k.length := by
  unfold Mv.key; split <;> simp

theorem key_other {s : Sid P A} {b i l : ℕ} (h : ¬ m.At s i l) (k : List A) : m.key s b i l k = k := if_neg h

theorem key_nil (s : Sid P A) (b i l : ℕ) : m.key s b i l [] = [] := by unfold Mv.key; split <;> rfl

theorem key_head (R : Rel m c') {s : Sid P A} {b i l : ℕ} (h : m.At s i l) {k : List A} (hk : k ≠ []) :
    (m.key s b i l k).headD 0 = k.headD 0 + m.d s b i l := by
  cases k with
  | nil => exact absurd rfl hk
  | cons a t => simp [Mv.key, if_pos h, R.zero s h.1]

theorem strm_key (R : Rel m c') {s : Sid P A} (hs : m.ok s) (b i l : ℕ) {k : List A} (hk : k ≠ []) (u : Use) :
    c'.strm s b i l ((m.key s b i l k).headD 0) u = m.c.strm s b i l (k.headD 0) u := by
  have := R.strm s b i l (k.headD 0) hs
  by_cases h : m.At s i l
  · rw [key_head R h hk, ← this, if_pos h]
  · rw [key_other h, ← this, if_neg h]

theorem stream_key (R : Rel m c') {s : Sid P A} (hs : m.ok s) (b i l : ℕ) {k : List A} (hk : k ≠ []) (u : Use) :
    c'.stream s b i l (m.key s b i l k) u = m.c.stream s b i l k u := strm_key R hs b i l hk u

theorem key_k0 (s : Sid P A) (b i l : ℕ) {k : List A} (hk : k ≠ []) :
    (m.key s b i l k).headD 0 = m.k0 s b i l (k.headD 0) := by
  cases k with
  | nil => exact absurd rfl hk
  | cons a t => unfold Mv.key Mv.k0; split <;> simp

theorem stream_k0 (R : Rel m c') {s : Sid P A} (hs : m.ok s) (b i l : ℕ) (k : A) (u : Use) :
    c'.stream s b i l [m.k0 s b i l k] u = m.c.stream s b i l [k] u := by
  have := strm_key R hs b i l (k := [k]) (by simp) u
  rwa [key_k0 s b i l (by simp)] at this

theorem k0_other {s : Sid P A} {b i l : ℕ} (h : ¬ m.At s i l) (k : A) : m.k0 s b i l k = k := if_neg h

theorem keyLeaf_key (s : Sid P A) (b i l : ℕ) (k : A) :
    m.leaf (Ctx.keyLeaf s b i l k) = Ctx.keyLeaf s b i l (m.k0 s b i l k) := by
  unfold Mv.leaf Mv.k0 Ctx.keyLeaf
  by_cases h : m.At s i l <;> simp [h]

theorem totLeaf_key (s : Sid P A) (b i l : ℕ) (t : List A) :
    m.leaf (Ctx.totLeaf s b i l t) = Ctx.totLeaf s b i l t :=
  if_neg fun e => e.2.elim (fun h => by cases h) fun h => by
    have := (mem_positions.1 h).2
    change s.n + 1 ≤ s.n at this
    omega

theorem evalAt_key (R : Rel m c') {s : Sid P A} {b i l : ℕ} (h : m.At s i l) {k : List A} (hk : k.length = s.f + 1)
    {x : ℕ} (hx : x ≤ s.n) : m.c.evalAt s.f (m.key s b i l k) x = m.c.evalAt s.f k x + m.lag s x • m.d s b i l := by
  have hf := R.small s h.1
  unfold Ctx.evalAt
  rw [← R.poly s (List.range (s.f + 1)) x (m.d s b i l) h.1 List.nodup_range (by simp)
    (fun y hy => by have := List.mem_range.1 hy; omega) hx, ← interp_add]
  refine congrFun (interp_congr _ fun y hy => ?_) _
  have := List.mem_range.1 hy
  simp [Mv.key, if_pos h, List.getD_eq_getElem?_getD, show y < k.length by omega]

theorem keyOf_keys (s : Sid P A) (b i : ℕ) (ks : List (List A)) {l : ℕ} (hl : 1 ≤ l) :
    Ctx.keyOf (m.keys s b i ks) l = m.key s b i l (Ctx.keyOf ks l) := by
  simp only [Ctx.keyOf, Mv.keys, List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  cases ks[l - 1]? with
  | none => simp [key_nil]
  | some k => simp [Nat.sub_add_cancel hl]

theorem mkLeaf_key (R : Rel m c') {s : Sid P A} (i : ℕ) (prev : List Shape) (N : List ℕ) (l : ℕ) {k : List A}
    (hk : m.At s i l → k.length = s.f + 1) (item : List A) {h : ℕ} (hs : h ∈ s.positions) :
    m.leaf (m.c.mkLeaf s i prev N l k item h) = m.c.mkLeaf s i prev N l (m.key s (prev.length + 1) i l k) item h := by
  by_cases a : m.At s i l
  · have hx : h ≤ s.n := (mem_positions.1 hs).2
    simp only [Ctx.mkLeaf, Mv.leaf, a, hs, or_true, and_self, if_true, evalAt_key R a (hk a) hx]
  · rw [key_other a]
    exact leaf_other a

theorem mkRoot_key (R : Rel m c') {s : Sid P A} (i : ℕ) (prev : List Shape) (N : List ℕ) (l : ℕ) {k : List A}
    (hk : k.length = s.f + 1) (item : List A) : (m.c.mkRoot s i prev N l k item).map m.leaf =
      m.c.mkRoot s i prev N l (m.key s (prev.length + 1) i l k) item := by
  have hne : k ≠ [] := fun e => by simp [e] at hk
  simp only [Ctx.mkRoot, List.map_append, List.map_map, List.map_cons, List.map_nil, keyLeaf_key, key_k0 s _ i l hne]
  congr 1
  exact List.map_congr_left fun h hh => mkLeaf_key R i prev N l (fun _ => hk) item (List.mem_filter.1 hh).1

theorem ptFrom_key (R : Rel m c') {s : Sid P A} (hs : m.ok s) {i l : ℕ} {k : List A} (hk : k ≠ []) (H : Header P A)
    (item : List A) : c'.ptFrom s i (onHd m.leaf H) l (m.key s H.b i l k) item = m.c.ptFrom s i H l k item := by
  funext v
  simp only [Ctx.ptFrom, hd_b, hd_prev, hd_N, stream_key R hs _ _ _ hk, same_itemAt R]

theorem root_hd (H : Header P A) (l : ℕ) : Ctx.rootOf (onHd m.leaf H) l = (Ctx.rootOf H l).map m.leaf := by
  simp only [Ctx.rootOf, onHd, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases H.roots[l - 1]? <;> rfl

theorem weighs_key (R : Rel m c') (s : Sid P A) (i : ℕ) (H : Header P A) :
    c'.weighs s i (onHd m.leaf H) = m.c.weighs s i H := by
  simp only [Ctx.weighs, hd_prev, hd_N, hd_roots, ← List.map_take, R.colW]

theorem score_key (R : Rel m c') (s : Sid P A) (i : ℕ) (H : Header P A) :
    c'.score s i (onHd m.leaf H) = m.c.score s i H := by
  funext t
  simp only [Ctx.score, hd_prev, hd_N, hd_roots, R.coefW]

theorem totalAt_key (R : Rel m c') (s : Sid P A) (i : ℕ) (H : Header P A) (l : ℕ) :
    c'.totalAt s i (onHd m.leaf H) l = m.c.totalAt s i H l := by
  have e : (H.roots.map (·.map m.leaf)).getD s.n [] = (H.roots.getD s.n []).map m.leaf := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases H.roots[s.n]? <;> rfl
  simp only [Ctx.totalAt, same_itemVals R, hd_prev, hd_N, hd_b, hd_roots, e, List.getElem?_map]
  congr 1
  cases (H.roots.getD s.n [])[s.members.idxOf l]? with
  | none => rfl
  | some lf =>
    have f := (leaf_names (m := m) lf).2.2.2.2.2
    have g : m.leaf lf = Ctx.totLeaf s H.b i l lf.frag ↔ lf = Ctx.totLeaf s H.b i l lf.frag := by
      rw [← totLeaf_key (m := m), leaf_inj.eq_iff, totLeaf_key]
    simp only [Option.map_some, Option.filter_some, f, g]
    split <;> simp [f]

theorem agree_key (R : Rel m c') {s : Sid P A} (hs : m.ok s) (i : ℕ) (H : Header P A) (l : ℕ) (k : A) :
    c'.agree s i (onHd m.leaf H) l (m.k0 s H.b i l k) = m.c.agree s i H l k := by
  have e : ((Ctx.rootOf H l)[s.m]?.map m.leaf = some (Ctx.keyLeaf s H.b i l (m.k0 s H.b i l k))) ↔
      (Ctx.rootOf H l)[s.m]? = some (Ctx.keyLeaf s H.b i l k) := by
    rw [← keyLeaf_key]
    cases (Ctx.rootOf H l)[s.m]? <;> simp [leaf_inj.eq_iff]
  simp only [Ctx.agree, root_hd, List.getElem?_map, hd_b, hd_prev, hd_shown, e, totalAt_key R, score_key R, weighs_key R,
    same_total R, stream_k0 R hs, same_evalAt R]
end Alg

open Gyre.Async.Rename.Alg in
theorem pass_key (R : Rel m c') {s} (hs : m.ok s) (i H l k it) :
    c'.pass s i (onHd m.leaf H) l (m.key s H.b i l k) it = m.c.pass s i H l k it := by
  by_cases hk : k.length = s.f + 1
  · have hne : k ≠ [] := fun e => by simp [e] at hk
    have hroot : (Ctx.rootOf (onHd m.leaf H) l = m.c.mkRoot s i H.prev H.N l (m.key s H.b i l k) it) ↔
        Ctx.rootOf H l = m.c.mkRoot s i H.prev H.N l k it := by
      rw [root_hd, Header.b, ← Rename.Alg.mkRoot_key R i H.prev H.N l hk it, (List.map_injective_iff.2 leaf_inj).eq_iff]
    have hf := R.forms s i H.prev H.N H.roots
    have ht : c'.totalOk s i (onHd m.leaf H) l (m.key s H.b i l k) it = m.c.totalOk s i H l k it := by
      simp only [Ctx.totalOk, totalAt_key R, weighs_key R, same_total R, same_itemAt R, hd_prev, hd_N, hd_shown,
        key_k0 s _ i l hne, agree_key R hs]
    simp only [Ctx.pass, ht, key_length, same_itemVals R, same_mkRoot R, same_evalAt R, ptFrom_key R hs hne, hd_prev,
      hd_N, hd_masked, hd_shown, hd_roots, hf, hroot]
    congr
  · have h1 : ∀ c : Ctx K A P, ∀ H' k', k'.length = k.length → c.pass s i H' l k' it = false := fun c H' k' e => by
      simp only [Ctx.pass, e, hk, false_and, and_false, decide_false, Bool.false_and, Bool.and_false]
    rw [h1 _ _ _ (key_length ..), h1 _ _ _ rfl]

namespace Alg
variable {s : Sid P A} {i : ℕ} {prev : List Shape} {N : List ℕ} {ks : List (List A)} {sh : Share A}

theorem keyOf_len (hk : ks.length = s.n ∧ ∀ k ∈ ks, k.length = s.f + 1) {l : ℕ} (hl : l ∈ s.positions) :
    (Ctx.keyOf ks l).length = s.f + 1 := by
  have hl' := mem_positions.1 hl
  have hlt : l - 1 < ks.length := by omega
  simpa [Ctx.keyOf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] using hk.2 _ (List.getElem_mem hlt)

theorem keyOf_ne (hk : ks.length = s.n ∧ ∀ k ∈ ks, k.length = s.f + 1) {l : ℕ} (hl : l ∈ s.positions) :
    Ctx.keyOf ks l ≠ [] := fun e => by have := keyOf_len hk hl; rw [e] at this; simp at this

theorem strPt_key (R : Rel m c') (hs : m.ok s) (hk : ks.length = s.n ∧ ∀ k ∈ ks, k.length = s.f + 1) (v : Val) {l : ℕ}
    (hl : l ∈ s.positions) : c'.strPt s i prev (m.keys s (prev.length + 1) i ks) v l = m.c.strPt s i prev ks v l := by
  unfold Ctx.strPt
  rw [keyOf_keys _ _ _ _ (mem_positions.1 hl).1]
  exact stream_key R hs _ _ _ (keyOf_ne hk hl) _

theorem freePt_key (R : Rel m c') (hs : m.ok s) (hk : ks.length = s.n ∧ ∀ k ∈ ks, k.length = s.f + 1) (v : Val)
    (hl : ∀ l ∈ Ctx.strPositions s i N v, l ∈ s.positions) (x : ℕ) :
    c'.freePt s i prev N (m.keys s (prev.length + 1) i ks) v x = m.c.freePt s i prev N ks v x := by
  unfold Ctx.freePt
  rw [same_I R]
  exact congrFun (interp_congr _ fun l h => strPt_key R hs hk v (hl l h)) x

theorem dealTot_key (R : Rel m c') (hs : m.ok s) (hk : ks.length = s.n ∧ ∀ k ∈ ks, k.length = s.f + 1)
    (hl : ∀ v, ∀ l ∈ Ctx.strPositions s i N v, l ∈ s.positions) :
    c'.dealTot s i prev N (m.keys s (prev.length + 1) i ks) sh = m.c.dealTot s i prev N ks sh := by
  funext v
  cases v <;> simp only [Ctx.dealTot, freePt_key R hs hk _ (hl _)]

theorem dealPt_key (R : Rel m c') (hs : m.ok s) (hk : ks.length = s.n ∧ ∀ k ∈ ks, k.length = s.f + 1)
    (hl : ∀ v, ∀ l ∈ Ctx.strPositions s i N v, l ∈ s.positions) :
    c'.dealPt s i prev N (m.keys s (prev.length + 1) i ks) sh = m.c.dealPt s i prev N ks sh := by
  funext v x
  unfold Ctx.dealPt
  rw [freePt_key R hs hk _ (hl _), dealTot_key R hs hk hl, same_I R]
  split_ifs with hv
  · rfl
  · refine congrFun (interp_congr _ fun y hy => ?_) x
    split_ifs with h0
    · rfl
    · have hN : y ∈ Ctx.strPositions s i N v := by
        simp only [Ctx.strPositions, hv]
        simpa [h0] using hy
      exact strPt_key R hs hk v (hl v y hN)

theorem mkItem_key (R : Rel m c') (hs : m.ok s) (hk : ks.length = s.n ∧ ∀ k ∈ ks, k.length = s.f + 1)
    (hl : ∀ v, ∀ l ∈ Ctx.strPositions s i N v, l ∈ s.positions) {l : ℕ} (hl' : l ∈ s.positions) :
    c'.mkItem s i prev N (m.keys s (prev.length + 1) i ks) sh l = m.c.mkItem s i prev N ks sh l := by
  unfold Ctx.mkItem
  rw [dealPt_key R hs hk hl, same_itemVals R]
  simp only [strPt_key R hs hk _ hl']
end Alg

open Gyre.Async.Rename.Alg in
theorem mkHeader_key (R : Rel m c') {s} (hs : m.ok s) (i prev N) {ks : List (List A)}
    (hk : ks.length = s.n ∧ ∀ k ∈ ks, k.length = s.f + 1) (hl : ∀ v, ∀ l ∈ Ctx.strPositions s i N v, l ∈ s.positions) (sh) :
    c'.mkHeader s i prev N (m.keys s (prev.length + 1) i ks) sh = onHd m.leaf (m.c.mkHeader s i prev N ks sh) := by
  have e6 : (s.positions.map fun l => if l ∈ s.members ∧ l ≠ i then
        c'.mkRoot s i prev N l (Ctx.keyOf (m.keys s (prev.length + 1) i ks) l)
          (c'.mkItem s i prev N (m.keys s (prev.length + 1) i ks) sh l) else []) =
      (s.positions.map fun l => if l ∈ s.members ∧ l ≠ i then
        m.c.mkRoot s i prev N l (Ctx.keyOf ks l) (m.c.mkItem s i prev N ks sh l) else []).map (·.map m.leaf) := by
    rw [List.map_map]
    refine List.map_congr_left fun l hl' => ?_
    simp only [Function.comp_apply, mkItem_key R hs hk hl hl', same_mkRoot R,
      keyOf_keys _ _ _ _ (mem_positions.1 hl').1]
    split_ifs
    · rw [Rename.Alg.mkRoot_key R i prev N l (Rename.Alg.keyOf_len hk hl')]
    · rfl
  have e7 : ∀ W, (s.members.map fun l => if l = i ∨ c'.itemVals s i prev N l = [] then Ctx.totLeaf s (prev.length + 1) i 0 []
        else Ctx.totLeaf s (prev.length + 1) i l (c'.total W s prev (c'.itemAt s i prev N l
          (c'.mkItem s i prev N (m.keys s (prev.length + 1) i ks) sh l)))) =
      (s.members.map fun l => if l = i ∨ m.c.itemVals s i prev N l = [] then Ctx.totLeaf s (prev.length + 1) i 0 []
        else Ctx.totLeaf s (prev.length + 1) i l (m.c.total W s prev (m.c.itemAt s i prev N l
          (m.c.mkItem s i prev N ks sh l)))).map m.leaf := fun W => by
    rw [List.map_map]
    refine List.map_congr_left fun l hl' => ?_
    simp only [Function.comp_apply, mkItem_key R hs hk hl (List.mem_filter.1 hl').1, same_itemVals R, same_total R,
      same_itemAt R, apply_ite m.leaf, totLeaf_key]
  have e8 : ∀ (ro : List (List (Leaf P A))) (t : List (Leaf P A)),
      ro.map (·.map m.leaf) ++ [t.map m.leaf] = (ro ++ [t]).map (·.map m.leaf) := fun ro t => by simp
  have f := R.forms s i prev N
  have g := R.masked s i prev N
  have w := R.colW s i prev N
  have v := R.coefW s i prev N
  simp only [Ctx.mkHeader, e6, w, e7, e8]
  simp only [dealTot_key R hs hk hl, dealPt_key R hs hk hl, onHd, f, g, v, same_total R]

namespace Alg
variable {s : Sid P A} {i l : ℕ} {H : Header P A} {lvs : List (Leaf P A)}

theorem leafAt_key (s : Sid P A) (H : Header P A) (l h : ℕ) :
    Ctx.leafAt s (onHd m.leaf H) l h = (Ctx.leafAt s H l h).map m.leaf := by
  simp only [Ctx.leafAt, root_hd, List.getElem?_map]
  split <;> rfl

theorem stubOk_key (s : Sid P A) (i : ℕ) (H : Header P A) (l h : ℕ) (lf : Leaf P A) :
    Ctx.stubOk .none s i (onHd m.leaf H) l h (m.leaf lf) = Ctx.stubOk .none s i H l h lf := by
  obtain ⟨e1, e2, e3, e4, e5, -⟩ := leaf_names (m := m) lf
  have hr : (Ctx.leafAt s H l h).map m.leaf = some (m.leaf lf) ↔ Ctx.leafAt s H l h = some lf := by
    cases Ctx.leafAt s H l h <;> simp [leaf_inj.eq_iff]
  simp only [Ctx.stubOk, leafAt_key, hd_b, e1, e2, e3, e4, e5, hr]

theorem stubOk_names {h : ℕ} {lf : Leaf P A} (e : Ctx.stubOk .none s i H l h lf = true) :
    lf.sid = s ∧ lf.b = H.b ∧ lf.i = i ∧ lf.l = l ∧ lf.h = h ∧ h ∈ s.members := by
  simp only [Ctx.stubOk, Faults.none, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at e
  exact ⟨e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2.1, e.2.2.2.2.2, e.1.1.2.2⟩

theorem leafOk_names {c : Ctx K A P} {h : ℕ} {lf : Leaf P A} (e : c.leafOk .none s i H l h lf = true) :
    lf.sid = s ∧ lf.b = H.b ∧ lf.i = i ∧ lf.l = l ∧ lf.h = h ∧ h ∈ s.members := by
  simp only [Ctx.leafOk, Bool.and_eq_true] at e
  exact stubOk_names e.1.1

theorem stubOk_whole {ex : Bool} {h : ℕ} {lf : Leaf P A}
    (hs : ex = false → lf.sid = s → lf.i = i → lf.l = l → lf.h = h → h ∈ s.members → m.leaf lf = lf) :
    Ctx.stubOk .none s i (onHd m.leaf H) l h (m.whole ex lf) = Ctx.stubOk .none s i H l h lf := by
  cases ex with
  | true => exact stubOk_key ..
  | false =>
    show Ctx.stubOk .none s i (onHd m.leaf H) l h lf = _
    by_cases e : lf.sid = s ∧ lf.i = i ∧ lf.l = l ∧ lf.h = h ∧ h ∈ s.members
    · rw [← stubOk_key (m := m) s i H, hs rfl e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2]
    · have no : ∀ H', Ctx.stubOk .none s i H' l h lf = false := fun H' =>
        Bool.eq_false_iff.2 fun a => let n := stubOk_names a; e ⟨n.1, n.2.2.1, n.2.2.2.1, n.2.2.2.2.1, n.2.2.2.2.2⟩
      rw [no, no]

theorem whole_frag (ex : Bool) (lf : Leaf P A) : (m.whole ex lf).frag = lf.frag := by
  cases ex
  · rfl
  · exact (leaf_names lf).2.2.2.2.2

theorem leafOk_whole (R : Rel m c') {ex : Bool} {h : ℕ} {lf : Leaf P A}
    (hs : ex = false → lf.sid = s → lf.i = i → lf.l = l → lf.h = h → h ∈ s.members → m.leaf lf = lf) :
    c'.leafOk .none s i (onHd m.leaf H) l h (m.whole ex lf) = m.c.leafOk .none s i H l h lf := by
  simp only [Ctx.leafOk, stubOk_whole hs, Ctx.sliceOk, same_cols R, hd_prev, hd_N, whole_frag, totalAt_key R, weighs_key R]
  rfl

theorem leaf_cor (R : Rel m c') {lf : Leaf P A} (h0 : lf.h ≠ 0) (h : m.c.honest lf.sid lf.h = false) : m.leaf lf = lf :=
  leaf_corrupt R h0 h

theorem map_h (lvs : List (Leaf P A)) : (lvs.map m.leaf).map (·.h) = lvs.map (·.h) := by
  simp only [List.map_map, comp_def, (leaf_names _).2.2.2.2.1]

theorem itemFrom_key (R : Rel m c') (s : Sid P A) (i : ℕ) (H : Header P A) (l : ℕ) (lvs : List (Leaf P A)) :
    c'.itemFrom s i (onHd m.leaf H) l (lvs.map m.leaf) = m.c.itemFrom s i H l lvs := by
  simp only [Ctx.itemFrom, same_fromSlices R, same_itemVals R, hd_prev, hd_N, List.map_map, List.find?_map,
    Option.map_map, comp_def, (leaf_names _).2.2.2.2.1, (leaf_names _).2.2.2.2.2]

theorem keyFrom_key (R : Rel m c') {b : ℕ}
    (hn : ∀ lf ∈ lvs, lf.sid = s ∧ lf.b = b ∧ lf.i = i ∧ lf.l = l ∧ lf.h ∈ s.positions) (hd : (lvs.map (·.h)).Nodup)
    (hl : lvs.length = s.f + 1) : c'.keyFrom s (lvs.map m.leaf) = m.key s b i l (m.c.keyFrom s lvs) := by
  by_cases a : m.At s i l
  · have hf := R.small s a.1
    simp only [Ctx.keyFrom, map_h, same_I R, Mv.key, if_pos a]
    refine List.ext_getElem (by simp) fun x h1 _ => ?_
    have hx : x < s.f + 1 := by simpa using h1
    simp only [List.getElem_map, List.getElem_range, List.getElem_mapIdx]
    rw [← R.poly s (lvs.map (·.h)) x (m.d s b i l) a.1 hd (by simpa using hl) (fun y hy => by
      obtain ⟨lf, hlf, rfl⟩ := List.mem_map.1 hy
      exact (mem_positions.1 (hn lf hlf).2.2.2.2).2) (by omega), ← interp_add]
    refine congrFun (interp_congr _ fun y hy => ?_) _
    simp only [List.find?_map, comp_def, (leaf_names _).2.2.2.2.1, Option.map_map]
    cases e : lvs.find? fun lf => decide (lf.h = y) with
    | none =>
      obtain ⟨lf, hlf, rfl⟩ := List.mem_map.1 hy
      simpa using List.find?_eq_none.1 e lf hlf
    | some lf =>
      obtain ⟨h1, h2, h3, h4, h5⟩ := hn lf (List.mem_of_find?_eq_some e)
      have h6 : lf.h = y := by simpa using List.find?_some e
      subst h1 h2 h3 h4 h6
      simp [Mv.leaf, a, h5]
  · have : lvs.map m.leaf = lvs := by
      conv_rhs => rw [← List.map_id lvs]
      refine List.map_congr_left fun lf hlf => leaf_other ?_
      obtain ⟨h1, -, h3, h4, -⟩ := hn lf hlf
      rwa [h1, h3, h4]
    simp only [this, key_other a, Ctx.keyFrom, same_I R]

theorem keyFrom_ne (c : Ctx K A P) (s : Sid P A) (lvs : List (Leaf P A)) : c.keyFrom s lvs ≠ [] := by
  simp [Ctx.keyFrom]

theorem rebuilds_key (R : Rel m c') (hs : m.ok s)
    (hn : ∀ lf ∈ lvs, lf.sid = s ∧ lf.b = H.b ∧ lf.i = i ∧ lf.l = l ∧ lf.h ∈ s.positions) (hd : (lvs.map (·.h)).Nodup)
    (hl : lvs.length = s.f + 1) :
    c'.rebuilds s i (onHd m.leaf H) l (lvs.map m.leaf) = m.c.rebuilds s i H l lvs := by
  simp only [Ctx.rebuilds, keyFrom_key R hn hd hl, itemFrom_key R, pass_key R hs]

theorem agreeOn_key (R : Rel m c') (hs : m.ok s)
    (hn : ∀ lf ∈ lvs, lf.sid = s ∧ lf.b = H.b ∧ lf.i = i ∧ lf.l = l ∧ lf.h ∈ s.positions) (hd : (lvs.map (·.h)).Nodup)
    (hl : lvs.length = s.f + 1) :
    c'.agreeOn s i (onHd m.leaf H) l (lvs.map m.leaf) = m.c.agreeOn s i H l lvs := by
  simp only [Ctx.agreeOn, keyFrom_key R hn hd hl, key_k0 s _ i l (keyFrom_ne _ _ _), agree_key R hs]

theorem stubsOk_names {c : Ctx K A P} (e : c.stubsOk .none s i H l lvs = true) :
    (∀ lf ∈ lvs, lf.sid = s ∧ lf.b = H.b ∧ lf.i = i ∧ lf.l = l ∧ lf.h ∈ s.positions) ∧ (lvs.map (·.h)).Nodup ∧
      lvs.length = s.f + 1 := by
  simp only [Ctx.stubsOk, Ctx.placesOk, Faults.none, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, Bool.false_eq_true, if_false] at e
  refine ⟨fun lf hlf => ?_, e.1.1.1, e.1.1.2⟩
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := stubOk_names (e.1.2 lf hlf)
  exact ⟨h1, h2, h3, h4, (List.mem_filter.1 h6).1⟩

theorem leavesOk_names {c : Ctx K A P} (e : c.leavesOk .none s i H l lvs = true) :
    (∀ lf ∈ lvs, lf.sid = s ∧ lf.b = H.b ∧ lf.i = i ∧ lf.l = l ∧ lf.h ∈ s.positions) ∧ (lvs.map (·.h)).Nodup ∧
      lvs.length = s.f + 1 := by
  simp only [Ctx.leavesOk, Ctx.placesOk, Faults.none, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.false_eq_true, if_false] at e
  refine ⟨fun lf hlf => ?_, e.1.1, e.1.2⟩
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := leafOk_names (e.2 lf hlf)
  exact ⟨h1, h2, h3, h4, (List.mem_filter.1 h6).1⟩

def Named (s : Sid P A) (b i l : ℕ) (r : List (Leaf P A)) : Prop :=
  (r.map fun lf => (lf.sid, lf.b, lf.i, lf.l, lf.h)) = (s.members ++ [0]).map fun h => (s, b, i, l, h)

theorem named_map {b : ℕ} {r : List (Leaf P A)} : Named s b i l (r.map m.leaf) ↔ Named s b i l r := by
  simp only [Named, List.map_map, comp_def, (leaf_names _).1, (leaf_names _).2.1, (leaf_names _).2.2.1,
    (leaf_names _).2.2.2.1, (leaf_names _).2.2.2.2.1]

theorem named_of_pass {c : Ctx K A P} {k it : List A} (e : c.pass s i H l k it = true) :
    Named s H.b i l (Ctx.rootOf H l) := by
  simp only [Ctx.pass, Bool.and_eq_true, decide_eq_true_eq] at e
  simp only [Named, e.1.1.2, Ctx.mkRoot, List.map_map, comp_def, List.map_append, List.map_cons, List.map_nil]
  rfl

theorem head_names (hm : s.f + 1 ≤ s.m) (h : Named s H.b i l (Ctx.rootOf H l)) :
    (∀ lf ∈ Ctx.headLeaves s H l, lf.sid = s ∧ lf.b = H.b ∧ lf.i = i ∧ lf.l = l ∧ lf.h ∈ s.positions) ∧
      ((Ctx.headLeaves s H l).map (·.h)).Nodup ∧ (Ctx.headLeaves s H l).length = s.f + 1 := by
  have e : (Ctx.headLeaves s H l).map (fun lf => (lf.sid, lf.b, lf.i, lf.l, lf.h)) =
      (s.members.take (s.f + 1)).map fun h => (s, H.b, i, l, h) := by
    rw [Ctx.headLeaves, List.map_take, h, ← List.map_take, List.take_append_of_le_length hm]
  have e' : (Ctx.headLeaves s H l).map (·.h) = s.members.take (s.f + 1) := by
    simpa [List.map_map, comp_def] using congrArg (List.map (·.2.2.2.2)) e
  refine ⟨fun lf hlf => ?_, ?_, ?_⟩
  · have : (lf.sid, lf.b, lf.i, lf.l, lf.h) ∈ (s.members.take (s.f + 1)).map fun h => (s, H.b, i, l, h) :=
      e ▸ List.mem_map_of_mem hlf
    obtain ⟨y, hy, e⟩ := List.mem_map.1 this
    simp only [Prod.mk.injEq] at e
    exact ⟨e.1.symm, e.2.1.symm, e.2.2.1.symm, e.2.2.2.1.symm,
      e.2.2.2.2 ▸ (List.mem_filter.1 (List.mem_of_mem_take hy)).1⟩
  · rw [e']
    exact Dealing.members_nodup.sublist (List.take_sublist _ _)
  · have := congrArg List.length e'
    rw [List.length_map, List.length_take] at this
    exact this.trans (Nat.min_eq_left hm)

theorem headLeaves_key (s : Sid P A) (H : Header P A) (l : ℕ) :
    Ctx.headLeaves s (onHd m.leaf H) l = (Ctx.headLeaves s H l).map m.leaf := by
  simp only [Ctx.headLeaves, root_hd, List.map_take]

theorem passers_key (R : Rel m c') (hs : m.ok s) (hm : s.f + 1 ≤ s.m) (i : ℕ) (H : Header P A) :
    c'.passers s i (onHd m.leaf H) = m.c.passers s i H := by
  refine List.filter_congr fun l _ => ?_
  by_cases h : Named s H.b i l (Ctx.rootOf H l)
  · obtain ⟨h1, h2, h3⟩ := head_names hm h
    rw [headLeaves_key, rebuilds_key R hs h1 h2 h3]
  · have h' : ¬ Named s (onHd m.leaf H).b i l (Ctx.rootOf (onHd m.leaf H) l) := by rwa [root_hd, named_map]
    exact (Bool.eq_false_iff.2 fun e => h' (named_of_pass e)).trans (Bool.eq_false_iff.2 fun e => h (named_of_pass e)).symm

theorem boundKey_key (R : Rel m c') (hm : s.f + 1 ≤ s.m) (h : l ∈ m.c.passers s i H) :
    c'.boundKey s (onHd m.leaf H) l = m.key s H.b i l (m.c.boundKey s H l) := by
  obtain ⟨h1, h2, h3⟩ := head_names hm (named_of_pass (List.mem_filter.1 h).2)
  simp only [Ctx.boundKey, headLeaves_key, keyFrom_key R h1 h2 h3]
end Alg

open Gyre.Async.Rename.Alg in
theorem truePt_key (R : Rel m c') {s} (hs : m.ok s) (hm : s.f + 1 ≤ s.m) (z i H) :
    c'.truePt s z i (onHd m.leaf H) = m.c.truePt s z i H := by
  funext v
  simp only [Ctx.truePt, passers_key R hs hm, same_I R]
  refine congrFun (interp_congr _ fun l hl => ?_) z
  simp only [Ctx.boundPt, boundKey_key R hm (List.mem_of_mem_take hl), headLeaves_key, itemFrom_key R]
  exact congrFun (ptFrom_key R hs (keyFrom_ne _ _ _) H _) v
end Gyre.Async.Rename
