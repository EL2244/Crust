import NistP.Small.Check.BatchGroup
import NistP.Small.ApiMap
/-! # The tree of a group commutes with homomorphisms -/
namespace NistP.Small.Expect.Batch
open NistP.SmallBase NistP.SmallBase.Trace
variable {α δ β ε : Type} {S : Sig α δ} {T : Sig β ε} {φ : α → β} {g : δ → ε} (H : SigHom S T φ g) (K : Consts) (c : Case)

theorem foldl_map {σ τ : Type} (m : σ → τ) {a : σ → ℕ → σ} {b : τ → ℕ → τ} (h : ∀ s i, m (a s i) = b (m s) i) : ∀ (l : List ℕ) s, m (l.foldl a s) = l.foldl b (m s)
  | [], _ => rfl
  | i :: l, s => by rw [List.foldl_cons, foldl_map m h l, h, List.foldl_cons]

def onSums (g : δ → ε) (s : Sums δ) : Sums ε := (onNeeds g s.1, s.2.1.map g, g s.2.2)
def onMade (g : δ → ε) (s : Made δ) : Made ε := (onNeeds g s.1, g s.2.1, g s.2.2.1, s.2.2.2.map g)
def onAdded (g : δ → ε) (s : Added δ) : Added ε := (onNeeds g s.1, g s.2.1, s.2.2.map g)
theorem vals_in (t : RTree δ) : (vals t).map g = vals (t.map g) := (vals_map t).symm
theorem needs_in (t : RTree δ) : (needs t).map (fun x => (x.1, x.2.map g)) = needs (t.map g) := (needs_map t).symm
include H

theorem nth_in (v j) : g (nth S v j) = nth T (v.map g) j := (nth_map H v j).symm
theorem kept_in (v j) : g (kept S v j) = kept T (v.map g) j := (kept_map H v j).symm
theorem call_map (i l a p q) : (call S K i l a p q).map g = call T K i (l.map fun x => (x.1, g x.2)) (fun j => g (a j)) (fun j => g (p j)) fun j => g (q j) :=
  tree_map (with_hom H l fun h => by split; rfl; split <;> rfl) K i

theorem ranging_map (i) : (ranging S K c i).map g = ranging T K c i := by simp only [ranging, call_map H, H.inp, H.num, List.map_nil]

theorem sorted_map (go) : ∀ n i, (sorted S K c go i n).map g = sorted T K c (go.map g) i n
  | 0, _ => rfl
  | n + 1, i => by
    simp only [sorted, RTree.map, needs_in, nth_in H, vals_in, ranging_map H, status_map H]
    congr 1
    induction List.range' 1 (c.keyOf i - 1) with
    | nil => simp only [List.foldr_nil]; split <;> simp only [RTree.map, sorted_map go n, isZero, f_map H, nth_in H, vals_in, ranging_map H, List.map_cons, List.map_nil]
    | cons j l ih => simp only [List.foldr_cons, RTree.map, ih, f_map H, nth_in H, vals_in, ranging_map H, List.map_cons, List.map_nil]

theorem weighClaim_map (s i) : onSums g (weighClaim S K c s i) = weighClaim T K c (onSums g s) i := by
  simp only [weighClaim, onSums, onNeeds, List.map_append, List.map_set, needs_in, nth_in H, vals_in, call_map H, List.map_cons, List.map_nil, H.inp, H.num]

theorem halves_map : halves T K c = (onNeeds g (halves S K c).1, (halves S K c).2.map g) := by
  have := foldl_map (onSums g) (weighClaim_map H K c) (List.range (7 * (c.all - c.rows))) ([], .replicate c.keys (S.num 0), S.num 0)
  simp only [onSums, List.map_nil, List.map_replicate, H.num] at this
  simp [halves, ← this, List.map_set, reduce_map H, f_map H, H.num]

theorem stowed_map (h) : stowed T K c (h.map g) = (stowed S K c h).map (·.map g) := by
  simp only [stowed, List.map_map, Function.comp_def, call_map H, List.map_cons, List.map_nil, nth_in H, H.num]

theorem signByte_map (l : List (RTree δ)) (q b) : g (signByte S K c l q b) = signByte T K c (l.map (·.map g)) q b := by
  have : (l.map (·.map g)).getD q .more = (l.getD q .more).map g := by simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[q]? <;> rfl
  unfold signByte
  split
  · rw [this, vals_map, nth_map H]
  · split <;> simp [H.call, H.inp, H.num]

theorem makeStrip_map (hs s j) : onMade g (makeStrip S K hs s j) = makeStrip T K (hs.map g) (onMade g s) j := by
  simp only [makeStrip, onMade, onNeeds, List.map_append, List.map_drop, needs_in, kept_in H, vals_in, call_map H, List.map_cons, List.map_nil, H.num]

theorem makeTables_map (s b) : onMade g (makeTables S K c s b) = makeTables T K c (onMade g s) b := by
  rw [makeTables, foldl_map (onMade g) (makeStrip_map H K _)]
  simp only [makeTables, onMade, onNeeds, List.map_append, needs_in, kept_in H, vals_in, call_map H, List.map_cons, List.map_nil, H.inp, H.num]

theorem tabled_map : tabled T K c = onMade g (tabled S K c) := by
  rw [tabled, tabled, foldl_map (onMade g) (makeTables_map H K c)]
  simp only [onMade, onNeeds, needs_in, kept_in H, vals_in, call_map H, List.map_nil, H.num]

theorem halved_map (l) : halved T c (l.map g) = (halved S c l).map (both g) := by simp [halved, both, nth_map H, f_map H, Function.comp_def]

theorem picked_map (l : List (RTree δ)) (ts : List (δ × δ)) (low r) :
    picked T K c (l.map (·.map g)) (ts.map (both g)) low r = (onNeeds g (picked S K c l ts low r).1, (picked S K c l ts low r).2.map g) := by
  have t : (ts.map (both g)).getD r (T.num 0, T.num 0) = both g (ts.getD r (S.num 0, S.num 0)) := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases ts[r]? <;> simp [both, H.num]
  have u (a b d h) := fetched_map K (with_hom H [(100, a), (101, b)] H.inp) 100 d h
  simp only [picked, t, onNeeds, List.map_append, List.map_flatMap, List.map_cons, List.map_nil, u, Expect.pairs, both, needs_in, nth_in H, vals_in, call_map H, f_map H, List.map_map, Function.comp_def,
    signByte_map H, H.num]

theorem addRow_map (l : List (RTree δ)) (ts : List (δ × δ)) (low s r) : onAdded g (addRow S K c l ts low s r) = addRow T K c (l.map (·.map g)) (ts.map (both g)) low (onAdded g s) r := by
  simp only [addRow, onAdded, picked_map H, onNeeds, List.map_append, needs_in, kept_in H, nth_in H, vals_in, call_map H, List.map_cons, List.map_nil, H.num, List.map_map, Function.comp_def]

theorem addStrip_map (l : List (RTree δ)) (ts : List (δ × δ)) (s i) : onAdded g (addStrip S K c l ts s i) = addStrip T K c (l.map (·.map g)) (ts.map (both g)) (onAdded g s) i := by
  have e (low n a b d) := (foldl_map (onAdded g) (addRow_map H K c l ts low) (List.range n) (a, b, d)).symm
  simp only [onAdded] at e
  simp only [addStrip, onAdded, picked_map H, ← List.map_append, e]
  simp only [onNeeds, List.map_append, needs_in, kept_in H, nth_in H, vals_in, call_map H, H.num, List.map_map, Function.comp_def]

theorem group_map (x y) : (group S K c x y).map g = group T K c x y := by
  have e (l ts n a b) := (foldl_map (onAdded g) (addStrip_map H K c l ts) (List.range n) ([], a, b)).symm
  have o : vals (call T K 2 []) = (vals (call S K 2 [])).map g := by simp only [vals_in, call_map H, List.map_nil, H.num]
  simp only [onAdded, List.map_nil] at e
  simp only [group, sorted_map H, halves_map H, stowed_map H, tabled_map H, onMade, halved_map H, o, kept_map H, ← H.inp,
    show ∀ a b d h, [g a, g b, g d, g h] = [a, b, d, h].map g from fun _ _ _ _ => rfl, e]
  generalize List.foldl (addStrip S K c _ _) _ _ = s
  have q := run_map K H 26 ((10, S.num x) :: (11, S.num y) :: (List.range 4).map fun j => (20 + j, nth S s.2.2 j)) H.inp
  simp only [program, Expect.pairs, List.map_cons, H.num, List.map_map, Function.comp_def, nth_in H] at q
  simp only [q, RTree.map, List.map_append, needs_in, vals_in, nth_in H, status_map H, isZero, f_map H, List.map_flatMap, List.flatMap_map, call_map H, List.map_cons, List.map_nil, H.num, onNeeds]

omit H in
theorem group_natural (x y : ℕ) : Expected.Natural (group · K c x y) := fun H => group_map H K c x y

end NistP.Small.Expect.Batch
