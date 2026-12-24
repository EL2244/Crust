import Refine.MoulinMajorityFull.Proof.PackedSumsCoordinator
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)
variable {F : Type} {I : field.Scalar F} {m : ℕ} [Fact m.Prime]
variable {lay : packed.sums.Layout} {ds ss : List ℕ} {dg wd ct : ℕ}

def tellsAt (cellf : ℕ → Bool) (d r jj g i : ℕ) : Bool := cellf ((d * (g % r) + i) * r + jj)
def toldCount (cellf : ℕ → Bool) (d r jj : ℕ) (O : List ℕ) (k i : ℕ) : ℕ :=
  ((O.take k).filter (fun g => tellsAt cellf d r jj g i)).length
def colAt (TL : List (ZMod m)) (cellf : ℕ → Bool) (d r jj : ℕ) (O : List ℕ) (st : ℕ → ℕ) (k : ℕ) : List (ZMod m) :=
  (List.range d).map (fun i => if tellsAt cellf d r jj (O.getD k 0) i then TL.getD (st i + toldCount cellf d r jj O k i) 0 else 0)

theorem toldCount_succ (cellf : ℕ → Bool) (d r jj : ℕ) (O : List ℕ) (k i : ℕ) (hk : k < O.length) :
    toldCount cellf d r jj O (k + 1) i = toldCount cellf d r jj O k i + if tellsAt cellf d r jj O[k] i then 1 else 0 := by
  unfold toldCount
  rw [List.take_add_one, List.getElem?_eq_getElem hk, List.filter_append, List.length_append]
  simp only [Option.toList_some, List.filter_cons, List.filter_nil]
  split_ifs <;> simp

theorem coordinator_open_spec (L : Laws I m) (h : SumsIs lay ds ss dg wd ct) (hw : 0 < wd)
    (told : Slice F) (hg : ∀ x ∈ told.val, L.good x) (d r jj : Usize) (hr0 : 0 < r.val) (hj : jj.val < r.val)
    (hsm : r.val ≤ 128 ∧ d.val ≤ 128) (hct : ct ≤ 2 ^ 26 ∧ wd ≤ 128) (cellf : ℕ → Bool)
    (htel : lay.telling.val = (List.range (r.val * d.val * r.val)).map cellf)
    (st : ℕ → ℕ) (o : alloc.vec.Vec Usize) (O : List ℕ) (hO : o.val.map (·.val) = O)
    (hOD : ∀ g ∈ O, g < dealingsN wd ct)
    (hN : ∀ k < O.length, ∀ i < d.val, tellsAt cellf d.val r.val jj.val (O.getD k 0) i = true →
      st i + toldCount cellf d.val r.val jj.val O k i < told.val.length)
    (weights : alloc.vec.Vec (alloc.vec.Vec F)) (hwg : ∀ w ∈ weights.val, Goods L w.val) (hwl : weights.val.length = wd)
    (nx : alloc.vec.Vec Usize) (hnx : nx.val.map (·.val) = (List.range d.val).map st)
    (col : alloc.vec.Vec F) (hcl : col.val.length = d.val) (hcg : Goods L col.val)
    (hout : (O.map (servedN wd ct)).sum < 2 ^ 32) :
    packed.sums.Layout.sums_loop1 I { start := 0#usize, «end» := alloc.vec.Vec.len o } lay.dealers lay.parties lay.degree
      lay.width lay.count lay.telling lay.starts told d r jj (alloc.vec.Vec.new F) o weights nx col ⦃ res =>
      Goods L res.val ∧ res.val.map L.val = (List.range O.length).flatMap (fun k =>
        (List.range (servedN wd ct (O.getD k 0))).map (fun q =>
          weighL ((weights.val.map fun w => w.val.map L.val).getD q []) (colAt (told.val.map L.val) cellf d.val r.val jj.val O st k))) ⦄ := by
  have hOl : o.val.length = O.length := by rw [← hO, List.length_map]
  unfold packed.sums.Layout.sums_loop1
  refine span_loop _ (fun p (s : alloc.vec.Vec F × alloc.vec.Vec Usize × alloc.vec.Vec F) =>
    Goods L s.1.val ∧ s.1.val.map L.val = (List.range p).flatMap (fun k =>
        (List.range (servedN wd ct (O.getD k 0))).map (fun q =>
          weighL ((weights.val.map fun w => w.val.map L.val).getD q []) (colAt (told.val.map L.val) cellf d.val r.val jj.val O st k))) ∧
    s.2.1.val.map (·.val) = (List.range d.val).map (fun i => st i + toldCount cellf d.val r.val jj.val O p i) ∧
    s.2.2.val.length = d.val ∧ Goods L s.2.2.val)
    _ _ _ _ (by simp) ⟨by simp [alloc.vec.Vec.new, Goods], by simp [alloc.vec.Vec.new], by rw [hnx]; simp [toldCount], hcl, hcg⟩ ?_ ?_
  · rintro k it it' ⟨out, nx', cl⟩ hk en ⟨j1, j2, j3, j4, j5⟩
    simp only [packed.sums.Layout.sums_loop1.body, en, bind_tc_ok]
    dsimp only at j1 j2 j3 j4 j5
    have hk' : k.val < O.length := by rw [← hOl]; simpa using hk
    step as ⟨g, hg'⟩
    have hgv : g.val = O.getD k.val 0 := by rw [List.getD_eq_getElem _ _ hk']; simp only [hg', ← hO, List.getElem_map]
    have hgk : O.getD k.val 0 = O[k.val] := List.getD_eq_getElem _ _ hk'
    step with coordinator_column_spec L lay.telling told hg d r jj g hr0 hj hsm cellf htel
      (fun i => st i + toldCount cellf d.val r.val jj.val O k.val i)
      (fun i hi ht => hN k.val hk' i hi (by unfold tellsAt; rw [← hgv]; exact ht)) nx' j3 cl j4 j5 as ⟨nx1, col1, c1, c2, c3⟩
    have hgD : g.val < dealingsN wd ct := by rw [hgv, hgk]; exact hOD _ (List.getElem_mem hk')
    have hgmax : g.val * wd ≤ Usize.max := by
      have := pkUsizeBig
      have hD : dealingsN wd ct * wd ≤ ct + wd - 1 := by
        unfold dealingsN; simp only [show wd ≠ 0 by omega, if_false, MoulinMajority.Check.ceilDiv]
        exact Nat.div_mul_le_self _ _
      have : g.val * wd ≤ dealingsN wd ct * wd := Nat.mul_le_mul_right _ hgD.le
      omega
    have hrt : ∀ n ≤ O.length, (List.range n).map (fun k' => servedN wd ct (O.getD k' 0)) = (O.take n).map (servedN wd ct) := by
      intro n hn
      apply List.ext_getElem
      · simp; omega
      · intro a h1 h2
        simp only [List.getElem_map, List.getElem_range, List.getElem_take]
        rw [List.getD_eq_getElem _ _ (by simp at h1; omega)]
    have hol : out.val.length = ((List.range k.val).map (fun k' => servedN wd ct (O.getD k' 0))).sum := by
      have := congrArg List.length j2
      simp only [List.length_map, List.length_flatMap, List.length_range] at this
      exact this
    have hsum : ((List.range (k.val + 1)).map (fun k' => servedN wd ct (O.getD k' 0))).sum ≤ (O.map (servedN wd ct)).sum := by
      rw [hrt _ hk']; exact ((List.take_sublist _ O).map _).sum_le_sum (fun _ _ => Nat.zero_le _)
    have hsk : ((List.range (k.val + 1)).map (fun k' => servedN wd ct (O.getD k' 0))).sum =
        ((List.range k.val).map (fun k' => servedN wd ct (O.getD k' 0))).sum + servedN wd ct (O.getD k.val 0) := by
      rw [List.range_succ, List.map_append, List.sum_append]; simp
    step with layout_served_spec h g hgmax as ⟨sv, hsv⟩
    have hcl1 : col1.val.length = d.val := by have := congrArg List.length c3; simpa using this
    step with coordinator_dot_spec L weights hwg col1 c2 (by rw [hcl1]; omega) sv (by rw [hsv, hwl]; exact servedN_le _ _ _) out j1
      (by rw [hol, hsv, hgv]; omega) as ⟨out1, o1, o2⟩
    refine ⟨_, rfl, o1, ?_, ?_, hcl1, c2⟩
    · rw [o2, j2, List.range_succ, List.flatMap_append, hsv, hgv]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      congr 2
      funext q
      congr 1
      rw [c3]; unfold colAt tellsAt; rw [hgv]
    · rw [c1]; congr 1; funext i
      rw [toldCount_succ _ _ _ _ _ _ _ hk', ← hgk]
      unfold tellsAt; rw [← hgv]; omega
  · rintro it it' ⟨out, nx', cl⟩ en ⟨j1, j2, j3, j4, j5⟩
    simp only [packed.sums.Layout.sums_loop1.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, j1, ?_⟩
    rw [j2]
    have : (alloc.vec.Vec.len o).val = O.length := by simp [hOl]
    rw [this]
end Refine.MoulinMajorityFull.Packed
