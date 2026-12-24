import Refine.Seed.Proof.BatchTop.RareInj
import Refine.Seed.Proof.SessionTop.RareBack

/-! # Heads, parts and lists of slices read back in the game -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.BatchTop.Proof.Cells

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Batch Refine.Seed.BatchTop
open _root_.Seed.Phase (Plan Member Body Ctx Step Inbox Got Post Part Dealing Host Scene Ranks active nameOf runOf frameOf
  countedOf context view catchUp recorded seedsIn keyPair trueDeal trueSlices)
open _root_.Seed.Phase.Real (In)
open _root_.Refine.Seed.Session (parties present packF unpackF)
open _root_.Refine.Seed.SessionTop (Posts Vk Msg Head ofBlock toBlock tabled)
open _root_.Refine.Seed.SessionTop.Proof.Cells (Dec Hit withVals)

variable {st : setup.Setup} {G : Given st}

open _root_.Refine.Seed.Batch.Proof (Many Formed)
open _root_.Refine.Seed.SessionTop (ctBytes Block)
open _root_.Refine.Seed.SessionTop.Proof.Cells.Back (packF_lt bytesOf_lt ofBlock_lt ofBlock_length toBlock_ofBlock opt_lt)
open _root_.Refine.Seed.Session (following)
variable {h : In (frame G).toCore Dig → Dig} {T : Posts} {known : List (Part F (τ G))} {m m' : Member F (τ G)} {j : F}

/-- A head from digests and a body of bytes reads back if the body and the digests do. -/
theorem assemble (hs : SetupOk st) {o : Post F (τ G)} {s : Step} (hl : m'.last = some s) (ds : List Dig) (body : List ℕ)
    (e1 : (partsOf m' o).map (reading h T (made o ++ known) m).S.part = ds)
    (e2 : bodyBytes st (proc G j) (bare m') (postDown o).2.1 = body)
    (h1 : ds = [] ∨ ds.length = st.n.val ∧ number s ∈ [18, 20, 25]) (h2 : ∀ v ∈ body, v < 256) (h3 : body.length < 2 ^ 40)
    (h4 : ∀ (r : Member F (τ G)) (a : Dig), (s = .deal ∨ s = .state → r.out = m'.out) →
      (s = .gatherKeys → r.squares.getD 0 = m'.squares.getD 0) → bodyAt h r s j ⟨a, ds, body, [], none, false⟩ = o.2.1) :
    Back h T known m j m' o s := by
  have n := hs.2.1
  have dl : ds.length ≤ 128 := by rcases h1 with k | k; simp [k]; omega
  have e : headOf h T known m j m' o = [number s, ds.length] ++ ds.flatMap Log.bytesOf ++ body := by
    rw [headOf, Log.headOf, e2, ← e1, List.length_map, List.flatMap_map,
      Nat.mod_eq_of_lt (by rw [← e1, List.length_map] at dl; omega), last, show (bare m').last = m'.last from rfl, hl]
    rfl
  obtain ⟨f1, f2, f3, f4⟩ := Batch.Proof.formed_head st.n.val (number s) ds body (h1.imp (congrArg _) (·.1))
  unfold Back
  rw [e]
  refine ⟨fun v hv => ?_, ?_, rfl, f1, h1.symm.imp (·.2) fun k => f2.trans (congrArg _ k), fun r x a b c d => ?_⟩
  · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hv
    rcases hv with ((rfl | rfl) | ⟨d, -, k⟩) | k
    · cases s <;> decide
    · omega
    · exact bytesOf_lt d v k
    · exact h2 v k
  · rw [List.length_append, List.length_append, Log.Proof.flat_length]
    simp only [List.length_cons, List.length_nil]
    omega
  · rw [f2, f3] at c
    rw [f2, f4] at d
    refine Eq.trans ?_ (h4 r x.id a b)
    unfold bodyAt
    rw [Batch.Proof.body_congr (x := x) (y := ⟨x.id, ds, body, [], none, false⟩) rfl c d]

/-! ## Parts -/
theorem point_back (a : ℕ) (κ : Bool) (y : _root_.Seed.Phase.Point F (types st)) :
    (unpackF (packF (pointList (len st κ a) y)) (len st κ a + 36)).map (pointOf st (len st κ a)) =
      some (cut a κ y.1, y.2) := by
  have k := Nat.le_succ_of_le (Batch.Proof.len_le (st := st) κ a)
  rw [Batch.Proof.unpackF_packF' (Batch.Proof.pointList_length k y), Option.map_some,
    ← Batch.Proof.pointOf_pointList k (cut a κ y.1, y.2) fun c hc => if_neg (not_lt.2 hc)]
  congr 2
  unfold pointList
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_take, List.length_ofFn] at h1
  simp only [List.getElem_take, List.getElem_ofFn]
  exact (if_pos (by dsimp only; omega)).symm
theorem point_length (a : ℕ) (κ : Bool) (y : _root_.Seed.Phase.Point F (types st)) :
    (packF (pointList (len st κ a) y)).length = packedLen (len st κ a + 36) := by
  rw [Session.Proof.packF_length, Batch.Proof.pointList_length (Nat.le_succ_of_le (Batch.Proof.len_le κ a))]
/-- The bytes of a part hold the part without the places that the code does not send. -/
theorem parsed_bytes (a : ℕ) (x : Block 1568) {r : Bool → Option (_root_.Seed.Phase.Point F (types st))}
    (hr : r false = none → r true = none) :
    partBytes a (some (ofBlock x, r)) ≠ [] ∧ parsed G a (partBytes a (some (ofBlock x, r))) = some (cutPart a (some x, r)) := by
  have lx := ofBlock_length x
  have tb (u : List ℕ) : toBlock 1568 (ofBlock x ++ u) = x := by
    refine Eq.trans (funext fun i => ?_) (toBlock_ofBlock x)
    unfold toBlock
    rw [List.getD_append _ _ _ _ (by rw [lx]; exact i.isLt)]
  have p0 (κ : Bool) : 0 < packedLen (len st κ a + 36) := by unfold packedLen; omega
  have p1 := p0 false
  have p2 := p0 true
  rw [partBytes, if_pos lx]
  refine ⟨fun e => by have := congrArg List.length e; rw [List.length_append, lx] at this; simp at this, ?_⟩
  unfold parsed cutPart
  rcases e0 : r false with _ | u
  · simp only [List.flatMap_cons, List.flatMap_nil, e0, hr e0, Option.map_none, Option.getD_none, List.append_nil]
    rw [if_pos lx, toBlock_ofBlock]
    exact congrArg (fun y => some (some x, y)) (funext fun κ => by cases κ <;> simp [e0, hr e0])
  have l0 := point_length a false u
  rcases e1 : r true with _ | v
  · simp only [List.flatMap_cons, List.flatMap_nil, e0, e1, Option.map_none, Option.getD_none, List.append_nil,
      Option.map_some, Option.getD_some]
    rw [if_neg (by rw [List.length_append, lx, l0]; omega), if_pos (by rw [List.length_append, lx, l0]), tb]
    simp only [Bool.false_eq_true, if_false, Nat.add_zero]
    rw [List.drop_left' lx, List.take_of_length_le l0.le, point_back]
    exact congrArg (fun y => some (some x, y)) (funext fun κ => by cases κ <;> simp [e0, e1])
  have l1 := point_length a true v
  have r0 : ((ofBlock x ++ (packF (pointList (len st false a) u) ++ packF (pointList (len st true a) v))).drop 1568).take
      (packedLen (len st false a + 36)) = packF (pointList (len st false a) u) := by
    rw [List.drop_left' lx, List.take_left' l0]
  have r1 : ((ofBlock x ++ (packF (pointList (len st false a) u) ++ packF (pointList (len st true a) v))).drop
      (1568 + packedLen (len st false a + 36))).take (packedLen (len st true a + 36)) = packF (pointList (len st true a) v) := by
    rw [← List.drop_drop, List.drop_left' lx, List.drop_left' l0, List.take_of_length_le l1.le]
  simp only [List.flatMap_cons, List.flatMap_nil, e0, e1, List.append_nil, Option.map_some, Option.getD_some]
  rw [if_neg (by simp only [List.length_append, lx, l0, l1]; omega),
    if_neg (by simp only [List.length_append, lx, l0, l1]; omega), if_pos, tb]
  · refine congrArg (fun y => some (some x, y)) (funext fun κ => ?_)
    cases κ
    · simp only [Bool.false_eq_true, if_false, Nat.add_zero, r0, e0, Option.map_some]
      exact point_back ..
    · simp only [if_true, r1, e1, Option.map_some]
      exact point_back ..
  · refine ⟨by simp only [List.length_append, lx, l0, l1]; omega, fun κ => ?_⟩
    cases κ
    · simp only [Bool.false_eq_true, if_false, Nat.add_zero, r0]
      rw [point_back]; rfl
    · simp only [if_true, r1]
      rw [point_back]; rfl
/-- The bytes of a part that a round makes stand for this part. -/
theorem partUp_made {a : ℕ} {L : List (Part F (τ G))} {x : Block 1568} {r} (hr : r false = none → r true = none)
    (hp : (some x, r) ∈ L) (hL : ∀ p ∈ L, ∀ p' ∈ L, cutPart a p = cutPart a p' → p = p') :
    partUp (L ++ known) a (partBytes a (some (ofBlock x, r))) = some (some x, r) := by
  obtain ⟨k1, k2⟩ := parsed_bytes (G := G) a x hr
  rw [partUp, if_neg k1, k2, Option.map_some, Option.getD_some, List.find?_append]
  generalize hc : cutPart a (some x, r) = u
  rcases e : L.find? (cutPart a · = u) with _ | p
  · exact absurd (decide_eq_true hc) (List.find?_eq_none.1 e _ hp)
  · have k := List.find?_some e
    rw [Option.some_or, Option.getD_some,
      hL p (List.mem_of_find?_eq_some e) _ hp ((of_decide_eq_true k).trans hc.symm)]

/-! ## Lists of slices -/
/-- The digest that the code gives the bytes of a slice. -/
def sliceDig (h : In (frame G).toCore Dig → Dig) (o : Option (Columns st → F)) : Dig :=
  o.elim (h (.part none)) fun z => h (.slice (some z))
theorem part_slice {K : List (Part F (τ G))} (h1 : m.last ≠ some .join) (h2 : m.last ≠ some .deal)
    (h3 : m.last ≠ some .reveal) {w : ℕ} (hw : w = if m.went then keysWidth (st := st) (m.squares.getD 0) else width st)
    (h0 : 0 < w) (hle : w ≤ width st) (o : Option (Columns st → F)) (hz : ∀ z ∈ o, ∀ c, w ≤ c.val → z c = 0) :
    (reading h T K m).S.part (sliceBytes w o) = sliceDig h o := by
  rcases o with _ | z
  · exact Twins.part_nil
  have u := Batch.Proof.unpack_sliceBytes hle z
  show h (partIn K m _) = _
  unfold partIn
  dsimp only
  rw [if_neg (by
    rintro (k | k | k)
    · rw [k, Session.Proof.Params.unpackF_nil h0] at u; cases u
    · exact h1 k
    · exact h2 k), if_neg h3, ← hw, u, Option.elim_some, Batch.Proof.columns_take z (hz z rfl)]
  rfl
variable (hm : (marks h).Nodup) {sl : F → Option (Columns st → F)}
  (hz : ∀ l, ∀ z ∈ sl l, h (.slice (some z)) ∉ (marks h).take 3)
include hm hz
theorem sliceUp_dig (l : F) : sliceUp h (sliceDig h (sl l)) = h (.slice (sl l)) ∧
    sliceDig h (sl l) ≠ h (.part (some (failing G))) := by
  simp only [marks, List.nodup_cons, List.mem_cons, not_or] at hm
  rcases e : sl l with _ | z
  · exact ⟨if_pos (.inl rfl), hm.1.1⟩
  · have := hz l z e
    simp only [marks, List.take_succ_cons, List.take_zero, List.mem_cons, List.not_mem_nil, or_false, not_or] at this
    exact ⟨(if_neg (not_or.2 ⟨this.1, this.2.1⟩)).trans (if_neg this.2.2), this.2.1⟩
variable (hs : SetupOk st) (ho : ∀ l ∉ parties st, sl l = none)
include hs ho
omit hm hz in
theorem digests_back : digestsOf (plain h) st ((parties st).map fun l => sliceDig h (sl l)) = fun l => sliceDig h (sl l) :=
  Batch.Proof.digestsOf_map hs fun l k => by rw [ho l k]; rfl
theorem spread_back (r : Member F (τ G)) (a : Dig) :
    bodyAt h r .spread j ⟨a, (parties st).map fun l => sliceDig h (sl l), [], [], none, false⟩ =
      .spread fun l => h (.slice (sl l)) := by
  unfold bodyAt
  rw [Batch.Proof.spread_fst (by rw [List.length_map, Session.Proof.parties_length]), digests_back hs ho]
  simp only [ne_eq, not_true, and_false, if_false, bodyUp]
  refine congrArg Body.spread (funext fun l => ?_)
  split
  · rename_i k; rw [ho l fun u => k (List.mem_toFinset.2 u)]
  · rw [if_neg]
    · exact (sliceUp_dig hm hz l).1
    · rintro ⟨-, k | ⟨l', -, k⟩⟩
      · cases k
      · exact (sliceUp_dig hm hz l').2 (Sum.inl.inj k)
theorem keys_back (r : Member F (τ G)) (a : Dig) :
    bodyAt h r .spreadKeys j ⟨a, (parties st).map fun l => sliceDig h (sl l), [], [], none, false⟩ =
      .spreadKeys (some fun l => h (.slice (sl l))) := by
  unfold bodyAt
  simp only [bodyOf]
  rw [if_neg (fun k => by
    have := congrArg List.length k
    rw [List.length_map, Session.Proof.parties_length] at this
    have := hs.1
    simp_all), digests_back hs ho]
  simp only [bodyUp, Option.map_some]
  refine congrArg (fun y => Body.spreadKeys (some y)) (funext fun l => ?_)
  split
  · rename_i k; rw [ho l fun u => k (List.mem_toFinset.2 u)]
  · exact (sliceUp_dig hm hz l).1

end Refine.Seed.BatchTop.Proof.Cells
