import Refine.SeedEngineFirm.Proof.HonestSearch.LevelsFold
import Refine.SeedEngineFirm.Proof.Dispute.Entries
/-! # The sums of X, Y and Z give the values of a true preparer -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Batch.Check.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open seed_engine.firm.dispute
open Common (Bytes)
open Honest.Track (Sited)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {v : View R} {len : ℕ} {o : Own R} {log : ℕ → ℕ → Bytes} {W : Walk R}

/-- The point on a lane, and the sum of terms on such points. -/
def pointOn (C : Dead R T) (v : View R) : At → R
  | .lane w i => point C v.toSeen w i
  | .carried _ => 0
def termSum (C : Dead R T) (v : View R) (l : List (At × R)) : R := (l.map fun t => t.2 * pointOn C v t.1).sum
theorem termSum_append (a b : List (At × R)) : termSum C v (a ++ b) = termSum C v a + termSum C v b := by simp [termSum]
theorem termSum_flat {α : Type} (l : List α) (f : α → List (At × R)) : termSum C v (l.flatMap f) = (l.map fun a => termSum C v (f a)).sum := flat_sum ..
theorem termSum_range (n : ℕ) (f : ℕ → At × R) : termSum C v ((List.range n).map f) = ∑ i ∈ range n, (f i).2 * pointOn C v (f i).1 := by
  rw [termSum, List.map_map]; exact range_sum ..
theorem whole_lanes {S : Sum R} (h : ∀ t ∈ S.terms, ∃ w i, t.1 = .lane w i) : whole C v o S = termSum C v S.terms := by
  have : ∀ l : List (At × R), (∀ t ∈ l, ∃ w i, t.1 = .lane w i) →
      (l.mapM fun a => (value C v o a.1).map (a.2 * ·)) = some (l.map fun t => t.2 * pointOn C v t.1) := fun l hl => by
    induction l with
    | nil => rfl
    | cons a l ih =>
      obtain ⟨w, i, e⟩ := hl a (.head _)
      rw [List.mapM_cons, ih fun t m => hl t (.tail _ m), List.map_cons, e]; rfl
  rw [whole, part, range'_all, this _ h]; rfl
theorem point_there {w : ℕ} (t : (v.x.points w).There) (i : ℕ) : point C v.toSeen w i = C.lane (node v.P w).ring (v.x.points w) i := by
  unfold point; split <;> simp [t]
/-- The entries of a list from place a on, each times its factor. -/
def weighAt (ρ : ℕ → R) (a : ℕ) (l : List R) : R := ∑ k ∈ range l.length, ρ (a + k) * l.getD k 0
theorem weighAt_append (ρ : ℕ → R) (a : ℕ) (l m : List R) : weighAt ρ a (l ++ m) = weighAt ρ a l + weighAt ρ (a + l.length) m := by
  rw [weighAt, List.length_append, sum_range_add]
  exact congrArg₂ _ (sum_congr rfl fun k hk => by rw [List.getD_append _ _ _ _ (mem_range.1 hk)])
    (sum_congr rfl fun k _ => by rw [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left, add_assoc])
theorem weighAt_range (ρ : ℕ → R) (a n : ℕ) (f : ℕ → R) : weighAt ρ a ((List.range n).map f) = ∑ k ∈ range n, ρ (a + k) * f k := by
  rw [weighAt, List.length_map, List.length_range]
  exact sum_congr rfl fun k hk => by rw [getD_range_map, if_pos (mem_range.1 hk)]
theorem weighAt_turn {α : Type} (ρ : ℕ → R) (size : α → ℕ) (g : α → ℕ → List (At × R)) (F : α → List R) : ∀ (l : List α) (a : ℕ),
    (∀ x ∈ l, (F x).length = size x ∧ ∀ a, termSum C v (g x a) = weighAt ρ a (F x)) → termSum C v (inTurn size g a l) = weighAt ρ a (l.flatMap F)
  | [], _, _ => by simp [inTurn, termSum, weighAt]
  | x :: l, a, h => by
    rw [inTurn, termSum_append, List.flatMap_cons, weighAt_append, (h x (.head _)).2, (h x (.head _)).1, weighAt_turn ρ size g F l _ fun y m => h y (.tail _ m)]
theorem side_raw (left : Bool) (s : ℕ) : let m := lines C v; let g := ((prods s False m).map wideAt).sum; let n := ((prods s True m).map wideAt).sum
    let D := ((dotsOf C s m).map dotSize).sum; let ρ := reach C v g (n + D + 1)
    side C v left s = ⟨inTurn wideAt (prodTerms C left ρ) 0 (prods s False m) ++ inTurn wideAt (prodTerms C left ρ) g (prods s True m) ++
      inTurn dotSize (dotTerms C v left ρ) (g + n) (dotsOf C s m) ++
      (if left then (Slots.lastsIn v.t s).map fun a => (At.lane a.mask.val 0, ρ (g + (n + D))) else []), 0⟩ := by
  dsimp only
  rw [← inTurn_zip, ← inTurn_zip, ← inTurn_zip]
  delta wideAt dotSize prods dotsOf prodTerms dotTerms dotEntry
  simp only [side, List.map_append, List.map_flatMap, List.map_map, apply_ite (List.map _), List.map_nil, Function.comp_def, one_mul]
theorem mem_inTurn {α β : Type} {size : α → ℕ} {g : α → ℕ → List β} {y} : ∀ {l : List α} {a}, y ∈ inTurn size g a l → ∃ x n, y ∈ g x n
  | _ :: _, _, m => (List.mem_append.1 m).elim (fun k => ⟨_, _, k⟩) mem_inTurn
theorem side_lanes (left : Bool) (s : ℕ) : ∀ t ∈ (side C v left s).terms, ∃ w i, t.1 = .lane w i := fun t m => by
  rw [side_raw] at m
  simp only [List.mem_append] at m
  rcases m with ((m | m) | m) | m
  · obtain ⟨_, _, m⟩ := mem_inTurn m; obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact ⟨_, _, rfl⟩
  · obtain ⟨_, _, m⟩ := mem_inTurn m; obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact ⟨_, _, rfl⟩
  · obtain ⟨_, _, m⟩ := mem_inTurn m
    obtain ⟨_, -, m⟩ := List.mem_flatMap.1 m
    obtain ⟨_, -, m⟩ := List.mem_flatMap.1 m
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 m
    exact ⟨_, _, rfl⟩
  · split at m
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact ⟨_, _, rfl⟩
    · cases m
/-- The entries of a product, and those of a dot. -/
def prodEntries (v : View R) (left : Bool) (a : Weighed R × Wire × Wire) : List R := (List.range (wideAt a)).map fun i =>
  if left then rowWeight a.1.1 a.1.2 i * entry a.1.1 a.1.2.1 (v.x.points a.2.1.val) i else entry a.1.1 a.1.2.1 (v.x.points a.2.2.val) i
def dotEntries (C : Dead R T) (v : View R) (left : Bool) (a : List R × Dot) : List R :=
  if left then joinedLeft a.2 a.1 (C.lanes (v.x.points a.2.left.wire.val)) else joinedRight C.basis a.2 (C.lanes (v.x.points a.2.right.wire.val))
theorem dot_terms (left : Bool) (ρ : ℕ → R) (a : List R × Dot) (h : ∀ u ∈ [a.2.left, a.2.right], (∀ i, point C v.toSeen u.wire.val i =
    (C.lanes (v.x.points u.wire.val)).getD i 0) ∧ (C.lanes (v.x.points u.wire.val)).length = (node v.P u.wire.val).count.val) (first : ℕ) :
    termSum C v (dotTerms C v left ρ a first) = weighAt ρ first (dotEntries C v left a) := by
  obtain ⟨k1, k2⟩ := h (if left then a.2.left else a.2.right) (by split <;> simp)
  have e : dotEntries C v left a = (List.range (a.2.inner.val * a.2.outer.val)).map fun n => ∑ r ∈ range (if left then a.2.rows else a.2.cols).val,
      (if left then a.1.getD (r * a.2.outer.val + n % a.2.outer.val) 0 else C.basis ^ r) *
        sideLane (C.lanes (v.x.points (if left then a.2.left else a.2.right).wire.val)) (if left then a.2.left else a.2.right) a.2.outer.val r
          (n / a.2.outer.val) (n % a.2.outer.val) := by cases left <;> rfl
  rw [e, weighAt_range, dotTerms, termSum_flat, range_sum, sum_mul_range, sum_mul_range]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  have hb := mem_range.1 hb
  simp only [dotEntry, (Dots.split_div hb).1, (Dots.split_div hb).2, sideLane, k2]
  rw [sum_congr rfl fun i hi => by rw [(Dots.split_div (mem_range.1 hi)).1, (Dots.split_div (mem_range.1 hi)).2]]
  cases Batch.entryOf _ _ r b with
  | none => simp [termSum]
  | some e =>
    rw [Option.toList_some, List.flatMap_singleton, termSum_range]
    exact sum_congr rfl fun i _ => by simp only [pointOn, k1, Option.elim_some, add_assoc]; ring
variable (h : Honestly C I v len o log)
include h
/-- The lanes of a wire of a line. -/
theorem small_point {a} (m : a ∈ smallLines C v) {w c} (hw : IsWire v.P w a.1.ring c) (t : (v.x.points w).There) (i : ℕ) :
    point C v.toSeen w i = entry (C.on a.1) a.1 (v.x.points w) i := by
  rw [point_there t, hw.2.1, Dead.lane, if_neg (h.laws.narrow _ (h.small_line m).2.1).1, entry, if_pos (show a.1.ring = (C.on a.1).small from rfl)]; rfl
theorem whole_point {K : Line} (r : K.ring = C.whole) {w c} (hw : IsWire v.P w K.ring c) (t : (v.x.points w).There) (i : ℕ) :
    point C v.toSeen w i = entry C.toChecks K (v.x.points w) i := by
  rw [point_there t, hw.2.1, Dead.lane, if_pos (r ▸ h.laws.shape.2.2.2.2.2.2.2.1), entry, if_neg (r ▸ h.laws.unshifted.1.symm)]
theorem Honestly.whole_line {a} (m : a ∈ wholeLines C v) : a.1.ring = C.whole ∧ Slots.LineOk v.P a.1 ∧ a.1.dot = none ∧ a.1.parts.val = [] ∧
    ∀ w ∈ formWires a.1.form ++ nats a.1.wire.toList, (v.x.points w).There := by
  obtain ⟨_, _, S⟩ := h.sited
  obtain ⟨i, -, e, mi, r, ok, d, p, st⟩ := Honest.Track.whole_facts S h.ht m
  obtain ⟨t1, t2, -⟩ := h.faithful.there.1.2 i mi
  rw [← e] at t1 t2
  refine ⟨r, ok, d, p, fun w mw => (List.mem_append.1 mw).elim (fun k => t1 w (by simp [Batch.reads, k])) fun k => ?_⟩
  obtain ⟨b, mb, rfl⟩ := List.mem_map.1 k
  exact t2 b (by simpa using mb)
theorem parts_of (s : ℕ) : prods s False (lines C v) = ((smallLines C v).filter (inSlot s)).flatMap (fun a => a.1.form.products.val.map ((C.on a.1, a), ·)) ∧
    prods s True (lines C v) = ((wholeLines C v).filter (inSlot s)).flatMap (fun a => a.1.form.products.val.map ((C.toChecks, a), ·)) ∧
    dotsOf C s (lines C v) = ((smallLines C v).filter (inSlot s)).flatMap fun a => a.1.dot.toList.map fun d => (a.2, asRead d C.pack) := by
  have a1 : ∀ a ∈ (smallLines C v).filter (inSlot s), ¬ IsWhole a.1.ring := fun a m => (h.laws.narrow _ (h.small_line (List.mem_filter.1 m).1).2.1).1
  have a2 : ∀ a ∈ (wholeLines C v).filter (inSlot s), IsWhole a.1.ring ∧ a.1.dot = none := fun a m =>
    let k := h.whole_line (List.mem_filter.1 m).1; ⟨k.1 ▸ h.laws.shape.2.2.2.2.2.2.2.1, k.2.2.1⟩
  simp only [prods, dotsOf, lines_split, List.filter_append, List.filter_map, List.flatMap_append, List.filterMap_append, List.flatMap_map,
    List.filterMap_map, Function.comp_def]
  generalize (smallLines C v).filter (inSlot s) = x at a1
  generalize (wholeLines C v).filter (inSlot s) = y at a2
  refine ⟨?_, ?_, ?_⟩
  · rw [(List.filter_eq_self (l := x)).2 fun a m => by simpa using a1 a m, (List.filter_eq_nil_iff (l := y)).2 fun a m => by
      simpa using (a2 a m).1, List.flatMap_nil, List.append_nil]
  · rw [(List.filter_eq_nil_iff (l := x)).2 fun a m => by simpa using a1 a m, (List.filter_eq_self (l := y)).2 fun a m => by
      simpa using (a2 a m).1, List.flatMap_nil, List.nil_append]
  · rw [(List.filterMap_eq_nil_iff (l := y)).2 fun a m => by simp [(a2 a m).2], List.append_nil, List.filterMap_eq_flatMap_toList]
    exact List.flatMap_congr fun a _ => by cases a.1.dot <;> rfl
theorem prod_terms (left : Bool) (ρ : ℕ → R) (s : ℕ) (w : Prop) (hw : w = False ∨ w = True) {a} (m : a ∈ prods s w (lines C v)) (first : ℕ) :
    termSum C v (prodTerms C left ρ a first) = weighAt ρ first (prodEntries v left a) := by
  have key : a.1.2.1.dot = none ∧ a.1.2.1.count.val ≤ wideAt a ∧ ∀ u ∈ [a.2.1, a.2.2], ∀ i, point C v.toSeen u.val i =
      entry a.1.1 a.1.2.1 (v.x.points u.val) i ∧ (a.1.2.1.count.val ≤ i → i < wideAt a → entry a.1.1 a.1.2.1 (v.x.points u.val) i = 0) := by
    rcases hw with rfl | rfl
    · rw [(parts_of h s).1] at m
      obtain ⟨l, ml, m⟩ := List.mem_flatMap.1 m
      obtain ⟨p, mp, rfl⟩ := List.mem_map.1 m
      have ml := (List.mem_filter.1 ml).1
      obtain ⟨-, -, ok, -, ⟨_, -, f⟩, t, -⟩ := h.small_line ml
      have k := Slots.pair_mem mp
      have n := h.pair_len ml mp
      refine ⟨by by_contra c; obtain ⟨d, e⟩ := Option.ne_none_iff_exists'.1 c; simp [(ok.2.1 d e).2.2.2.1] at mp,
        (le_mul_upto _ h.laws.pack.2.1).trans (width_small h ml).ge, fun u mu i => ?_⟩
      rcases List.mem_pair.1 mu with rfl | rfl
      · exact ⟨small_point h ml (f.2.2 _ k.1) (t _ (by simp [k.1])) i, fun c _ => List.getD_eq_default _ _ (by simpa [Field.on, n.1] using c)⟩
      · exact ⟨small_point h ml (f.2.2 _ k.2) (t _ (by simp [k.2])) i, fun c _ => List.getD_eq_default _ _ (by simpa [Field.on, n.2] using c)⟩
    · rw [(parts_of h s).2.1] at m
      obtain ⟨l, ml, m⟩ := List.mem_flatMap.1 m
      obtain ⟨p, mp, rfl⟩ := List.mem_map.1 m
      have ml := (List.mem_filter.1 ml).1
      obtain ⟨r, ok, d, -, t⟩ := h.whole_line ml
      have k := Slots.pair_mem mp
      have f : ∀ w ∈ formWires l.1.form, IsWire v.P w l.1.ring l.1.count.val := by
        have := ok.2.2.2
        split at this
        exacts [this.2.1.2.2, by simp [this.2.1] at mp]
      refine ⟨d, (width_whole h ml).ge, fun u mu i => ⟨?_, fun c c' => absurd ((width_whole h ml) ▸ c') (not_lt.2 c)⟩⟩
      rcases List.mem_pair.1 mu with rfl | rfl
      exacts [whole_point h r (f _ k.1) (t _ (by simp [k.1])) i, whole_point h r (f _ k.2) (t _ (by simp [k.2])) i]
  obtain ⟨d, le, k⟩ := key
  rw [prodTerms, termSum_range, prodEntries, weighAt_range, ← sum_subset (range_subset_range.2 le) fun i hi ni => by
    have c : a.1.2.1.count.val ≤ i := by simpa using ni
    cases left <;> simp [(k a.2.2 (by simp) i).2 c (mem_range.1 hi), (k a.2.1 (by simp) i).2 c (mem_range.1 hi)]]
  refine sum_congr rfl fun i _ => ?_
  cases left <;> simp only [pointOn, factor, d, Option.elim_none, (k a.2.1 (by simp) i).1, (k a.2.2 (by simp) i).1, if_true, Bool.false_eq_true, if_false] <;> ring
/-- **The sums of X and Y** give the last entries. -/
theorem side_true (left : Bool) {a} (ha : a ∈ v.t.lasts.val) : whole C v o (side C v left a.slot.val) =
    (if left then o.replay.x else o.replay.y).getD a.slot.val 0 := by
  obtain ⟨hs, hm, -⟩ := h.ht.lasts.2.2.2 a ha
  have h0 : v.t.blocks.val ≠ [] := fun e => by rw [h.ht.lasts.2.1 e] at ha; cases ha
  obtain ⟨p1, p2, p3⟩ := parts_of h a.slot.val
  set p := if left then slotClaim C v a.slot.val else turned (slotClaim C v a.slot.val)
  have e1 : p.xs = (prods a.slot.val False (lines C v)).flatMap (prodEntries v left) := by
    rw [p1, List.flatMap_assoc]
    cases left <;> simp only [p, turned, Slots.claim, if_neg h0, if_true, Bool.false_eq_true, if_false, List.flatMap_map] <;> rfl
  have e2 : p.xw = (prods a.slot.val True (lines C v)).flatMap (prodEntries v left) ++ ((dotsOf C a.slot.val (lines C v)).flatMap (dotEntries C v left) ++
      [if left then Slots.head C.toField v.x a.mask else 0]) := by
    rw [p2, p3, List.flatMap_assoc, List.flatMap_assoc]
    cases left <;> simp only [p, turned, first_whole h, lasts_in h ha, if_true, Bool.false_eq_true, if_false, List.flatMap_map] <;> rfl
  have lp : ∀ x, (prodEntries v left x).length = wideAt x := fun x => by simp [prodEntries]
  have ld : ∀ x, (dotEntries C v left x).length = dotSize x := fun x => by cases left <;> simp [dotEntries, joinedLeft, joinedRight, dotSize]
  have fold : (if left then o.replay.x else o.replay.y).getD a.slot.val 0 = (folded C v p v.t.levels.val.length).xw.getD 0 0 := by
    obtain ⟨-, k1, k2, -⟩ := (replay_stage h.faithful).1 _ hs
    obtain ⟨⟨-, a2⟩, ⟨-, b2⟩, -⟩ := stage_folded a.slot.val (first_lengths h _).1 (first_lengths h _).2 v.t.levels.val.length
    cases left
    exacts [k2.trans (by rw [b2]; rfl), k1.trans (by rw [a2]; rfl)]
  rw [fold, folded_reach, whole_lanes, side_raw]
  · have l1 : p.xs.length = ((prods a.slot.val False (lines C v)).map wideAt).sum := by rw [e1, List.length_flatMap]; simp only [lp]
    have l2 : p.xw.length = ((prods a.slot.val True (lines C v)).map wideAt).sum + ((dotsOf C a.slot.val (lines C v)).map dotSize).sum + 1 := by
      rw [e2]; simp only [List.length_append, List.length_flatMap, lp, ld, List.length_singleton, add_assoc]
    simp only [termSum_append, ← l1, ← l2]
    generalize reach C v p.xs.length p.xw.length = ρ
    rw [weighAt_turn ρ _ _ (prodEntries v left) _ _ fun x m => ⟨lp x, prod_terms h left ρ _ _ (.inl rfl) m⟩,
      weighAt_turn ρ _ _ (prodEntries v left) _ _ fun x m => ⟨lp x, prod_terms h left ρ _ _ (.inr rfl) m⟩,
      weighAt_turn ρ _ _ (dotEntries C v left) _ _ fun x m => ⟨ld x, dot_terms left ρ x ?_⟩]
    · rw [← List.length_append, show ∑ k ∈ range (p.xs ++ p.xw).length, ρ k * (p.xs ++ p.xw).getD k 0 = weighAt ρ 0 (p.xs ++ p.xw) by simp [weighAt],
        weighAt_append, zero_add, e2, weighAt_append, weighAt_append, ← e1, lasts_in h ha]
      simp only [List.length_flatMap, lp, ld, add_assoc, add_right_inj]
      cases left <;> simp [termSum, weighAt, pointOn, point_there (h.faithful.there.1.1 a ha), hm.2.1, Dead.lane, h.laws.shape.2.2.2.2.2.2.2.1, Slots.head]
    · rw [p3] at m
      obtain ⟨l, ml, m⟩ := List.mem_flatMap.1 m
      obtain ⟨d, md, rfl⟩ := List.mem_map.1 m
      have ml := (List.mem_filter.1 ml).1
      have ed : l.1.dot = some d := by simpa using md
      obtain ⟨-, -, ok, -, -, -, td⟩ := h.small_line ml
      obtain ⟨⟨-, -, -, -, sl⟩, sr, -⟩ := ok.2.1 d ed
      have : ∀ u ∈ [d.left, d.right], (∀ i, point C v.toSeen u.wire.val i = (C.lanes (v.x.points u.wire.val)).getD i 0) ∧
          (C.lanes (v.x.points u.wire.val)).length = (node v.P u.wire.val).count.val := fun u mu => ⟨fun i => (small_point h ml (c := (node v.P u.wire.val).count.val) (by
            rcases List.mem_pair.1 mu with rfl | rfl
            exacts [⟨sl.1, sl.2.1, rfl⟩, ⟨sr.1, sr.2.1, rfl⟩]) (td d ed u mu).1 i).trans (by simp [entry, Field.on]), (td d ed u mu).2⟩
      intro u mu
      refine this u ?_
      unfold asRead at mu
      split at mu <;> simp_all [swapped, or_comm]
  · exact side_lanes left _

end Refine.SeedEngineFirm.Dispute
