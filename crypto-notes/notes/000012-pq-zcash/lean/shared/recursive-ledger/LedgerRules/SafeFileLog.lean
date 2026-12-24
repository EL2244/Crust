import LedgerRules.SafeTrace
/-! A duty of a history slot: fileC names only calls that the slot's own step and root evaluate on the chain.
    The slot runs over logging Ops on views with empty logs. Met by hGap, and by hQuad at two = false; InLog + FileLog tie all five lists. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Safe.CallTrace
open LedgerRules.ChainCircuits LedgerRules.ChainCircuits.PrunedWindows List
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {two : Bool}
abbrev upW (x : W) : TrW W := (x, [])
def upG (g : Nat × W × W) : Nat × TrW W × TrW W := (g.1, upW g.2.1, upW g.2.2)
def upV (v : View W) : View (TrW W) := ⟨v.pairs.map upG, upW v.root⟩
variable (o P) in
def FileLog (Hs : Hist) (fileC : List (View W) → List (Call W)) : Prop := ∀ vs s, Run o P Hs vs s → ∀ a ∈ fileC vs,
  ∃ n ≤ vs.length, ∃ t, Run (tro o) P Hs ((vs.map upV).take n) t ∧ a ∈ (Hs.root (tro o) t).2
/-- a slot whose root hashes nothing may list nothing -/
theorem FileLog.nil {Hs f vs s} (h : FileLog o P Hs f) (e : ∀ t, (Hs.root (tro o) t).2 = []) (r : Run o P Hs vs s) : f vs = [] :=
  eq_nil_iff_forall_not_mem.2 fun a m => let ⟨_, _, t, _, q⟩ := h vs s r a m; by rw [e t] at q; cases q
theorem run_take {V} [DecidableEq V] {o : Ops V} {Hs vs s} (r : Run o P Hs vs s) : ∀ n, ∃ t, Run o P Hs (vs.take n) t := by
  induction r with
  | nil => exact fun _ => ⟨_, by rw [take_nil]; exact .nil⟩
  | @snoc vs _ v _ r f e ih =>
    intro n; by_cases h : n ≤ vs.length
    · rw [take_append_of_le_length h]; exact ih n
    · rw [take_of_length_le (by simp; omega)]; exact ⟨_, .snoc r f e⟩
def Up (s : Win W) (t : Win (TrW W)) : Prop := t.s0 = s.s0.map upW ∧ t.s1 = s.s1.map upW ∧ t.s2 = s.s2.map upW
theorem has_up (l : List W) (x) : @List.contains _ instBEqOfDecidableEq (l.map upW) (upW x) = l.contains x := by rw [Bool.eq_iff_iff]; simp
theorem file_up {n} : ∀ (l : List (Nat × W × W)) {s t u}, Up s t → l.foldlM (Win.file P two n) s = .ok u →
    ∃ v, (l.map upG).foldlM (Win.file P two n) t = .ok v ∧ Up u v
  | [], _, _, _, h, e => by cases e; exact ⟨_, rfl, h⟩
  | g :: l, s, t, _, ⟨a, b, c⟩, e => by
    obtain ⟨x, p, e⟩ := bind_ok.1 e
    have : ∃ y, Win.file P two n t (upG g) = .ok y ∧ Up x y := by
      simp only [Win.file, upG, a, b, c, has_up] at p ⊢
      split at p <;> rename_i q <;> simp only [q, ite_true, ite_false] <;> obtain ⟨_, p1, p⟩ := bind_ok.1 p <;> obtain ⟨_, p2, p⟩ := bind_ok.1 p <;> cases p <;>
        exact ⟨_, bind_ok.2 ⟨_, p1, bind_ok.2 ⟨_, p2, rfl⟩⟩, by cases two <;> exact ⟨rfl, rfl, rfl⟩⟩
    obtain ⟨y, q, k⟩ := this; obtain ⟨v, r, z⟩ := file_up l k e
    exact ⟨v, bind_ok.2 ⟨y, q, r⟩, z⟩
theorem fits_up {Hs n} {v : View W} (f : Fits P Hs n v) : Fits P Hs n (upV v) :=
  ⟨f.1, by simpa [upV] using f.2.1, forall_mem_map.2 f.2.2⟩
theorem run_up_gap {K vs s} (r : Run o P (hGap P two K) vs s) : ∃ t, Run (tro o) P (hGap P two K) (vs.map upV) t ∧ Up s t := by
  induction r with
  | nil => exact ⟨_, .nil, rfl, rfl, rfl⟩
  | @snoc vs _ v _ _ f e ih =>
    obtain ⟨t, r, u⟩ := ih; obtain ⟨x, p, e⟩ := bind_ok.1 e; obtain ⟨y, q, a, b, c⟩ := file_up _ u p; cases e
    rw [map_append]
    refine ⟨_, .snoc r (by rw [length_map]; exact fits_up f) (by rw [length_map]; exact bind_ok.2 ⟨y, q, rfl⟩), ?_⟩
    split
    · exact ⟨b, c, rfl⟩
    · exact ⟨by split; rfl; exact a, b, c⟩
theorem runQuad_up {cv d m K vs s} (r : Run o P (hQuad P two cv d m K) vs s) : ∃ t, Run (tro o) P (hQuad P two cv d m K) (vs.map upV) t ∧ Up s.1 t.1 := by
  induction r with
  | nil => exact ⟨_, .nil, rfl, rfl, rfl⟩
  | @snoc vs s v _ _ f e ih =>
    obtain ⟨t, r, u⟩ := ih
    cases p : v.pairs.foldlM (Win.file P two vs.length) s.1 <;> simp only [hQuad, p, Except.map] at e <;> cases e
    obtain ⟨y, q, a, b, c⟩ := file_up _ u p
    rw [map_append]
    refine ⟨_, .snoc r (by rw [length_map]; exact fits_up f) (by rw [length_map]; exact congrArg (Except.map _) q), ?_⟩
    simp only [Win.roll]
    split
    · exact ⟨b, c, rfl⟩
    · exact ⟨by split; rfl; exact a, b, c⟩
theorem set_up (vs : List (View W)) (w) : setOf P two (vs.map upV) w = (setOf P two vs w).map upW := by
  simp only [ChainCircuits.setOf, zipIdx_map, flatMap_map, map_reverse, map_flatMap, map_filterMap, Prod.map, upV, filterMap_map, id]
  congr 2; funext x; congr 1; funext g
  simp only [Function.comp, upG, apply_ite (Option.map upW)]; rfl
theorem sort_up (l : List W) : sortW (tro o) (l.map upW) = (sortW o l).map upW := by
  have k : ∀ x (l : List W), insW (tro o) (upW x) (l.map upW) = (insW o x l).map upW := fun x l => by
    induction l with
    | nil => rfl
    | cons y r ih => simp only [map_cons, insW, ih]; show (if o.lt y x = true then _ else _) = _; split <;> rfl
  induction l with
  | nil => rfl
  | cons x r ih => exact (congrArg _ ih).trans (k x _)
theorem file_log (l : List W) (h : l.length < 2 ^ P.dF) : (fileRoot (tro o) P (l.map upW)).1 = fileRoot o P l ∧ oneC o P l ⊆ (fileRoot (tro o) P (l.map upW)).2 := by
  have e : gapLeaves (tro o) (l.map upW) = (gaps o (sortW o l)).map fun g => (o.H DomainTagNumber.gap [g.1, g.2], [(DomainTagNumber.gap, [g.1, g.2])]) := by
    rw [gapLeaves, sort_up, show gaps (tro o) ((sortW o l).map upW) = (gaps o (sortW o l)).map (Prod.map upW upW) by
      rw [gaps, gaps, ← zip_map, map_append]; rfl, map_map]; rfl
  have n : ∀ l : List W, (sortW o l).length = l.length := fun l => by
    have k : ∀ x (l : List W), (insW o x l).length = l.length + 1 := fun x l => by fun_induction insW o x l <;> simp_all
    induction l with
    | nil => rfl
    | cons x r ih => exact (k _ _).trans (congrArg _ ih)
  have := tree_log (o := o) DomainTagNumber.hn P.dF (gapLeaves (tro o) (l.map upW)) (by simp [e, gaps, n]; omega)
  rw [show (gapLeaves (tro o) (l.map upW)).map (·.1) = gapLeaves o l by rw [e, map_map]; rfl] at this
  refine ⟨this.1, Subset.trans (append_subset.2 ⟨fun _ m => mem_append_left _ ?_, subset_append_right ..⟩) this.2⟩
  obtain ⟨g, q, rfl⟩ := mem_map.1 m
  exact e ▸ mem_flatMap.2 ⟨_, mem_map_of_mem q, .head _⟩
theorem hGap_file (hP : P.Ok) {K ho hn hl} : FileLog o P (hGap P two K) (hGap_sound o two hP K ho hn hl).fileC := fun vs s r a m => by
  obtain ⟨x, lx, m⟩ := mem_flatMap.1 m
  obtain ⟨t, r', -⟩ := run_up_gap r
  have i := PrunedWindows.run_inv o two hP r
  obtain ⟨n, ln, rfl⟩ : ∃ n ≤ vs.length, P.x n = x := by
    have := Nat.le_of_lt_succ (mem_range.1 lx)
    have E : 0 < P.E := Nat.two_pow_pos _
    cases x with
    | zero => exact ⟨0, Nat.zero_le _, by simp [Par.x]⟩
    | succ x =>
      have : (x + 1) * P.E ≤ vs.length - 1 - P.lag := (Nat.le_div_iff_mul_le E).1 this
      have : 0 < (x + 1) * P.E := Nat.mul_pos x.succ_pos E
      exact ⟨(x + 1) * P.E + 1 + P.lag, by omega, by rw [Par.x, show (x + 1) * P.E + 1 + P.lag - 1 - P.lag = (x + 1) * P.E by omega, Nat.mul_div_cancel _ E]⟩
  obtain ⟨u, ru⟩ := run_take r' n
  refine ⟨n, ln, u, ru, ?_⟩
  rw [root_take _ two hP r' (by rwa [length_map]) ru, hrOf]
  have k := fun w => file_log (o := o) _ (set_lt o two hP i w)
  have := (tree_log (o := o) DomainTagNumber.hn (P.dH - P.lgE) ((filesAt P two (vs.map upV) (P.x n)).map (fileRoot (tro o) P)) (by
    have := x_lt hP (Nat.lt_of_le_of_lt ln i.len); simp [filesAt]; omega)).2
  refine this ((mem_append.1 m).elim (fun m => mem_append_left _ ?_) fun m => mem_append_right _ ?_)
  · obtain ⟨_, p, q⟩ := mem_flatMap.1 m; obtain ⟨w, p', rfl⟩ := mem_map.1 p
    exact mem_flatMap.2 ⟨_, mem_map_of_mem (mem_map_of_mem p'), set_up vs w ▸ (k w).2 q⟩
  · simp only [filesAt, map_map, Function.comp_def, set_up, k] at m ⊢; exact m
theorem node_log (ks : List W) : ∀ l p, (nodeQuad (tro o) (ks.map upW) l p).1 = nodeQuad o ks l p ∧
    ∀ j ≤ l, ∀ q, q / 4 ^ (l - j) = p → q * 4 ^ j ≤ ks.length / 3 → (tagQuad j, blkQuad o ks j q) ∈ (nodeQuad (tro o) (ks.map upW) l p).2
  | 0, p => by
    have s : ∀ i, seqQuad (tro o) (ks.map upW) i = upW (seqQuad o ks i) := fun i => by
      show ((zero o :: ks).map upW).getD i (upW _) = _; rw [seqQuad, getD_eq_getElem?_getD, getD_eq_getElem?_getD, getElem?_map]; cases (zero o :: ks)[i]? <;> rfl
    simp only [nodeQuad, length_map, four, s]
    refine ⟨by split <;> rfl, fun j h q e u => ?_⟩
    obtain rfl : j = 0 := by omega
    obtain rfl : q = p := by simpa using e
    rw [if_pos (by omega)]; exact .head _
  | l + 1, p => by
    have ih := node_log ks l
    have e : (four (nodeQuad (tro o) (ks.map upW) l) (4 * p)).map (·.1) = four (nodeQuad o ks l) (4 * p) := by simp only [four, map_cons, map_nil, ih]
    simp only [nodeQuad, length_map]
    refine ⟨by split; exact congrArg _ e; rfl, fun j h q z u => ?_⟩
    have b : p * 4 ^ (l + 1) ≤ q * 4 ^ j := by
      rw [← z, show l + 1 = l + 1 - j + j by omega, Nat.pow_add, Nat.add_sub_cancel, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
    rw [if_pos (by omega)]
    by_cases c : j = l + 1
    · subst c; obtain rfl : q = p := by simpa using z
      exact H_top e
    · refine H_arg (x := nodeQuad (tro o) (ks.map upW) l (q / 4 ^ (l - j))) ?_ ((ih _).2 j (by omega) q rfl u)
      rw [show l + 1 - j = l - j + 1 by omega, Nat.pow_succ, ← Nat.div_div_eq_div_mul] at z
      generalize q / 4 ^ (l - j) = y at z
      obtain rfl | rfl | rfl | rfl : y = 4 * p ∨ y = 4 * p + 1 ∨ y = 4 * p + 2 ∨ y = 4 * p + 3 := by omega
      all_goals simp [four]
theorem top_log (ks : List W) : (topQuad (tro o) (ks.map upW)).map (·.1) = topQuad o ks ∧ treeCQuad o ks ⊆ (topQuad (tro o) (ks.map upW)).flatMap (·.2) := by
  have d : depQuad (ks.map upW) = depQuad ks := by simp [depQuad]
  refine ⟨by simp only [topQuad, four, d, map_cons, map_nil, node_log], fun _ m => ?_⟩
  obtain ⟨j, a, m⟩ := mem_flatMap.1 m; obtain ⟨q, b, rfl⟩ := mem_map.1 m
  have a := Nat.le_of_lt_succ (mem_range.1 a); have b := of_decide_eq_true (mem_filter.1 b).2
  refine mem_flatMap.2 ⟨_, ?_, (node_log ks (depQuad ks) _).2 j a q rfl b⟩
  have : q / 4 ^ (depQuad ks - j) < 4 := by
    refine (Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))).2 (Nat.lt_of_mul_lt_mul_right (a := 4 ^ j) (Nat.lt_of_le_of_lt b (Nat.lt_of_lt_of_le Nat.lt_log2_self ?_)))
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel a, ← Nat.pow_succ', show 4 = 2 ^ 2 from rfl, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by unfold depQuad; omega)
  generalize q / 4 ^ (depQuad ks - j) = y at this
  obtain rfl | rfl | rfl | rfl : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 := by omega
  all_goals simp [topQuad, four, d]
theorem ch_log (f : Nat → List W) : ∀ n, (chQuad (tro o) false (fun w => (f w).map upW) n).1 = chQuad o false f n ∧
    filesCQuad o false f n ⊆ (chQuad (tro o) false (fun w => (f w).map upW) n).2
  | 0 => by rw [chQuad, chQuad]; exact ⟨rfl, nil_subset _⟩
  | n + 1 => by
    have ih := ch_log f n; have t := top_log (o := o) (sortW o (f n))
    rw [chQuad, chQuad, sort_up, filesCQuad, range_succ, flatMap_append, flatMap_singleton]
    simp only [show ∀ w, nxt false w = w from fun _ => rfl]
    have e : ∀ x : TrW W, (chQuad (tro o) false (fun w => (f w).map upW) n :: x :: topQuad (tro o) ((sortW o (f n)).map upW)).map (·.1) = chQuad o false f n :: x.1 :: topQuad o (sortW o (f n)) :=
      fun _ => by rw [map_cons, map_cons, ih.1, t.1]
    exact ⟨congrArg _ (e _), append_subset.2 ⟨ih.2.trans (H_arg (.head _)), cons_subset.2 ⟨H_top (e _), fun _ m =>
      let ⟨_, p, q⟩ := mem_flatMap.1 (t.2 m); H_arg (.tail _ (.tail _ p)) q⟩⟩⟩
/-- the files of hQuad, at two = false -/
theorem hQuad_file (hP : P.Ok) {cv hl d m K ho hn sp} : FileLog o P (hQuad P false cv d m K) (hQuad_sound (two := false) (cv := cv) o hP hl d m K ho hn sp).fileC := fun vs s r a q => by
  obtain ⟨t, r', -⟩ := runQuad_up r
  obtain ⟨_, _, _, j⟩ := runQuad_hist (tro o) hP hl r'
  refine ⟨_, Nat.le_refl _, t, by rwa [take_of_length_le (by simp)], ?_⟩
  rw [show (hQuad P false cv d m K).root (tro o) t = _ from j.cur, funext (set_up vs), length_map]
  exact (ch_log _ _).2 q
end LedgerRules.Safe.CallTrace
#print axioms LedgerRules.Safe.CallTrace.hGap_file
#print axioms LedgerRules.Safe.CallTrace.hQuad_file
