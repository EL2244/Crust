import Rep3.Spec.Recording
import Rep3.Protocol.Plain
import Potluck.Threshold.Lagrange
/-! The implemented check is a valid plan. -/
namespace Faest.Rep3.Three
open List (range)
namespace Plans

/-! ## Relations -/

theorem free_F2 {a b c d : K} (ha : Subfield.F2.proj a = a) (hb : Subfield.F2.proj b = b) (hc : Subfield.F2.proj c = c)
    (hd : Subfield.F2.proj d = d) : a + (K.g * b + (K.w * c + K.g * K.w * d)) = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  rw [← ha, ← hb, ← hc, ← hd]
  simp only [Subfield.proj_F2]
  generalize K.bit a = a', K.bit b = b', K.bit c = c', K.bit d = d'
  revert a' b' c' d'; decide +kernel

theorem free_F4 {a b : K} (ha : Subfield.F4.proj a = a) (hb : Subfield.F4.proj b = b) : a + K.w * b = 0 → a = 0 ∧ b = 0 := by
  rw [← ha, ← hb]
  simp only [Subfield.proj_F4]
  generalize K.coord a 0 = a', K.coord a 1 = b', K.coord b 0 = c', K.coord b 1 = d'
  revert a' b' c' d'; decide +kernel

theorem packing_free (F : Subfield) (zs : List Nat) (e : Nat → K) (h : ∀ z ∈ zs, F.proj (e z) = e z) :
    (total ((packing F).zip zs) fun t => t.1 * e t.2) = 0 → ∀ t ∈ (packing F).zip zs, e t.2 = 0 := by
  have k (n : Nat) : F.proj (zs[n]?.elim 0 e) = zs[n]?.elim 0 e := by
    cases x : zs[n]? with
    | none => simp
    | some z => exact h z (List.mem_of_getElem? x)
  cases F
  · have := free_F2 (k 0) (k 1) (k 2) (k 3)
    rcases zs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _⟩⟩⟩⟩ <;> simp [packing] at this ⊢ <;> exact this
  · have := free_F4 (k 0) (k 1)
    rcases zs with _ | ⟨a, _ | ⟨b, _⟩⟩ <;> simp [packing] at this ⊢ <;> exact this
  · cases zs <;> simp [packing]
  · simp [packing]

variable {ps : List Product} {k : Kind} {e : Recorded}

theorem of_operand (h : e.Of ps k) (n) : (e.operand n).OfOperands := by
  have : ∀ f ∈ e.operands, f.OfOperands := by
    cases h with
    | unused => nofun
    | inversion a b c d e f => simp [a.2.1, a.2.2.1, b.2.1, b.2.2.1, c.2.1, e.2.1]
    | chi a b c d e => simp [a.2.1, b.2.1, c.2.1, d.2.1, e.2.1]
    | product y zs x h =>
      exact List.forall_mem_cons.2 ⟨x, List.forall_mem_singleton.2
        (of_combine (List.forall_mem_map.2 fun t ht => (h _ (List.of_mem_zip (a := t.1) (b := t.2) ht).2).2.2.1))⟩
  rw [Recorded.operand, List.getD_eq_getElem?_getD]
  cases x : e.operands[n]? with
  | none => exact of_zero
  | some q => exact this q (List.mem_of_getElem? x)

theorem of_fields (h : e.Of ps k) : ∀ z ∈ e.results, ∀ t ∈ z.2, ps[t]?.map (·.field) = some z.1 := by
  cases h with
  | unused => nofun
  | inversion a b c d e f => simp [a.1, b.1, c.1, d.1, e.1, f.1, -Option.map_eq_some_iff]
  | chi a b c d e => simp [a.1, b.1, c.1, d.1, e.1, -Option.map_eq_some_iff]
  | product y zs x h => exact List.forall_mem_singleton.2 fun t ht => (h t ht).1

theorem mul_eq {t F x y} (h : Multiplies ps t F x y) (s : State) :
    Memory.load ps (· s) (.x t) * Memory.load ps (· s) (.y t) = x (.load ps (· s)) * y (.load ps (· s)) := h.2.2.2 s

theorem relation_valid (h : e.Of ps k) (r) : (e.relation k r).Valid ps where
  linear := List.forall_mem_map.2 fun _ _ => ⟨of_mul _ (of_operand h _), of_operand h _⟩
  independent ε hε := by
    simp only [Recorded.relation, Recorded.terms]
    cases x : e.results[r]? with
    | none => simp
    | some z =>
      refine packing_free _ _ _ fun t ht => ?_
      obtain ⟨p, a, b⟩ := Option.map_eq_some_iff.1 (of_fields h z (List.mem_of_getElem? x) t ht)
      have := hε t
      rw [a] at this; exact b ▸ this.symm
  pairs s := by
    simp only [Recorded.relation, Recorded.terms, Recorded.operand, inner, total_map]
    cases h with
    | unused => simp
    | inversion a b c d e f =>
      rcases r with _ | _ | _ | _ | _ | r <;>
        simp [Kind.relations, packing, mul_eq a, mul_eq b, mul_eq c, mul_eq d, mul_eq e, mul_eq f, GF.mul_assoc]
    | chi a b c d e =>
      rcases r with _ | _ | r <;> simp [Kind.relations, packing, mul_eq a, mul_eq b, mul_eq c, mul_eq d, mul_eq e]
      grind
    | product y zs x h =>
      rcases r with _ | r <;> simp [Kind.relations, combine]
      rw [mul_total]
      exact total_congr fun t ht => by rw [mul_eq (h _ (List.of_mem_zip (a := t.1) (b := t.2) ht).2)]; grind

/-! ## Weights -/
variable {T : Transcript} {w : Nat → K}

theorem mem_tiles {n} : (k, n) ∈ T.allTiles ↔ k ∈ T.kinds ∧ n < T.tiles k := by simp [Transcript.allTiles]
theorem theta_mem : .theta ∈ T.coins := by simp [Transcript.coins]
theorem run_mem {n} (h : n < 512) : .run (laneAt n / 128) ∈ T.coins := by simp [Transcript.coins, laneAt]; omega
theorem group_mem {n} (h : n < T.groups) : .group n ∈ T.coins := by simp [Transcript.coins, h]
theorem tile_mem {n} (h : (k, n) ∈ T.allTiles) : .tile k n ∈ T.coins := by have := mem_tiles.1 h; simp [Transcript.coins]; grind
theorem relation_mem {n} (h : k ∈ T.kinds) (l : n < k.relations.length) : .relation k n ∈ T.coins := by simp [Transcript.coins]; grind

def Differ (T : Transcript) (e e' : Monomial) : Prop := ∃ i, i < T.coins.length ∧ e i ≠ e' i

theorem differ {c : Coin} {l l'} (m : c ∈ T.coins) (h : l.count c ≠ l'.count c) : Differ T (T.weight l) (T.weight l') := by
  have lt := List.idxOf_lt_length_of_mem m
  have this (l : List Coin) : T.weight l (T.coins.idxOf c) = l.count c := by
    simp only [Transcript.weight, monomial, List.count, List.countP_map]
    refine List.countP_congr fun x _ => ?_
    simp only [Function.comp, beq_iff_eq]
    refine ⟨fun e => ?_, fun e => e ▸ rfl⟩
    have a := List.getElem_idxOf lt
    have b := List.getElem_idxOf (e ▸ lt)
    simp only [e, a] at b; exact b.symm
  exact ⟨_, lt, by rwa [this, this]⟩

theorem differ_lanes {a b} {l l' : List Coin} (ha : a < 512) (hb : b < 512) (ne : a ≠ b)
    (h : ∀ c, c = .theta ∨ (∃ n, c = .run n) → l.count c = (laneCoins a).count c ∧ l'.count c = (laneCoins b).count c) :
    Differ T (T.weight l) (T.weight l') := by
  by_cases e : laneAt b / 128 = laneAt a / 128
  · refine differ theta_mem ?_
    rw [(h _ (.inl rfl)).1, (h _ (.inl rfl)).2]
    simp [laneCoins]; unfold laneAt at *; omega
  · refine differ (run_mem ha) ?_
    rw [(h _ (.inr ⟨_, rfl⟩)).1, (h _ (.inr ⟨_, rfl⟩)).2]
    simp [laneCoins, List.count_replicate, e]

theorem forall_grids {Q : Grid → Prop} (h : ∀ k tile place n, (k, tile) ∈ T.allTiles →
    Q ⟨T.weight (.tile k tile :: .relation k n :: laneCoins place), (k.relations.getD n []).length,
      fun a b => (T.gate k tile (laneAt place) (8 * a + b)).relation k n⟩) : ∀ g ∈ T.start.grids, Q g :=
  List.forall_mem_flatMap.2 fun t m => List.forall_mem_flatMap.2 fun _ _ => List.forall_mem_map.2 fun _ _ => h t.1 t.2 _ _ m

theorem pairwise_range {n} {R : Nat → Nat → Prop} (h : ∀ a b, a < b → b < n → R a b) : (range n).Pairwise R :=
  List.pairwise_lt_range.imp_of_mem fun _ m l => h _ _ l (List.mem_range.1 m)

theorem weights_distinct (nd : T.kinds.Nodup) : T.start.weights.Pairwise (Differ T) := by
  refine List.pairwise_append.2 ⟨List.pairwise_map.2 (List.pairwise_flatMap.2 ⟨?_, ?_⟩), ?_, ?_⟩
  · rintro ⟨k, tile⟩ m
    refine List.pairwise_flatMap.2 ⟨fun _ _ => List.pairwise_map.2 (pairwise_range fun a b l u => ?_), pairwise_range fun a b l u =>
      List.forall_mem_map.2 fun _ _ => List.forall_mem_map.2 fun _ _ => differ_lanes (a := a) (by omega) u (by omega) ?_⟩
    · exact differ (relation_mem (mem_tiles.1 m).1 u) (by simp [Nat.ne_of_lt l])
    · rintro c (rfl | ⟨_, rfl⟩) <;> simp
  · have : T.allTiles.Nodup := nodup_flatMap_of nd (fun _ => nodup_map_of_inj List.nodup_range (by simp)) (by simp; grind)
    refine this.imp_of_mem ?_
    rintro ⟨k, a⟩ ⟨k', b⟩ _ m ne
    refine List.forall_mem_flatMap.2 fun _ _ => List.forall_mem_map.2 fun _ _ =>
      List.forall_mem_flatMap.2 fun _ _ => List.forall_mem_map.2 fun _ _ => differ (tile_mem m) ?_
    simpa [laneCoins, List.count_cons, List.count_replicate] using ne
  · refine List.pairwise_map.2 (List.pairwise_map.2 (pairwise_range fun a b l u => ?_))
    by_cases e : a / 512 = b / 512
    · refine differ_lanes (a := a % 512) (b := b % 512) (by omega) (by omega) (by omega) ?_
      rintro c (rfl | ⟨_, rfl⟩) <;> simp
    · exact differ (group_mem (n := b / 512) (by unfold Transcript.groups; omega)) (by simp [laneCoins, List.count_replicate, e])
  · refine List.forall_mem_map.2 (forall_grids fun k tile _ _ m => List.forall_mem_map.2 (List.forall_mem_map.2 fun _ _ => ?_))
    exact differ (tile_mem m) (by simp [laneCoins, List.count_replicate])

theorem productOf_cons {ι} (a : ι) (l f) : productOf (a :: l) f = f a * productOf l f := rfl

theorem weightOf_eq (l : List Coin) (h : ∀ c ∈ l, c ∈ T.coins) : T.start.weightOf w (T.weight l) = productOf l (T.value w) := by
  have step (a l) (m : List Nat) : (productOf m fun i => w i ^ monomial (a :: l) i) =
      w a ^ m.count a * productOf m fun i => w i ^ monomial l i := by
    induction m with
    | nil => exact (K.one_mul _).symm
    | cons b m ih =>
      rw [productOf_cons, productOf_cons, ih]; clear ih
      by_cases e : a = b
      · simp only [monomial, e, List.count_cons_self, Lean.Grind.Semiring.pow_succ]; grind
      · simp only [monomial, List.count_cons_of_ne e, List.count_cons_of_ne (Ne.symm e)]; grind
  induction l with
  | nil =>
    unfold Plan.weightOf
    induction range T.start.vars with
    | nil => rfl
    | cons a m ih => rw [productOf_cons, ih]; exact K.one_mul _
  | cons c l ih =>
    rw [List.forall_mem_cons] at h
    rw [productOf_cons, ← ih h.2]
    refine (step _ _ _).trans (congrArg (· * _) ?_)
    rw [List.count_range, ite_eq_left (show _ < T.start.vars from List.idxOf_lt_length_of_mem h.1)]
    exact K.one_mul _

theorem value_ne (s : T.plan.stops w = false) {c} (m : c ∈ T.coins) : T.value w c ≠ 0 := fun e =>
  List.any_eq_false.1 s _ (List.mem_range.2 (List.idxOf_lt_length_of_mem m)) (decide_eq_true (.inl e))

/-! ## The vectors -/

theorem mul_ne {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by have := GF.mul_inverse ha; grind

theorem collect_spec (X : Nat → K) (l : List (K × Nat × Nat)) (h : ∀ t ∈ l, t.1 ≠ 0) : (∀ t ∈ collect l, t.1 ≠ 0) ∧
    (total (collect l) fun t => t.1 * X t.2.1 * total t.2.2 fun y => y.1 * X y.2) = total l fun t => t.1 * X t.2.1 * X t.2.2 := by
  fun_induction collect l with
  | case1 => simp
  | case2 t => simpa using h
  | case3 t u rest e ih =>
    simp only [List.forall_mem_cons] at h
    refine ⟨List.forall_mem_cons.2 ⟨h.1, (ih h.2.2).1⟩, ?_⟩
    have := GF.mul_inverse h.1
    simp only [total_cons, total_nil, (ih h.2.2).2, e]
    clear ih h; grind
  | case4 t u rest e ih =>
    rw [List.forall_mem_cons] at h
    exact ⟨List.forall_mem_cons.2 ⟨h.1, (ih h.2).1⟩, by simp [(ih h.2).2]⟩

theorem terms_spec (s : T.plan.stops w = false) (m : k ∈ T.kinds) (X : Nat → K) : (∀ t ∈ T.terms w k, t.1 ≠ 0) ∧
    (total (T.terms w k) fun t => t.1 * X t.2.1 * total t.2.2 fun y => y.1 * X y.2) =
      total (range k.relations.length) fun n => T.value w (.relation k n) * total (k.relations.getD n []) fun t => t.1 * X t.2.1 * X t.2.2 := by
  have ne : ∀ n ∈ range k.relations.length, ∀ t ∈ k.relations.getD n [], t.1 ≠ 0 := by cases k <;> decide +kernel
  refine (collect_spec X _ (List.forall_mem_flatMap.2 fun n hn => List.forall_mem_map.2 fun t ht =>
    mul_ne (value_ne s (relation_mem m (List.mem_range.1 hn))) (ne n hn t ht))).imp id fun h => h.trans ?_
  simp only [total_flatMap, total_map, mul_total, GF.mul_assoc]

theorem total_index {α} (l : List α) (f : Nat → K) (g : α → K) (h : ∀ j (hj : j < l.length), f j = g l[j]) :
    total (range l.length) f = total l g := by
  have : (range l.length).map f = l.map g := List.ext_getElem (by simp) fun j _ _ => by simpa using h j _
  simpa using congrArg (total · id) this

theorem total_pull {α} (l : List α) (c : K) (f g : α → K) : (total l fun i => f i * (c * g i)) = c * total l fun i => f i * g i := by
  rw [mul_total]; exact total_congr fun _ _ => by grind

theorem inner_append (a b : Pairs) (M) : inner (a ++ b) M = inner a M + inner b M := total_append ..
theorem inner_flatMap {α} (l : List α) (f : α → Pairs) (M) : inner (l.flatMap f) M = total l fun a => inner (f a) M := total_flatMap ..
theorem inner_weighted (c) (a : Pairs) (M) : inner (weighted c a) M = c * inner a M := by simp [inner, weighted, mul_total, GF.mul_assoc]

theorem vectors_same (s : T.plan.stops w = false) (r M) : inner (T.vectors w r) M = inner (T.start.plain w r) M := by
  simp only [Transcript.vectors, Plan.plain, inner_append]
  refine congrArg (· + _) ?_
  rw [Plan.gridPairs, inner_flatMap, inner_flatMap]
  refine Eq.trans (total_congr ?_) (total_flatMap ..).symm
  rintro ⟨k, tile⟩ m
  simp only [inner_flatMap, total_flatMap, total_map, inner_weighted]
  simp only [inner, total_map]
  rw [total_comm]
  refine total_congr fun place hp => ?_
  let X (x : Nat) := total (square (range 8)) fun ab =>
    T.start.basis 8 ab.1 (r 0) * T.start.basis 8 ab.2 (r 1) * (T.gate k tile (laneAt place) (8 * ab.1 + ab.2)).operand x M
  have := congrArg (T.value w (.tile k tile) * productOf (laneCoins place) (T.value w) * ·) (terms_spec s (mem_tiles.1 m).1 X).2
  rw [mul_total, mul_total] at this
  refine Eq.trans (total_congr fun t _ => ?_) (this.trans (total_congr fun n hn => ?_)) <;> clear this
  · simp only [combine, total_map, total_cons, total_nil]
    exact (by grind : ∀ a b c x y : K, (a * b * c * x + 0) * y = a * c * (b * x * y)) _ _ _ _ _
  · rw [weightOf_eq, productOf_cons, productOf_cons, total_index (k.relations.getD n []) _ fun t => t.1 * X t.2.1 * X t.2.2]
    · exact (by grind : ∀ a b c x : K, a * c * (b * x) = a * (b * c) * x) _ _ _ _
    · intro j hj
      simp only [combinePairs, combine, total_map, Recorded.relation, pairAt]
      generalize k.relations.getD n [] = l at hj
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some, Option.getD_some]
      rw [total_pull]
    · simp [laneCoins, tile_mem m, relation_mem (mem_tiles.1 m).1 (List.mem_range.1 hn), run_mem (List.mem_range.1 hp), theta_mem]

theorem vectors_length (r) : (T.vectors w r).length ≤ 512 * T.blocks := by
  have : (T.vectors w r).length = (T.allTiles.map fun t => (T.terms w t.1).length * 512).sum + T.large.length := by
    simp [Transcript.vectors, Transcript.start, weighted, Function.comp_def, sum_const]
  rw [this, Transcript.blocks, Nat.mul_add]
  refine Nat.add_le_add ?_ (by unfold Transcript.groups; omega)
  induction T.allTiles with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.mul_add]
    refine Nat.add_le_add ?_ ih
    cases t.1 <;> simp [Transcript.terms, Kind.relations, List.range_succ, collect]

/-! ## The folds -/

theorem blockFold_fits {k b n : Nat} {fs} (hk : k ∈ [4, 8, 16, 32]) (hn : n ≤ 512 * b) (h : FoldsFit (b * (512 / k)) fs) :
    FoldsFit n (blockFold k b :: fs) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  refine ⟨?_, ?_, (List.perm_ext_iff_of_nodup (List.pairwise_flatMap.2 ⟨fun _ _ => List.pairwise_map.2 (pairwise_range ?_),
    pairwise_range fun i j l u => List.forall_mem_map.2 fun _ _ => List.forall_mem_map.2 fun _ _ => ?_⟩) List.nodup_range).2 fun x => ?_, h⟩
  all_goals clear h; simp only [blockFold, List.mem_flatMap, List.mem_map, List.mem_range] at *
  iterate 4 (rcases hk with rfl | rfl | rfl | rfl <;> omega)
  refine ⟨fun ⟨i, _, l, _, _⟩ => ?_, fun _ => ⟨x % 512 / (512 / k), ?_, x / 512 * (512 / k) + x % (512 / k), ?_⟩⟩ <;>
    rcases hk with rfl | rfl | rfl | rfl <;> omega

theorem blockFolds_fit (ks : List Nat) (h : ∀ k ∈ ks, k ∈ [4, 8, 16, 32]) {b n} (hn : n ≤ 512 * b) :
    FoldsFit n (blockFolds ks b) ∧ 1 ≤ (blockFolds ks b).length ∧ (blockFolds ks b).length ≤ ks.length + 1 := by
  fun_induction blockFolds ks b generalizing n with
  | case1 | case2 => exact ⟨blockFold_fits (by simp) hn trivial, by simp⟩
  | case3 k ks b _ ih =>
    rw [List.forall_mem_cons] at h
    have := ih h.2 (n := b * (512 / k)) (by
      have hk := h.1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl <;> omega)
    exact ⟨blockFold_fits h.1 hn this.1, by simp [this.2.2]⟩

end Plans
open Plans

theorem implementedPlanValid : ImplementedPlanValid := fun T ps h => by
  refine {
    covers := fun t ht => ?covers
    relations := List.forall_mem_flatMap.2 (forall_grids fun _ _ _ _ _ => List.forall_mem_map.2 fun _ _ => relation_valid (h.gates ..) _)
    width := forall_grids fun _ _ _ _ _ _ _ _ _ => by simp [Recorded.relation]
    points := nibble_inj
    degree := List.forall_mem_append.2 ⟨List.forall_mem_map.2 (forall_grids fun _ _ _ _ _ => Nat.le_trans (degree_le _ _) ?a),
      List.forall_mem_map.2 (List.forall_mem_map.2 fun _ _ => Nat.le_trans (degree_le _ _) ?b)⟩
    distinct := weights_distinct h.kinds
    linear := fun w r => ?linear
    same := fun w r s _ => vectors_same s r _
    folds := (blockFolds_fit [4, 8, 16, 32] (fun _ => id) (Nat.zero_le _)).2
    fit := fun w r _ => (blockFolds_fit _ (fun _ => id) (vectors_length r)).1
    scale := fun w l s _ => ?scale }
  case a | b => simp [laneCoins]; omega
  case covers =>
    rcases h.all t ht with m | ⟨k, hk, tile, ht, lane, hl, n, hn, r, hr, m⟩
    · obtain ⟨n, l, rfl⟩ := List.getElem_of_mem m
      exact .inr (List.mem_map.2 ⟨_, List.mem_map_of_mem (List.mem_range.2 l), by simp [l]⟩)
    · refine .inl ⟨_, List.mem_flatMap.2 ⟨_, List.mem_flatMap.2 ⟨(k, tile), mem_tiles.2 ⟨hk, ht⟩, List.mem_flatMap.2
        ⟨4 * (lane % 128) + lane / 128, List.mem_range.2 (by omega), List.mem_map_of_mem (List.mem_range.2 hr)⟩⟩,
        List.mem_map_of_mem (a := (n / 8, n % 8)) (mem_square.2 (by simp; omega))⟩, ?_⟩
      dsimp only
      rwa [show laneAt _ = lane by unfold laneAt; omega, Nat.div_add_mod]
  case linear =>
    refine List.forall_mem_append.2 ⟨List.forall_mem_flatMap.2 fun ⟨k, tile⟩ _ => List.forall_mem_flatMap.2 fun _ _ =>
      List.forall_mem_map.2 fun _ _ => ⟨of_combine (List.forall_mem_singleton.2 ?_), of_combine (List.forall_mem_map.2 fun _ _ => ?_)⟩,
      List.forall_mem_flatMap.2 fun _ _ => of_weighted _ (of_single _)⟩ <;>
    exact of_combine (List.forall_mem_map.2 fun _ _ => of_operand (h.gates ..) _)
  case scale =>
    have : ∀ x ∈ T.scales w, x ≠ 0 := List.forall_mem_append.2 ⟨List.forall_mem_flatMap.2 fun ⟨k, tile⟩ m => List.forall_mem_map.2 fun t ht =>
      mul_ne (value_ne s (tile_mem m)) ((terms_spec s (mem_tiles.1 m).1 w).1 t ht),
      List.forall_mem_map.2 fun _ m => value_ne s (group_mem (List.mem_range.1 m))⟩
    simp only [Transcript.plan, List.getD_eq_getElem?_getD]
    split
    · cases e : (T.scales w)[l / 16]? with
      | none => decide
      | some x => exact this x (List.mem_of_getElem? e)
    · decide

theorem records_single (ps) : (single ps).Records ps ∧ ∀ t ∈ (single ps).large, isSmall ps t = false := by
  unfold single
  refine ⟨⟨by simp, fun k tile lane n => ?_, fun t ht => ?_⟩, by simp⟩
  · dsimp only [one]
    generalize 32768 * tile + 512 * n + lane = t
    split
    · subst k
      cases e : ps[t]? with
      | none => exact .unused
      | some p => exact .product (fun t => cell (.y t)) [t] (of_x t) (List.forall_mem_singleton.2 ⟨by simp [e], of_x t, of_y t, fun _ => rfl⟩)
    · exact .unused
  · by_cases s : isSmall ps t
    · refine .inr ⟨.product, by simp, t / 32768, by dsimp only; omega, t % 512, by omega, t / 512 % 64, by omega, 0, by simp [Kind.relations], ?_⟩
      simp only [ite_true, show 32768 * (t / 32768) + 512 * (t / 512 % 64) + t % 512 = t by omega]
      cases e : ps[t].field <;> simp [one, ht, Recorded.terms, packing, e, isSmall] at s ⊢
    · exact .inl (by simp [s, ht])

end Faest.Rep3.Three
