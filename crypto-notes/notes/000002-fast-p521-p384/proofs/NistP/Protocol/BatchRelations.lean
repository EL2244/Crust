import NistP.Protocol.BatchRunDecides
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Int.Interval

/-!
# The relations at which a batch gives up

The points of a batch carry labels. Every column is `±G` plus a combination of the labelled points, whose coefficients
follow from the factors, the weights and the labels of the keys; only the sign of `G` depends on `s`. So the
exceptional cases of tables, rounds and Horner's rule can be listed before the points are known.
-/
namespace NistP.Vartime
open Finset Api Curve
variable {C : Curve} {X : Type} [Fintype X] [DecidableEq X]

open private lt_size lane_drop callSize_ok batchLoop_ok from NistP.Protocol.BatchApi

/-- The combination of the points with the coefficients `v`. -/
noncomputable def comb (P : X → C.Point) : (X → C.S) →ₗ[C.S] C.Point := Fintype.linearCombination C.S P

omit [DecidableEq X] in
theorem comb_apply (P : X → C.Point) (v : X → C.S) : comb P v = ∑ x, v x • P x := rfl

theorem comb_single (P : X → C.Point) (x : X) : comb P (Pi.single x 1) = P x :=
  (Fintype.linearCombination_apply_single ..).trans (one_smul _ _)

/-- One of the relations holds. -/
def Meets (P : X → C.Point) (S : Finset ((X → C.S) × C.S)) : Prop := ∃ r ∈ S, comb P r.1 + r.2 • C.G = 0

omit [DecidableEq X] in
theorem Meets.mono {P : X → C.Point} {S S' : Finset ((X → C.S) × C.S)} (h : Meets P S) (hS : S ⊆ S') :
    Meets P S' := let ⟨r, hr, e⟩ := h; ⟨r, hS hr, e⟩

/-- Column `i`: `G` or `-G`, and a combination. -/
noncomputable def column (P : X → C.Point) (ε : ℕ → Bool) (b : ℕ → X → C.S) (i : ℕ) : C.Point :=
  sgn (ε i) • C.G + comb P (b i)

theorem odd_cast_ne {g : ℤ} (h : g % 2 = 1) (hg : |g| < C.n) : (g : C.S) ≠ 0 := fun e => by
  have := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd g C.n).1 e) hg
  omega

theorem sgn_cast_ne (b : Bool) : ((sgn b : ℤ) : C.S) ≠ 0 := by cases b <;> simp [sgn]

/-! ## Rounds -/

omit [DecidableEq X] in
theorem round_rels (b w : ℕ → X → C.S) (n : ℕ) :
    ∃ S : Finset ((X → C.S) × C.S), #S ≤ 4 * n ∧ 0 ∉ S ∧ ∀ P ε,
      (∀ i < n, column P ε b i ≠ comb P (w i) ∧ column P ε b i ≠ -comb P (w i)) ∨ Meets P S := by
  classical
  refine ⟨(range n ×ˢ (univ : Finset (Bool × Bool))).image fun y =>
    (b y.1 - ((sgn y.2.1 : ℤ) : C.S) • w y.1, ((sgn y.2.2 : ℤ) : C.S)), card_image_le.trans (by simp [mul_comm]),
    fun h => ?_, fun P ε => or_iff_not_imp_left.2 fun h => ?_⟩
  · obtain ⟨y, -, e⟩ := mem_image.1 h
    exact sgn_cast_ne _ (congrArg Prod.snd e)
  simp only [not_forall, not_and_or, not_not] at h
  obtain ⟨i, hi, h⟩ := h
  have key (σ : Bool) (e : column P ε b i = ((sgn σ : ℤ) : C.S) • comb P (w i)) : comb P
      (b i - ((sgn σ : ℤ) : C.S) • w i) + ((sgn (ε i) : ℤ) : C.S) • C.G = 0 := by
    rw [map_sub, map_smul, ← e, column, intCast_smul]; abel
  rcases h with h | h
  · exact ⟨_, mem_image.2 ⟨(i, false, ε i), by simpa using hi, rfl⟩, key false (by rw [h]; simp [sgn])⟩
  · exact ⟨_, mem_image.2 ⟨(i, true, ε i), by simpa using hi, rfl⟩, key true (by rw [h]; simp [sgn])⟩

/-! ## Tables -/

theorem table_rels (T : ℕ) {size : ℕ → ℕ} (h8 : ∀ t < T, size t ≤ 8) (lab : ℕ → ℕ → X) :
    ∃ S : Finset ((X → C.S) × C.S), #S ≤ T * 3 ^ 8 ∧ 0 ∉ S ∧ ∀ P : X → C.Point,
      (∀ t < T, ∀ i < size t, ∀ j < size t, lab t i = lab t j → i = j) →
      (∀ t < T, Free (size t) fun i => P (lab t i)) ∨ Meets P S := by
  classical
  refine ⟨((range T).biUnion fun t => (Fintype.piFinset fun _ : Fin (size t) => ({-1, 0, 1} : Finset ℤ)).image
    fun c => (∑ i : Fin (size t), (c i : C.S) • Pi.single (lab t i) (1 : C.S), (0 : C.S))).erase 0,
    card_erase_le.trans ((card_biUnion_le_card_mul _ _ (3 ^ 8) fun t ht => card_image_le.trans ?_).trans (by simp)),
    notMem_erase _ _, fun P hl => or_iff_not_imp_left.2 fun h => ?_⟩
  · rw [Fintype.card_piFinset]
    simpa using Nat.pow_le_pow_right (by decide : 0 < 3) (h8 t (mem_range.1 ht))
  simp only [Free, not_forall, not_not] at h
  obtain ⟨t, ht, c, hc, ⟨i, hi, h0⟩, e⟩ := h
  refine ⟨_, mem_erase.2 ⟨fun z => ?_, mem_biUnion.2 ⟨t, mem_range.2 ht, mem_image.2 ⟨fun j => c j,
    Fintype.mem_piFinset.2 fun j => by simpa using hc j j.2, rfl⟩⟩⟩, ?_⟩
  · have := congrFun (congrArg Prod.fst z) (lab t i)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_zero, Pi.zero_apply] at this
    rw [sum_eq_single ⟨i, hi⟩ (fun j _ hj => by
      rw [Pi.single_eq_of_ne fun e => hj (Fin.ext (hl t ht _ hi _ j.2 e).symm), mul_zero]) (by simp)] at this
    rcases hc i hi with h | h | h <;> simp [h] at this h0
  · simp only [map_sum, map_smul, comb_single, intCast_smul]
    rw [sum_range] at e
    rw [e]; module

/-- The coefficients of an entry of a table of signs. -/
noncomputable def pickVec (lab : ℕ → X) (size : ℕ) (u : ℕ → Bool) : X → C.S :=
  ∑ m ∈ range size, ((sgn (!u m) : ℤ) : C.S) • Pi.single (lab m) (1 : C.S)

theorem comb_pickVec (P : X → C.Point) (lab : ℕ → X) (size : ℕ) (u : ℕ → Bool) :
    comb P (pickVec lab size u) = ∑ m ∈ range size, sgn (!u m) • P (lab m) := by
  simp only [pickVec, map_sum, map_smul, comb_single, intCast_smul]

/-! ## Keys by their labels -/

/-- `mergeKey` on labels. -/
def mergeBy (n : ℕ) (l : List (X × ℕ)) (x : X × ℕ) : List (X × ℕ) :=
  if l.any (·.1 == x.1) then l.map fun y => if y.1 = x.1 then (y.1, (y.2 + x.2) % n) else y else l ++ [x]

omit [Fintype X] in
theorem length_mergeBy (n : ℕ) (l : List (X × ℕ)) (x : X × ℕ) : (mergeBy n l x).length ≤ l.length + 1 := by
  unfold mergeBy
  split <;> simp

omit [Fintype X] in
theorem mergeKey_map (n : ℕ) (f : X → Bytes) {l : List (X × ℕ)} {x : X × ℕ}
    (hf : ∀ y ∈ l, f y.1 = f x.1 → y.1 = x.1) :
    mergeKey n (l.map (Prod.map f id)) (Prod.map f id x) = (mergeBy n l x).map (Prod.map f id) ∧
      ∀ y ∈ mergeBy n l x, y.1 = x.1 ∨ ∃ y' ∈ l, y.1 = y'.1 := by
  have iff (y) (hy : y ∈ l) : f y.1 = f x.1 ↔ y.1 = x.1 := ⟨hf y hy, congrArg f⟩
  have e : (l.map (Prod.map f id)).any (·.1 == (Prod.map f id x).1) = l.any (·.1 == x.1) := by
    rw [Bool.eq_iff_iff]
    simp only [List.any_map, List.any_eq_true, Function.comp, Prod.map_fst, beq_iff_eq]
    exact exists_congr fun y => and_congr_right (iff y)
  unfold mergeKey mergeBy
  rw [e]
  split
  · refine ⟨?_, fun y hy => ?_⟩
    · rw [List.map_map, List.map_map]
      refine List.map_congr_left fun y hy => ?_
      simp only [Function.comp, Prod.map_fst, iff y hy]
      split <;> rfl
    · obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
      exact .inr ⟨y', hy', by split <;> rfl⟩
  · refine ⟨by simp, fun y hy => ?_⟩
    rcases List.mem_append.1 hy with h | h
    · exact .inr ⟨y, h, rfl⟩
    · exact .inl (by rw [List.mem_singleton.1 h])

/-- `mergedKeys` on labels. -/
def mergedBy (c : Params) (count : ℕ) (e : Bytes) (a : ℕ → X) : List (X × ℕ) :=
  ((List.range count).map fun j => (a j, beNat (lane c.bytes j e) % c.n)).foldl (mergeBy c.n) []

omit [Fintype X] in
theorem mergedKeys_map (c : Params) {count : ℕ} (e : Bytes) {A : Bytes} {a : ℕ → X} {f : X → Bytes}
    (hA : ∀ j < count, lane (c.bytes + 1) j A = f (a j))
    (hf : ∀ i < count, ∀ j < count, f (a i) = f (a j) → a i = a j) :
    mergedKeys c count e A = (mergedBy c count e a).map (Prod.map f id) ∧
      ∀ y ∈ mergedBy c count e a, ∃ j < count, y.1 = a j := by
  induction count with
  | zero => simp [mergedKeys, mergedBy]
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (fun j hj => hA j (by omega)) fun i hi j hj => hf i (by omega) j (by omega)
    have := mergeKey_map c.n f (l := mergedBy c m e a) (x := (a m, beNat (lane c.bytes m e) % c.n)) fun y hy h => by
      obtain ⟨j, hj, ej⟩ := h2 y hy
      rw [ej] at h ⊢
      exact hf j (by omega) m (by omega) h
    simp only [mergedKeys, mergedBy, List.range_succ, List.map_append, List.foldl_append, List.map_cons,
      List.map_nil, List.foldl_cons, List.foldl_nil] at *
    refine ⟨by rw [h1, hA m (by omega)]; exact this.1, fun y hy => ?_⟩
    rcases this.2 y hy with h | ⟨y', hy', h⟩
    · exact ⟨m, by omega, h⟩
    · obtain ⟨j, hj, ej⟩ := h2 y' hy'
      exact ⟨j, by omega, h.trans ej⟩

omit [Fintype X] in
theorem mem_mergedBy (c : Params) (count : ℕ) (e : Bytes) (a : ℕ → X) :
    ∀ y ∈ mergedBy c count e a, ∃ j < count, y.1 = a j := by
  induction count with
  | zero => simp [mergedBy]
  | succ m ih =>
    simp only [mergedBy, List.range_succ, List.map_append, List.foldl_append, List.map_cons,
      List.map_nil, List.foldl_cons, List.foldl_nil] at ih ⊢
    generalize List.foldl _ _ _ = l at ih ⊢
    intro y hy
    unfold mergeBy at hy
    split at hy
    · obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
      obtain ⟨j, hj, ej⟩ := ih y' hy'
      exact ⟨j, by omega, by split <;> exact ej⟩
    · rcases List.mem_append.1 hy with h | h
      · obtain ⟨j, hj, ej⟩ := ih y h
        exact ⟨j, by omega, ej⟩
      · exact ⟨m, by omega, by rw [List.mem_singleton.1 h]⟩

omit [Fintype X] in
theorem pickVec_eq_zero {lab : ℕ → X} {size : ℕ} {x : X} (h : ∀ m < size, lab m ≠ x) (u : ℕ → Bool) :
    (pickVec lab size u : X → C.S) x = 0 := by
  rw [pickVec, Finset.sum_apply]
  exact sum_eq_zero fun m hm => by rw [Pi.smul_apply, Pi.single_eq_of_ne' (h m (mem_range.1 hm)), smul_zero]

theorem deal_map {α β : Type} (F : α → β) (t : ℕ) (l : List α) :
    deal t (l.map F) = (deal t l).map (List.map F) := by
  induction t generalizing l with
  | zero => rfl
  | succ t ih => simp only [deal, List.length_map, List.map_cons, ← List.map_take, ← List.map_drop, ih]

theorem getD_map_of_lt {α β : Type} (F : α → β) {l : List α} {i : ℕ} (hi : i < l.length) (d : α) (d' : β) :
    (l.map F).getD i d' = F (l.getD i d) := by simp [List.getD_eq_getElem?_getD, hi]

theorem pointC_encodeC {P : C.Point} (h : P ≠ 0) :
    pointC C (C.encodeC P) = P ∧ (Exec.decodeC C.toParams (C.encodeC P)).isSome := by
  refine ⟨by rw [pointC, decodeC_eq_some_iff.2 ⟨h, rfl⟩]; rfl, ?_⟩
  obtain ⟨A, hA⟩ := Option.ne_none_iff_exists'.1 fun e => h (toExec_eq_none_iff.1 e)
  rw [exec_decodeC_iff.2 ⟨P, hA, rfl⟩]; rfl

/-! ## One call -/

theorem add_rels {count : ℕ} (h8 : count ≤ 8 * groupSize C.toParams) (e z : Bytes) (a r : ℕ → X)
    (hr : ∀ i < count, ∀ j < count, r i = r j → i = j) (b : ℕ → X → C.S) :
    ∃ (b' : ℕ → X → C.S) (S : Finset ((X → C.S) × C.S)),
      #S ≤ 2 * groupSize C.toParams * 3 ^ 8 + (groupSize C.toParams + 1) * (4 * columns C.toParams) ∧ 0 ∉ S ∧
      (∀ i x, (∀ j < count, a j ≠ x) → (∀ j < count, r j = x → j % groupSize C.toParams ≠ i / 130) →
        b' i x = b i x) ∧
      ∀ P : X → C.Point, (∀ x, P x ≠ 0) →
        (∀ i < count, ∀ j < count, P (a i) = P (a j) → a i = a j) → ∀ A R : Bytes,
        (∀ j < count, lane (C.bytes + 1) j A = C.encodeC (P (a j))) →
        (∀ j < count, lane (C.bytes + 1) j R = C.encodeC (P (r j))) → ∀ ε,
        colsAdd (column P ε b) count e A z R = column P ε b' ∧
          (AddOrdinary (column P ε b) count e A z R ∨ Meets P S) := by
  classical
  set q := groupSize C.toParams with hq
  set N := columns C.toParams with hN
  have hqN : q * 130 ≤ N := le_max_left _ _
  let merged := mergedBy C.toParams count e a
  let lists := deal ((merged.length + 7) / 8) merged
  let size : ℕ → ℕ := fun t => if t < q then (count + q - 1 - t) / q else (lists.getD (t - q) []).length
  let lab : ℕ → ℕ → X := fun t m => if t < q then r (t + q * m) else ((lists.getD (t - q) []).getD m (a 0, 0)).1
  have hm : merged.length ≤ count := by
    have (m : ℕ) : (mergedBy C.toParams m e a).length ≤ m := by
      induction m with
      | zero => simp [mergedBy]
      | succ m ih =>
        simp only [mergedBy, List.range_succ, List.map_append, List.foldl_append, List.map_cons,
          List.map_nil, List.foldl_cons, List.foldl_nil] at ih ⊢
        exact (length_mergeBy ..).trans (Nat.succ_le_succ ih)
    exact this count
  obtain ⟨d1, d2, d3⟩ : lists.flatten = _ ∧ lists.length = _ ∧ ∀ g ∈ lists, _ := deal_ok (by omega) (by omega)
  have hl : lists.length ≤ q := by omega
  have hs (t) : size t ≤ 8 := by
    simp only [size]
    split
    · rw [← not_lt, lt_size ‹_›]; omega
    · by_cases hg : t - q < lists.length
      exacts [(d3 _ (by simp [hg])).2, by simp [not_lt.1 hg]]
  obtain ⟨S₀, c₀, n₀, r₀⟩ := table_rels (C := C) (2 * q) (fun t _ => hs t) lab
  let w : ℕ → ℕ → X → C.S
    | 0, i => if i < min count q * 130 then pickVec (lab (i / 130)) (size (i / 130)) fun m =>
        plusSign 130 (beNat (lane 16 (i / 130 + q * m) z)) (i % 130) else 0
    | g + 1, i => pickVec (lab (q + g)) (size (q + g)) fun m =>
        plusSignMod N C.n ((lists.getD g []).getD m (a 0, 0)).2 i
  choose S₁ c₁ n₁ r₁ using fun g => round_rels (fun i => b i + ∑ j ∈ range g, w j i) (w g) N
  refine ⟨fun i => b i + ∑ j ∈ range (lists.length + 1), w j i, S₀ ∪ (range (q + 1)).biUnion S₁,
    (card_union_le _ _).trans (add_le_add c₀ ((card_biUnion_le_card_mul _ _ _ fun g _ => c₁ g).trans (by simp))),
    by simp [n₀, n₁], fun i x hx hx' => ?_, fun P hP ha A R hA hR ε => ?_⟩
  · beta_reduce
    rw [Pi.add_apply, Finset.sum_apply, sum_eq_zero, add_zero]
    rintro (_ | g) -
    · simp only [w]
      split
      swap; · rfl
      have ht : i / 130 < q := by omega
      refine pickVec_eq_zero (fun m hm e => ?_) _
      simp only [size, lab, ht, ite_true] at hm e
      exact hx' _ ((lt_size ht).1 hm) e (by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht])
    · refine pickVec_eq_zero (fun m hm => ?_) _
      simp only [size, lab, show ¬ q + g < q by omega, ite_false, Nat.add_sub_cancel_left] at hm ⊢
      have hg : g < lists.length := by by_contra hg; simp [not_lt.1 hg] at hm
      obtain ⟨j, hj, ej⟩ := mem_mergedBy C.toParams count e a ((lists.getD g []).getD m (a 0, 0))
        (show _ ∈ merged from d1 ▸ (List.mem_flatten.2 ⟨lists.getD g [], by simp [hg], by
          rw [List.getD_eq_getElem?_getD (l := lists.getD g []), List.getElem?_eq_getElem hm]; exact List.getElem_mem hm⟩))
      exact ej ▸ hx j hj
  have hk : dealtKeys C.toParams count e A = lists.map (List.map (Prod.map (fun x => C.encodeC (P x)) id)) := by
    rw [dealtKeys, (mergedKeys_map C.toParams e (f := fun x => C.encodeC (P x)) hA
      fun i hi j hj h => ha i hi j hj (encodeC_injective h)).1,
      deal_map, List.length_map]
  obtain ⟨-, p2, -⟩ := plan_ok h8 e A R
  have nd := (mergedKeys_ok (C := C) count e A).1
  set keys := dealtKeys C.toParams count e A with hkeys
  have hg (g) : keys.getD g [] = (lists.getD g []).map (Prod.map (fun x => C.encodeC (P x)) id) := by
    simp only [hk, List.getD_eq_getElem?_getD, List.getElem?_map]; cases lists[g]? <;> rfl
  have hlen : keys.length = lists.length := by rw [hk, List.length_map]
  have hsize : tableCount q count keys = size := by
    funext t; simp only [tableCount, size, hg, List.length_map]
  have hpt (t i) (hi : i < size t) : tablePoint C.toParams R keys t i = C.encodeC (P (lab t i)) := by
    simp only [tablePoint, lab, size, ← hq] at hi ⊢
    split
    · rename_i h
      rw [ite_eq_left h] at hi
      exact hR _ ((lt_size h).1 hi)
    · rename_i h
      rw [ite_eq_right h] at hi
      rw [hg, getD_map_of_lt _ hi (a 0, 0)]; rfl
  have hw (g i) : roundPoint C count e A z R g i = comb P (w g i) := by
    cases g with
    | zero =>
      simp only [roundPoint, w, ← hq, ← hkeys, hsize]
      split
      · have ht : i / 130 < q := by omega
        rw [comb_pickVec]
        refine sum_congr rfl fun m hm => ?_
        have := hpt _ m (mem_range.1 hm)
        simp only [tablePoint, ← hq, ht, ite_true] at this
        rw [this, (pointC_encodeC (hP _)).1]
      · exact (map_zero _).symm
    | succ g =>
      simp only [roundPoint, w, ← hN, ← hkeys, comb_pickVec, hg, List.length_map, size, lab,
        show ¬ q + g < q by omega, ite_false, Nat.add_sub_cancel_left]
      refine sum_congr rfl fun m hm => ?_
      rw [getD_map_of_lt _ (mem_range.1 hm) (a 0, 0)]
      exact congrArg _ (pointC_encodeC (hP _)).1
  have hc (g) : colsAfter (column P ε b) count e A z R g = column P ε fun i => b i + ∑ j ∈ range g, w j i :=
    funext fun i => by simp only [colsAfter, column, hw, map_add, map_sum, add_assoc]
  refine ⟨by rw [colsAdd, hc, ← hkeys, hlen], ?_⟩
  refine (r₀ P fun t _ i hi j hj h => ?_).elim (fun free => ?_) fun h => .inr (h.mono subset_union_left)
  · by_cases ht : t < q
    · simp only [lab, size, ht, ite_true] at hi hj h
      have := hr _ ((lt_size ht).1 hi) _ ((lt_size ht).1 hj) h
      exact Nat.eq_of_mul_eq_mul_left (show 0 < q by omega) (Nat.add_left_cancel this)
    · have e := (hpt t i hi).trans ((congrArg (fun x => C.encodeC (P x)) h).trans (hpt t j hj).symm)
      rw [← hsize] at hi hj
      simp only [tableCount, tablePoint, ← hq, ht, ite_false] at hi hj e
      have hmem : keys.getD (t - q) [] ∈ keys := by
        by_cases hg : t - q < keys.length
        · simp [hg]
        · simp [not_lt.1 hg] at hi
      have nd' := nd.sublist ((p2 ▸ List.sublist_flatten_of_mem hmem).map Prod.fst)
      generalize keys.getD (t - q) [] = l at *
      refine (nd'.getElem_inj_iff (hi := by simpa using hi) (hj := by simpa using hj)).1 ?_
      simpa [List.getD_eq_getElem?_getD, hi, hj] using e
  refine or_iff_not_imp_right.2 fun hno => ?_
  have round (g) (hg : g ≤ q) := (r₁ g P ε).resolve_right fun h => hno (h.mono
    ((subset_biUnion_of_mem S₁ (mem_range.2 (by omega))).trans subset_union_right))
  refine ⟨fun t ht c hc h0 => ?_, fun i hi => ?_, fun g hg i hi => ?_⟩
  · rw [← hq, ← hkeys, hsize] at *
    refine fun e => free t ht c hc h0 (Eq.trans (sum_congr rfl fun i hi => ?_) e)
    simp only [hpt t i (mem_range.1 hi), (pointC_encodeC (hP _)).1]
  · simpa only [hw, range_zero, sum_empty, add_zero] using round 0 q.zero_le i (by omega)
  · rw [hc, hw]
    exact round (g + 1) (((hlen ▸ hg : g < lists.length)).trans_le hl) i hi

/-! ## All calls -/

theorem loop_rels {most t : ℕ} (hm : most = groupSize C.toParams * t) (ht : 1 ≤ t ∧ t ≤ 8) (m : ℕ) (e z : Bytes)
    (a r : ℕ → X) (hr : ∀ i < m, ∀ j < m, r i = r j → i = j) (k : ℕ) :
    ∃ (b : ℕ → X → C.S) (S : Finset ((X → C.S) × C.S)),
      #S ≤ k * (2 * groupSize C.toParams * 3 ^ 8 + (groupSize C.toParams + 1) * (4 * columns C.toParams)) ∧ 0 ∉ S ∧
      (∀ i x, (∀ j < m, a j ≠ x) → (∀ j < m, r j = x → j % groupSize C.toParams ≠ i / 130) → b i x = 0) ∧
      ∀ P : X → C.Point, (∀ x, P x ≠ 0) →
        (∀ i < m, ∀ j < m, P (a i) = P (a j) → a i = a j) → ∀ A R : Bytes,
        (∀ j < m, lane (C.bytes + 1) j A = C.encodeC (P (a j))) →
        (∀ j < m, lane (C.bytes + 1) j R = C.encodeC (P (r j))) → ∀ ε,
        colsLoop (column P ε 0) most m e A z R k = column P ε b ∧
        ((∀ j < k, most * j < m → AddOrdinary (colsLoop (column P ε 0) most m e A z R j) (min most (m - most * j))
          (e.drop (C.bytes * (most * j))) (A.drop ((C.bytes + 1) * (most * j))) (z.drop (16 * (most * j)))
          (R.drop ((C.bytes + 1) * (most * j)))) ∨ Meets P S) := by
  classical
  have hq : 1 ≤ groupSize C.toParams := by have := C.bits_large; unfold groupSize; omega
  have h1 : 1 ≤ most := hm ▸ Nat.mul_pos hq ht.1
  have h8 : most ≤ 8 * groupSize C.toParams := by rw [hm, mul_comm]; exact Nat.mul_le_mul_right _ ht.2
  induction k with
  | zero => exact ⟨0, ∅, by simp, by simp, fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => ⟨rfl, .inl nofun⟩⟩
  | succ k ih =>
    obtain ⟨b, S, c₁, n₁, z₁, ih⟩ := ih
    by_cases hi : most * k < m
    swap
    · refine ⟨b, S, c₁.trans (Nat.mul_le_mul_right _ k.le_succ), n₁, z₁, fun P hP ha A R hA hR ε => ?_⟩
      obtain ⟨e₁, h⟩ := ih P hP ha A R hA hR ε
      exact ⟨by simpa only [colsLoop, hi, ite_false] using e₁, h.imp_left fun h j hj hj' =>
        h j (lt_of_le_of_ne (Nat.le_of_lt_succ hj) fun e => hi (e ▸ hj')) hj'⟩
    obtain ⟨b', S', c₂, n₂, z₂, h⟩ := add_rels (C := C) (count := min most (m - most * k)) (by omega)
      (e.drop (C.bytes * (most * k))) (z.drop (16 * (most * k))) (fun j => a (most * k + j)) (fun j => r (most * k + j))
      (fun i hi j hj h => by have := hr _ (by omega) _ (by omega) h; omega) b
    refine ⟨b', S ∪ S', (card_union_le _ _).trans (by rw [Nat.succ_mul]; exact add_le_add c₁ c₂), by simp [n₁, n₂],
      fun i x hx hx' => (z₂ i x (fun j hj => hx _ (by omega)) fun j hj e => by
        have := hx' _ (by omega) e
        rwa [hm, mul_assoc, Nat.mul_add_mod] at this).trans (z₁ i x hx hx'), fun P hP ha A R hA hR ε => ?_⟩
    obtain ⟨e₁, h₁⟩ := ih P hP ha A R hA hR ε
    obtain ⟨e₂, h₂⟩ := h P hP (fun i hi j hj => ha _ (by omega) _ (by omega)) _ _
      (fun j hj => by rw [lane_drop]; exact hA _ (by omega)) (fun j hj => by rw [lane_drop]; exact hR _ (by omega)) ε
    refine ⟨by simpa only [colsLoop, hi, ite_true, e₁] using e₂, ?_⟩
    rcases h₁ with h₁ | h₁
    · refine h₂.imp (fun h₂ j hj hj' => ?_) (·.mono subset_union_right)
      rcases (Nat.le_of_lt_succ hj).lt_or_eq with hj | rfl
      exacts [h₁ j hj hj', e₁ ▸ h₂]
    · exact .inr (h₁.mono subset_union_left)

/-! ## Horner's rule -/

omit [DecidableEq X] in
theorem sum_column (P : X → C.Point) (ε : ℕ → Bool) (b : ℕ → X → C.S) (s : Finset ℕ) (c : ℕ → ℤ) :
    comb P (∑ j ∈ s, (c j : C.S) • b j) + ((∑ j ∈ s, c j * sgn (ε j) : ℤ) : C.S) • C.G =
      ∑ j ∈ s, c j • column P ε b j := by
  rw [map_sum, Int.cast_sum, sum_smul, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by rw [map_smul, intCast_smul, intCast_smul, column]; module

private theorem geom (k : ℕ) : ∑ j ∈ range k, (2 : ℤ) ^ j = 2 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [sum_range_succ, ih]; ring

private theorem abs_signs_le (s : Finset ℕ) (c : ℕ → ℤ) (ε : ℕ → Bool) :
    |∑ j ∈ s, c j * sgn (ε j)| ≤ ∑ j ∈ s, |c j| :=
  (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun j _ => by cases ε j <;> simp [sgn]))

/-- The coefficients of the columns in an exceptional addition at column `i`. -/
private def above (i : ℕ) (σ : Bool) (j : ℕ) : ℤ := if j = i then -sgn σ else 2 ^ (j - i)

/-- The same after the equation of the batch has been taken off. -/
private def below (i : ℕ) (σ : Bool) (j : ℕ) : ℤ := if j = i then (1 + sgn σ) * 2 ^ i else 2 ^ j

private theorem above_odd {i N : ℕ} (h : i < N) (σ : Bool) (ε : ℕ → Bool) : ∃ y ∈ Ico (-2 ^ (N - i - 1) : ℤ)
    (2 ^ (N - i - 1)), ∑ j ∈ Ico i N, above i σ j * sgn (ε j) = 2 * y + 1 := by
  have h1 := abs_signs_le (Ico i N) (above i σ) ε
  have e : ∑ j ∈ Ico i N, |above i σ j| = ∑ j ∈ Ico i N, (2 : ℤ) ^ (j - i) := sum_congr rfl fun j _ => by
    unfold above; split
    · subst j; cases σ <;> simp [sgn]
    · exact abs_of_pos (by positivity)
  rw [e, sum_Ico_eq_sum_range (fun j => (2 : ℤ) ^ (j - i))] at h1
  simp only [Nat.add_sub_cancel_left, geom] at h1
  have h2 : 2 ∣ ∑ j ∈ Ioo i N, above i σ j * sgn (ε j) := dvd_sum fun j hj => by
    have := (mem_Ioo.1 hj).1
    rw [above, ite_eq_right (by omega)]
    exact (dvd_pow_self 2 (by omega)).mul_right _
  have h3 : above i σ i * sgn (ε i) = 1 ∨ above i σ i * sgn (ε i) = -1 := by
    cases σ <;> cases ε i <;> simp [above, sgn]
  rw [← add_sum_Ioo_eq_sum_Ico h] at h1 ⊢
  rw [show N - i = N - i - 1 + 1 by omega, pow_succ, abs_le] at h1
  generalize (2 : ℤ) ^ (N - i - 1) = w at *
  generalize ∑ j ∈ Ioo i N, above i σ j * sgn (ε j) = y at *
  generalize above i σ i * _ = x at *
  exact ⟨(x + y) / 2, mem_Ico.2 (by omega), by omega⟩

private theorem below_odd {i : ℕ} (h : 1 ≤ i) (σ : Bool) (ε : ℕ → Bool) : ∃ y ∈ Ico (-2 ^ (i + 1) : ℤ)
    (2 ^ (i + 1)), ∑ j ∈ range (i + 1), below i σ j * sgn (ε j) = 2 * y + 1 := by
  have h1 := abs_signs_le (range (i + 1)) (below i σ) ε
  have e : ∑ j ∈ range i, |below i σ j| = ∑ j ∈ range i, (2 : ℤ) ^ j := sum_congr rfl fun j hj => by
    rw [below, ite_eq_right (mem_range.1 hj).ne]; exact abs_of_pos (by positivity)
  rw [sum_range_succ (fun j => |below i σ j|), e, geom] at h1
  have h4 : |below i σ i| ≤ 2 * 2 ^ i := by
    cases σ <;> simp [below, sgn, abs_of_pos, one_add_one_eq_two]
  have h2 : 2 ∣ ∑ j ∈ range i, below i σ (j + 1) * sgn (ε (j + 1)) := dvd_sum fun j _ => by
    unfold below; split
    · exact ((dvd_pow_self 2 (by omega)).mul_left _).mul_right _
    · exact (dvd_pow_self 2 (by omega)).mul_right _
  have h3 : below i σ 0 * sgn (ε 0) = 1 ∨ below i σ 0 * sgn (ε 0) = -1 := by
    cases ε 0 <;> simp [below, sgn, show 0 ≠ i by omega]
  rw [sum_range_succ'] at h1 ⊢
  rw [abs_le] at h1
  rw [pow_succ]
  generalize (2 : ℤ) ^ i = w at *
  generalize ∑ j ∈ range i, below i σ (j + 1) * sgn (ε (j + 1)) = y at *
  generalize below i σ 0 * _ = x at *
  generalize |below i σ i| = v at *
  exact ⟨(y + x) / 2, mem_Ico.2 (by omega), by omega⟩

private theorem card_Ico_pow (k : ℕ) : #(Ico (-2 ^ k : ℤ) (2 ^ k)) = 2 ^ (k + 1) := by
  rw [Int.card_Ico, show (2 : ℤ) ^ k - -2 ^ k = (2 ^ (k + 1) : ℕ) by push_cast; ring, Int.toNat_natCast]

omit [DecidableEq X] in
private theorem horner_cases (b : ℕ → X → C.S) (N h : ℕ) (P : X → C.Point) (ε : ℕ → Bool)
    (hv : columnsValue 1 N (column P ε b) = 0) (hx : ¬ HornerOrdinary N (column P ε b)) : ∃ i σ,
    (1 ≤ i ∧ i < h) ∧ comb P (∑ j ∈ range (i + 1), (below i σ j : C.S) • b j) +
      ((∑ j ∈ range (i + 1), below i σ j * sgn (ε j) : ℤ) : C.S) • C.G = 0 ∨
    (h ≤ i ∧ i < N) ∧ comb P (∑ j ∈ Ico i N, (above i σ j : C.S) • b j) +
      ((∑ j ∈ Ico i N, above i σ j * sgn (ε j) : ℤ) : C.S) • C.G = 0 := by
  simp only [HornerOrdinary, not_forall, not_and_or, not_not] at hx
  obtain ⟨i, h1, h2, hx⟩ := hx
  obtain ⟨σ, hσ⟩ : ∃ σ, ∑ j ∈ Ioo i N, (2 : ℤ) ^ (j - i) • column P ε b j = sgn σ • column P ε b i :=
    hx.elim (fun e => ⟨false, by rw [e]; simp [sgn]⟩) fun e => ⟨true, by rw [e]; simp [sgn]⟩
  refine ⟨i, σ, (lt_or_ge i h).imp (fun hi => ⟨⟨h1, hi⟩, ?_⟩) fun hi => ⟨⟨hi, by omega⟩, ?_⟩⟩
  · rw [sum_column, ← hv, columnsValue, ← sum_range_add_sum_Ico _ (show i ≤ N by omega),
      ← add_sum_Ioo_eq_sum_Ico (show i < N by omega), sum_range_succ,
      sum_congr (s₁ := Ioo i N) rfl (g := fun j => (2 : ℤ) ^ i • (2 : ℤ) ^ (j - i) • column P ε b j) fun j hj => by
        have := (mem_Ioo.1 hj).1
        rw [smul_smul, ← pow_add]; congr 2; omega, ← smul_sum, hσ]
    congr 1
    · exact sum_congr rfl fun j hj => by rw [below, ite_eq_right (mem_range.1 hj).ne, one_mul]
    · rw [below, ite_eq_left rfl, one_mul]; module
  · rw [sum_column, ← add_sum_Ioo_eq_sum_Ico (show i < N by omega),
      sum_congr (s₁ := Ioo i N) rfl (g := fun j => (2 : ℤ) ^ (j - i) • column P ε b j) fun j hj => by
        rw [above, ite_eq_right (mem_Ioo.1 hj).1.ne'], hσ, above, ite_eq_left rfl]
    module

private theorem small_odd {k : ℕ} (hk : k + 1 ≤ C.bits - 1) {y : ℤ} (hy : y ∈ Ico (-2 ^ k : ℤ) (2 ^ k)) :
    ((2 * y + 1 : ℤ) : C.S) ≠ 0 := by
  have h1 : (2 : ℤ) ^ (k + 1) < C.n := by
    exact_mod_cast (Nat.pow_le_pow_right two_pos hk).trans_lt C.n_lower
  rw [pow_succ] at h1
  have := mem_Ico.1 hy
  exact odd_cast_ne (by omega) (by rw [abs_lt]; omega)

omit [DecidableEq X] in
theorem horner_rels (b : ℕ → X → C.S) : let N := columns C.toParams
    ∃ S : Finset ((X → C.S) × C.S), #S ≤ 2 ^ ((N - 1) / 2 + 3) + 2 ^ (N - (N - 1) / 2 + 2) ∧ 0 ∉ S ∧
      ∀ P ε, columnsValue 1 N (column P ε b) = 0 → HornerOrdinary N (column P ε b) ∨ Meets P S := by
  classical
  intro N
  obtain ⟨h, hh⟩ : ∃ h, h = (N - 1) / 2 := ⟨_, rfl⟩
  have hN : h + 2 ≤ C.bits - 1 ∧ N - h ≤ C.bits - 1 ∧ h ≤ N := by
    have := C.bits_large
    simp only [hh, N, columns, groupSize]
    omega
  rw [← hh]
  let low := ((range h).sigma fun i => (univ : Finset Bool) ×ˢ Ico (-2 ^ (i + 1) : ℤ) (2 ^ (i + 1))).image
    fun x : Σ _ : ℕ, Bool × ℤ => (∑ j ∈ range (x.1 + 1), (below x.1 x.2.1 j : C.S) • b j, ((2 * x.2.2 + 1 : ℤ) : C.S))
  let high := ((Ico h N).sigma fun i => (univ : Finset Bool) ×ˢ Ico (-2 ^ (N - i - 1) : ℤ) (2 ^ (N - i - 1))).image
    fun x : Σ _ : ℕ, Bool × ℤ => (∑ j ∈ Ico x.1 N, (above x.1 x.2.1 j : C.S) • b j, ((2 * x.2.2 + 1 : ℤ) : C.S))
  refine ⟨low ∪ high, (card_union_le _ _).trans (add_le_add (card_image_le.trans ?_) (card_image_le.trans ?_)),
    fun h0 => ?_, fun P ε hv => or_iff_not_imp_left.2 fun hx => ?_⟩
  · simp only [card_sigma, card_product, card_Ico_pow, card_univ, Fintype.card_bool]
    clear * -
    induction h with
    | zero => simp
    | succ h ih => rw [sum_range_succ]; simp only [pow_succ] at *; omega
  · simp only [card_sigma, card_product, card_Ico_pow, card_univ, Fintype.card_bool]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hN.2.2
    rw [hd, Nat.add_sub_cancel_left]
    clear * -
    induction d generalizing h with
    | zero => simp
    | succ d ih =>
      rw [sum_eq_sum_Ico_succ_bot (by omega), show h + (d + 1) = h + 1 + d by omega,
        show h + 1 + d - h - 1 = d by omega]
      have := ih (h + 1)
      simp only [pow_succ] at *
      omega
  · rcases mem_union.1 h0 with h0 | h0 <;> obtain ⟨x, hx, e⟩ := mem_image.1 h0 <;>
      simp only [mem_sigma, mem_range, mem_product] at hx
    · exact small_odd (by omega) hx.2.2 (congrArg Prod.snd e)
    · have := mem_Ico.1 hx.1
      exact small_odd (by omega) hx.2.2 (congrArg Prod.snd e)
  obtain ⟨i, σ, ⟨hi, e⟩ | ⟨hi, e⟩⟩ := horner_cases b N h P ε hv hx
  · obtain ⟨y, hy, e'⟩ := below_odd hi.1 σ ε
    exact ⟨_, mem_union_left _ (mem_image.2 ⟨⟨i, σ, y⟩, by simpa using ⟨hi.2, mem_Ico.1 hy⟩, rfl⟩), e' ▸ e⟩
  · obtain ⟨y, hy, e'⟩ := above_odd hi.2 σ ε
    exact ⟨_, mem_union_right _ (mem_image.2 ⟨⟨i, σ, y⟩, by simpa using ⟨hi, mem_Ico.1 hy⟩, rfl⟩), e' ▸ e⟩

omit [DecidableEq X] in
/-- For given signs of `G` there are two relations for each column. Those below column `h` are made of columns below `h`, the
others of columns from `h` on. -/
theorem horner_rels_at (b : ℕ → X → C.S) (ε : ℕ → Bool) {N h : ℕ} (hN : h + 2 ≤ C.bits - 1 ∧ N - h ≤ C.bits - 1 ∧ h ≤ N) :
    ∃ S₁ S₂ : Finset ((X → C.S) × C.S), (#S₁ ≤ 2 * N ∧ 0 ∉ S₁ ∧ ∀ x, (∀ i < h, b i x = 0) → ∀ r ∈ S₁, r.1 x = 0) ∧
      (#S₂ ≤ 2 * N ∧ 0 ∉ S₂ ∧ ∀ x, (∀ i ≥ h, b i x = 0) → ∀ r ∈ S₂, r.1 x = 0) ∧
      ∀ P, columnsValue 1 N (column P ε b) = 0 → HornerOrdinary N (column P ε b) ∨ Meets P S₁ ∨ Meets P S₂ := by
  classical
  refine ⟨(Ico 1 h ×ˢ (univ : Finset Bool)).image fun x => (∑ j ∈ range (x.1 + 1), (below x.1 x.2 j : C.S) • b j,
      ((∑ j ∈ range (x.1 + 1), below x.1 x.2 j * sgn (ε j) : ℤ) : C.S)),
    (Ico h N ×ˢ (univ : Finset Bool)).image fun x => (∑ j ∈ Ico x.1 N, (above x.1 x.2 j : C.S) • b j,
      ((∑ j ∈ Ico x.1 N, above x.1 x.2 j * sgn (ε j) : ℤ) : C.S)),
    ⟨card_image_le.trans (by simp; omega), fun h0 => ?_, fun x hx r hr => ?_⟩,
    ⟨card_image_le.trans (by simp; omega), fun h0 => ?_, fun x hx r hr => ?_⟩,
    fun P hv => or_iff_not_imp_left.2 fun hx => ?_⟩
  · obtain ⟨x, hx, e⟩ := mem_image.1 h0
    have := mem_Ico.1 (mem_product.1 hx).1
    obtain ⟨y, hy, e'⟩ := below_odd this.1 x.2 ε
    exact small_odd (by omega) hy (e' ▸ congrArg Prod.snd e)
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 hr
    have := mem_Ico.1 (mem_product.1 hy).1
    dsimp only
    rw [Finset.sum_apply]
    exact sum_eq_zero fun j hj => by rw [Pi.smul_apply, hx j (by have := mem_range.1 hj; omega), smul_zero]
  · obtain ⟨x, hx, e⟩ := mem_image.1 h0
    have := mem_Ico.1 (mem_product.1 hx).1
    obtain ⟨y, hy, e'⟩ := above_odd this.2 x.2 ε
    exact small_odd (by omega) hy (e' ▸ congrArg Prod.snd e)
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 hr
    have := mem_Ico.1 (mem_product.1 hy).1
    dsimp only
    rw [Finset.sum_apply]
    exact sum_eq_zero fun j hj => by rw [Pi.smul_apply, hx j (by have := mem_Ico.1 hj; omega), smul_zero]
  obtain ⟨i, σ, ⟨hi, e⟩ | ⟨hi, e⟩⟩ := horner_cases b N h P ε hv hx
  · exact .inl ⟨_, mem_image.2 ⟨(i, σ), by simpa using hi, rfl⟩, e⟩
  · exact .inr ⟨_, mem_image.2 ⟨(i, σ), by simpa using hi, rfl⟩, e⟩

/-! ## The whole run -/

/-- For labelled points. Keys with different labels are different, and the points `R_j` have different labels. -/
theorem calls_rels {m : ℕ} (hm : 1 ≤ m) (e z : Bytes) (a r : ℕ → X) (hr : ∀ i < m, ∀ j < m, r i = r j → i = j) :
    ∃ (b : ℕ → X → C.S) (S : Finset ((X → C.S) × C.S)),
      #S ≤ m * (2 * groupSize C.toParams * 3 ^ 8 + (groupSize C.toParams + 1) * (4 * columns C.toParams)) ∧ 0 ∉ S ∧
      (∀ i x, (∀ j < m, a j ≠ x) → (∀ j < m, r j = x → j % groupSize C.toParams ≠ i / 130) → b i x = 0) ∧
      ∀ P : X → C.Point, (∀ x, P x ≠ 0) →
        (∀ i < m, ∀ j < m, P (a i) = P (a j) → a i = a j) → ∀ A R : Bytes,
        (∀ j < m, lane (C.bytes + 1) j A = C.encodeC (P (a j))) →
        (∀ j < m, lane (C.bytes + 1) j R = C.encodeC (P (r j))) → ∀ s,
        C.scalar s • C.G = ∑ j ∈ range m, termC C e A z R j →
        let col := column P (plusSignMod (columns C.toParams) C.n (beNat s % C.n)) b
        Meets P S ∨ columnsValue 1 (columns C.toParams) col = 0 ∧
          (HornerOrdinary (columns C.toParams) col → RunOrdinary C s m e A z R) := by
  classical
  have hq : 1 ≤ groupSize C.toParams := by have := C.bits_large; unfold groupSize; omega
  obtain ⟨t, ht, ht'⟩ := callSize_ok hq hm
  have hle : m ≤ callSize (groupSize C.toParams) m * m := Nat.le_mul_of_pos_left _ (ht ▸ Nat.mul_pos hq ht'.1)
  obtain ⟨b, S, c₁, n₁, z₀, h₁⟩ := loop_rels (C := C) ht ht' m e z a r hr m
  refine ⟨b, S, c₁, n₁, z₀, fun P hP ha A R hA hR s hs => ?_⟩
  have dec (j) (hj : j < m) : Decodes C A R j :=
    ⟨hA j hj ▸ (pointC_encodeC (hP _)).2, hR j hj ▸ (pointC_encodeC (hP _)).2⟩
  let ε := plusSignMod (columns C.toParams) C.n (beNat s % C.n)
  have e₀ : column P ε 0 = colsStart C s := funext fun i => by
    simp only [column, Pi.zero_apply, map_zero, add_zero]; rfl
  obtain ⟨e₁, h | h⟩ := h₁ P hP ha A R hA hR ε
  swap; · exact .inl h
  rw [e₀] at e₁ h
  replace h := fun k hk => h k (by
    by_contra hc
    have := Nat.mul_le_mul_left (callSize (groupSize C.toParams) m) (not_lt.1 hc)
    omega) hk
  -- the value of the columns, by a run of the model
  let o : Routines C := plainRoutines (·⁻¹) fun _ _ => rfl
  obtain ⟨z₁, a₁⟩ := batchLoop_of_ordinary (o := o) (plainRoutines_decisive ..) ht ht' dec (colsStart_ok s) h
    (fun _ _ => (0, 0)) m
  obtain ⟨-, col, k₁, k₂⟩ := (batchLoop_ok o (start_ok s) _ ht ht' m e A z R m).2 z₁
  rw [min_eq_right hle, ← hs, neg_add_cancel] at k₂
  refine .inr ⟨k₂ ▸ sum_congr rfl fun i hi => ?_, fun hx => ⟨h, e₁ ▸ hx⟩⟩
  rw [← e₁, (a₁ i (mem_range.1 hi)).point_eq (k₁ i (mem_range.1 hi))]

end NistP.Vartime
