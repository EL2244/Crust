import Refine.Nunatak.Proof.Dealer.Bits
/-! # The model's dealer under fixed oracles, and its parts as bytes -/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Adder (Bit bit Slot Local carryAt)

variable (g : Oracle) (s : Sid)
def coinOf (gs : List B64) (cs : List gfField.E) : Weights gfField × gfField.Point := g (.coin s gs cs)
/-- The coins of a chain after the digests gs: h, then one point for each later digest. -/
def coinsAfter (gs : List B64) : ℕ → List gfField.E
  | 0 => [(coinOf g s (gs.take 1) []).1 ⟨0, by norm_num⟩]
  | k + 1 => coinsAfter gs k ++ [(coinOf g s (gs.take (k + 2)) (coinsAfter gs k)).2.1]
theorem coinsAfter_length (gs k) : (coinsAfter g s gs k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [coinsAfter, ih]
theorem coinsAfter_take (gs : List B64) {k n : ℕ} (h : k + 1 ≤ n) : coinsAfter g s (gs.take n) k = coinsAfter g s gs k := by
  induction k with
  | zero => simp only [coinsAfter, List.take_take, Nat.min_eq_left (show 1 ≤ n from h)]
  | succ k ih => simp only [coinsAfter, ih (by omega), List.take_take, Nat.min_eq_left (show k + 2 ≤ n from h)]
/-- Point k of the chain. -/
def pointOfChain (gs : List B64) (k : ℕ) : gfField.E := (coinOf g s (gs.take (k + 2)) (coinsAfter g s gs k)).2.1
variable (lv : (Fin 5 → gfField.E) → Fin 5 → LevelVals gfField) (salt : B32) (g0 : B64)
/-- The digests and points of the dealer's proof after k levels. -/
def chainAfter : ℕ → List B64 × (Fin 5 → gfField.E)
  | 0 => ([g0], fun _ => 0)
  | k + 1 => let x := chainAfter k
    let i : Fin 5 := ⟨k % 5, Nat.mod_lt _ (by norm_num)⟩
    let gs := x.1 ++ [g (.digest salt s (.level i (lv x.2 i)))]
    (gs, Function.update x.2 i (pointOfChain g s gs k))
theorem fixed_proveFS (pr u v l₁ l₂ st₁ pv) :
    let wt := weightsFrom (g (.coin s [g0] [])).1
    let lv := Check.Field.level gfField pr u v l₁ l₂ wt st₁ pv
    Common.fixed g (proveFS pr u v l₁ l₂ st₁ pv salt s g0) = PMF.pure (fun i : Fin 5 => lv (chainAfter g s lv salt g0 i).2 i,
      fun i : Fin 6 => (chainAfter g s lv salt g0 5).1.getD i 0, (chainAfter g s lv salt g0 5).2, wt) := by
  intro wt lv
  show PMF.pure _ = PMF.pure _
  congr 1
  refine Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) rfl)
  · fin_cases i <;> rfl
  · fin_cases i <;> rfl
variable {g s lv salt g0}
theorem chainAfter_length (k) : (chainAfter g s lv salt g0 k).1.length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [chainAfter, ih]
/-- Later levels keep the earlier points. -/
theorem chainAfter_point {k n : ℕ} (i : Fin 5) (h : i.val < k) (hn : k ≤ n) (h5 : n ≤ 5) :
    (chainAfter g s lv salt g0 n).2 i = (chainAfter g s lv salt g0 k).2 i := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [← ih (by omega)]
    exact Function.update_of_ne (fun e => by have := congrArg Fin.val e; simp only at this; omega) _ _
theorem chainAfter_last {k : ℕ} (h : k < 5) : (chainAfter g s lv salt g0 5).2 ⟨k, h⟩ =
    pointOfChain g s (chainAfter g s lv salt g0 (k + 1)).1 k := by
  rw [chainAfter_point (k := k + 1) _ (Nat.lt_succ_self k) h le_rfl]
  have : (⟨k % 5, Nat.mod_lt _ (by norm_num)⟩ : Fin 5) = ⟨k, h⟩ := Fin.ext (Nat.mod_eq_of_lt h)
  simp only [chainAfter, this, Function.update_self]

theorem fixed_seq {α β : Type} {p : Ask gfField etaMac α} {a : α} (h : Common.fixed g p = PMF.pure a)
    (f : α → Ask gfField etaMac β) : Common.fixed g (p >>= f) = Common.fixed g (f a) := by
  have e : Common.fixed g (p >>= f) = (Common.fixed g p).bind fun x => Common.fixed g (f x) := by
    clear h
    induction p with
    | ret a => exact (PMF.pure_bind a fun x => Common.fixed g (f x)).symm
    | draw l k ih => exact (congrArg l.bind (funext ih)).trans (PMF.bind_bind _ _ _).symm
    | ask x k ih => exact ih _
  rw [e, h, PMF.pure_bind]

variable {rq : Request}
theorem restrict_add_one (x y : PartOne gfField etaMac) : (x + y).restrict rq = x.restrict rq + y.restrict rq := by
  simp only [PartOne.restrict, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, Prod.mk.injEq, true_and]
  funext a; simp only [Pi.add_apply]; split <;> simp
theorem restrict_add_two (x y : PartTwo gfField etaMac) : (x + y).restrict rq = x.restrict rq + y.restrict rq := by
  simp only [PartTwo.restrict, Prod.mk_add_mk, Prod.fst_add, Prod.snd_add, Prod.mk.injEq, true_and]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · funext k c l; simp only [Pi.add_apply]; split <;> simp
  · funext k c l; simp only [Pi.add_apply]; split <;> simp
  · funext i v; simp only [Pi.add_apply]; split <;> simp
  · funext a; simp only [Pi.add_apply]; split <;> simp
theorem bitsFrom_digests (gs : List B64) (y : Bytes) {i : ℕ} (h : i < gs.length) :
    bitsFrom 512 (gs.flatMap b64Bytes ++ y) (64 * i) = gs.getD i 0 := by
  induction gs generalizing i with
  | nil => cases h
  | cons a gs ih =>
    cases i with
    | zero =>
      rw [List.flatMap_cons, List.append_assoc, bitsFrom_append_left (by rw [b64Bytes_length])]
      exact toB64_b64Bytes a
    | succ i =>
      rw [show 64 * (i + 1) = 64 + 64 * i by ring, ← bitsFrom_drop, List.flatMap_cons, List.append_assoc,
        List.drop_left' (b64Bytes_length a), ih (by simpa using h)]
      rfl
theorem digests_length (gs : List B64) : (gs.flatMap b64Bytes).length = 64 * gs.length := by
  induction gs with
  | nil => rfl
  | cons a gs ih => rw [List.flatMap_cons, List.length_append, ih, b64Bytes_length, List.length_cons]; ring
theorem oneOf_parts (p : Plan) (gs : List B64) (h : gs.length = 6) (u v : GF) (t : Fin 5 → GF) (y : Bytes) :
    oneOf p (gs.flatMap b64Bytes ++ (fieldBytes u ++ fieldBytes v ++ (List.ofFn t).flatMap fieldBytes) ++ y) =
      (fun i : Fin 6 => gs.getD i 0, (u, v), t, tagsOf p.attempts.length y 0) := by
  unfold oneOf
  rw [tailOf_parts u v t (by rw [digests_length, h])]
  congr 1
  funext i
  rw [List.append_assoc]
  exact bitsFrom_digests gs _ (by have := i.isLt; omega)
def levelBytes (n : ℕ) (v : LevelVals gfField) : Bytes := (List.range n).flatMap fun j => fieldBytes (Check.Field.vals gfField v j)
theorem blocks_at (f : ℕ → GF) (y : Bytes) {n j : ℕ} (h : j < n) :
    fieldAt ((List.range n).flatMap (fun j => fieldBytes (f j)) ++ y) (32 * j) = f j := by
  induction n generalizing f j with
  | zero => cases h
  | succ n ih =>
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, List.append_assoc]
    cases j with
    | zero => exact fieldAt_fieldBytes _
    | succ j =>
      rw [show 32 * (j + 1) = 32 + 32 * j by ring, ← fieldAt_drop, List.drop_left' (fieldBytes_length _)]
      exact ih (fun x => f (x + 1)) (by omega)
theorem blocks_length (f : ℕ → GF) (n : ℕ) : ((List.range n).flatMap fun j => fieldBytes (f j)).length = 32 * n := by
  simp [List.length_flatMap, fieldBytes_length, Nat.mul_comm]
theorem levelOf_levelBytes {n : ℕ} (v : LevelVals gfField) (hv : ∀ j : Fin 128, n ≤ j.val → v j = 0) (x y : Bytes) {a : ℕ}
    (h : x.length = a) : levelOf n (x ++ levelBytes n v ++ y) a = v := by
  funext j
  by_cases l : j.val < n
  · refine (if_pos l).trans ?_
    rw [← fieldAt_drop, List.append_assoc, List.drop_left' h]
    exact (blocks_at _ y l).trans (dif_pos j.isLt)
  · exact (if_neg l).trans (hv j (by omega)).symm
/-- The bytes of the first k levels. -/
def levelsBytes (ns : ℕ) (v : ℕ → LevelVals gfField) (k : ℕ) : Bytes :=
  (List.range k).flatMap fun i => levelBytes (Check.count ns i) (v i)
theorem levelsBytes_length (ns v k) : (levelsBytes ns v k).length = 32 * Check.offset ns k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [levelsBytes, List.range_succ, List.flatMap_append, List.length_append, ← levelsBytes, ih, Check.offset]
    rw [List.flatMap_singleton, Nat.mul_add]; exact congrArg _ (blocks_length _ _)
theorem offset_five (ns : ℕ) : Check.offset ns 5 = ∑ i ∈ Finset.range 5, Check.count ns i := by
  simp [Check.offset, Finset.sum_range_succ]
theorem twoOf_parts (p : Plan) (x : Bytes) (h : x.length = dealtLen p) (lv : ℕ → LevelVals gfField)
    (hv : ∀ i < 5, ∀ j : Fin 128, Check.count (dealerSlots p) i ≤ j.val → lv i j = 0) (u v : GF) (t : Fin 5 → GF) (y : Bytes) :
    twoOf p (x ++ (levelsBytes (dealerSlots p) lv 5 ++ (fieldBytes u ++ fieldBytes v ++ (List.ofFn t).flatMap fieldBytes)) ++ y) =
      (dealtOf p x, fun i : Fin 5 => lv i, (u, v), t, tagsOf p.attempts.length y 0) := by
  unfold twoOf
  rw [← List.append_assoc x, tailOf_parts u v t (by rw [List.length_append, h, levelsBytes_length, offset_five]; rfl)]
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) rfl)
  · simp only [List.append_assoc]; exact dealtOf_append h _
  · obtain ⟨z, e⟩ : ∃ z, levelsBytes (dealerSlots p) lv 5 =
        levelsBytes (dealerSlots p) lv i ++ levelBytes (Check.count (dealerSlots p) i) (lv i) ++ z := by
      obtain ⟨m, e⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt i.isLt)
      refine ⟨((List.range m).map (i.val.succ + ·)).flatMap fun i => levelBytes (Check.count (dealerSlots p) i) (lv i),
        (congrArg (levelsBytes _ lv) e).trans ?_⟩
      exact (by rw [levelsBytes, List.range_add, List.flatMap_append, List.range_succ, List.flatMap_append,
        List.flatMap_singleton]; rfl)
    have := levelOf_levelBytes (lv i) (hv i i.isLt) (x ++ levelsBytes (dealerSlots p) lv i)
      (z ++ (fieldBytes u ++ fieldBytes v ++ (List.ofFn t).flatMap fieldBytes) ++ y)
      (by rw [List.length_append, h, levelsBytes_length])
    simpa only [e, List.append_assoc] using this
theorem readsNamed : ReadsNamed := by
  intro A rq s a a' b b' ka kb h
  obtain ⟨ha, hb⟩ := h s (.inl rfl)
  have np (j : ℕ) : noncePiece a s rq.plan j = noncePiece a' s rq.plan j ∧ noncePiece b s rq.plan j = noncePiece b' s rq.plan j := by
    unfold noncePiece
    split
    · rw [ha, hb]; exact ⟨rfl, rfl⟩
    · rename_i n k e
      unfold Plan.oldAt at e
      split at e
      · cases e
      obtain ⟨x, y⟩ := h n (.inr (List.mem_map.2 ⟨_, List.mem_of_getElem? e, rfl⟩))
      rw [x, y]; exact ⟨rfl, rfl⟩
  have dc : dealerCoord A rq s a b = dealerCoord A rq s a' b' := by
    funext side k i
    cases side <;> simp only [dealerCoord, ha, hb, (np _).1, (np _).2]
  have st (K key) : signingTags A rq s a b K key = signingTags A rq s a' b' K key ∧
      signingTags A rq s b a K key = signingTags A rq s b' a' K key := by
    simp only [signingTags, ha, hb, (np _).1, (np _).2, and_self]
  unfold dealer dealtHalves localAtDealer
  rw [dc, ha, hb, (st _ _).1, (st _ _).2]

end Refine.Nunatak.Engine
