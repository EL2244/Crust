import Refine.Nunatak.Proof.RelationsBase
/-! # The check's relations on the tables are the model's relations of the coordinates -/
noncomputable section
namespace Refine.Nunatak
open Common _root_.Nunatak _root_.Nunatak.Adder
open nunatak.adder (Side Planes)
open _root_.Nunatak.Engine

/-! ## Lists -/

theorem range_getD {l : List Bit} {n : ℕ} (h : l.length = n) : (List.range n).map (fun s => l.getD s 0) = l := by
  subst h
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp [List.getD_eq_getElem?_getD, h₂]
theorem forall₂_append_iff {α β : Type} {R : α → β → Prop} {a a' : List α} {b b' : List β} (h : a.length = b.length) :
    List.Forall₂ R (a ++ a') (b ++ b') ↔ List.Forall₂ R a b ∧ List.Forall₂ R a' b' := by
  induction a generalizing b with
  | nil => obtain rfl : b = [] := List.length_eq_zero_iff.1 h.symm; simp
  | cons x a ih =>
    obtain _ | ⟨y, b⟩ := b
    · cases h
    · simp only [List.cons_append, List.forall₂_cons, ih (Nat.succ.inj h), and_assoc]
theorem forall₂_flatMap_iff {α β ι : Type} {R : α → β → Prop} (l : List ι) {f : ι → List α} {g : ι → List β}
    (h : ∀ k, (f k).length = (g k).length) :
    List.Forall₂ R (l.flatMap f) (l.flatMap g) ↔ ∀ k ∈ l, List.Forall₂ R (f k) (g k) := by
  induction l with
  | nil => simp
  | cons k l ih => simp only [List.flatMap_cons, forall₂_append_iff (h k), ih, List.forall_mem_cons]
/-- Entry s of block x, when each block has n entries. -/
theorem flatMap_range_getD (f : ℕ → List Bit) {n m x s : ℕ} (h : ∀ y < m, (f y).length = n) (hx : x < m) (hs : s < n) :
    ((List.range m).flatMap f).getD (x * n + s) 0 = (f x).getD s 0 := by
  have len (k : ℕ) (hk : k ≤ m) : ((List.range k).flatMap f).length = k * n := by
    induction k with
    | zero => simp
    | succ k ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih (by omega)]; simp [h k (by omega)]; ring
  induction m with
  | zero => omega
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
    by_cases e : x = m
    · subst e
      rw [List.getElem?_append_right (by rw [len x (by omega)]; omega), len x (by omega), Nat.add_sub_cancel_left]
      simp
    · have lt : x * n + s < m * n := place_lt (by omega) hs
      rw [List.getElem?_append_left (by rw [len m (by omega)]; exact lt), ← List.getD_eq_getElem?_getD,
        ← List.getD_eq_getElem?_getD]
      exact ih (fun y hy => h y (by omega)) (by omega) fun k hk => len k (by omega)
theorem slotOf_lt {pr : List ℕ} {j t : ℕ} (hj : j < pr.length) (ht : t < pr[j]) : slotOf pr j t < pr.sum := by
  have := List.Sublist.sum_le_sum (List.take_sublist (j + 1) pr) fun _ _ => Nat.zero_le _
  rw [List.sum_take_succ _ _ hj] at this
  unfold slotOf; omega
theorem zipWith_sum {a b : List Bit} (h : a.length = b.length) :
    (List.zipWith (· * ·) a b).sum = ∑ t ∈ Finset.range a.length, a.getD t 0 * b.getD t 0 := by
  induction a generalizing b with
  | nil => simp
  | cons x a ih =>
    obtain _ | ⟨y, b⟩ := b
    · cases h
    · rw [List.zipWith_cons_cons, List.sum_cons, ih (Nat.succ.inj h), List.length_cons, Finset.sum_range_succ', add_comm]
      rfl

/-! ## One lane -/

/-- The relations of one lane hold in the check's layout exactly when each pair of parts holds. -/
theorem lane_iff {pr : List ℕ} {A B : List (List Bit × Bit)} (hA : A.map (·.1.length) = pr) (hB : B.map (·.1.length) = pr) :
    (∀ j < pr.length, (∑ t ∈ Finset.range (pr.getD j 0),
      (factorsOf A).getD (slotOf pr j t) 0 * (factorsOf B).getD (slotOf pr j t) 0) + (constsOf A).getD j 0 +
        (constsOf B).getD j 0 = 0) ↔ List.Forall₂ Adder.Holds A B := by
  have lA : A.length = pr.length := by rw [← hA, List.length_map]
  have lB : B.length = pr.length := by rw [← hB, List.length_map]
  have one (j : ℕ) (hj : j < pr.length) : ((∑ t ∈ Finset.range (pr.getD j 0),
      (factorsOf A).getD (slotOf pr j t) 0 * (factorsOf B).getD (slotOf pr j t) 0) + (constsOf A).getD j 0 +
        (constsOf B).getD j 0 = 0) ↔ Adder.Holds (A[j]'(lA ▸ hj)) (B[j]'(lB ▸ hj)) := by
    have a : (A[j]'(lA ▸ hj)).1.length = pr.getD j 0 := by subst hA; simp [List.getD_eq_getElem?_getD, lA ▸ hj]
    have b : (B[j]'(lB ▸ hj)).1.length = pr.getD j 0 := by subst hB; simp [List.getD_eq_getElem?_getD, lB ▸ hj]
    rw [Adder.Holds, zipWith_sum (a.trans b.symm), a, b, constsOf_get _ (lA ▸ hj), constsOf_get _ (lB ▸ hj),
      Finset.sum_congr rfl fun t ht => ?_, eq_self_iff_true, true_and]
    have ht' := Finset.mem_range.1 ht
    have ta := ht'.trans_eq a.symm
    have tb := ht'.trans_eq b.symm
    have x := factorsOf_slot A (lA ▸ hj) ta
    have y := factorsOf_slot B (lB ▸ hj) tb
    rw [hA] at x; rw [hB] at y
    exact congrArg₂ (· * ·) (x.trans (List.getD_eq_getElem _ _ ta).symm) (y.trans (List.getD_eq_getElem _ _ tb).symm)
  rw [List.forall₂_iff_get]
  exact ⟨fun h => ⟨lA.trans lB.symm, fun j hj _ => (one j (lA ▸ hj)).1 (h j (lA ▸ hj))⟩,
    fun h j hj => (one j hj).2 (h.2 j (lA ▸ hj) (lB ▸ hj))⟩

/-- The relations of the coordinates of lane x among n blocks of 16. -/
def laneRels (r : ℕ → List (List Bit × Bit)) (n x : ℕ) : List (List Bit × Bit) := (List.range n).flatMap fun k => r (x + 16 * k)
theorem laneRels_products {r : ℕ → List (List Bit × Bit)} {pr : List ℕ} (h : ∀ c, (r c).map (·.1.length) = pr) (n x : ℕ) :
    (laneRels r n x).map (·.1.length) = (List.replicate n pr).flatten := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [laneRels, List.range_succ, List.flatMap_append, List.map_append, List.replicate_succ', List.flatten_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, h, List.flatten_cons, List.flatten_nil]
    exact congrArg (· ++ pr) ih
theorem factorsOf_flatMap {ι : Type} (l : List ι) (f : ι → List (List Bit × Bit)) :
    factorsOf (l.flatMap f) = l.flatMap fun k => factorsOf (f k) := by
  induction l with
  | nil => rfl
  | cons k l ih => simp only [List.flatMap_cons, factorsOf_append, ih]
/-- A lane of a part's planes lists the factors, and the constants, of the lane's relations. -/
theorem IsPart.lane {P : nunatak.adder.Part} {words x : ℕ} {r : ℕ → List (List Bit × Bit)} {pr : List ℕ}
    (h : IsPart P words r) (hr : ∀ c, (r c).map (·.1.length) = pr) (hx : x < 16) :
    laneOf P.factors pr.sum x = factorsOf (laneRels r (4 * words) x) ∧
      laneOf P.linear pr.length x = constsOf (laneRels r (4 * words) x) := by
  obtain ⟨⟨w₁, -⟩, ⟨w₂, -⟩, h⟩ := h
  constructor
  · rw [laneOf, w₁, laneRels, factorsOf_flatMap]
    refine List.flatMap_congr fun k hk => ?_
    have := List.mem_range.1 hk
    rw [funext (h _ (by omega)).1, range_getD (by rw [factorsOf_length, hr])]
  · rw [laneOf, w₂, laneRels, constsOf, List.map_flatMap]
    refine List.flatMap_congr fun k hk => ?_
    have := List.mem_range.1 hk
    rw [funext (h _ (by omega)).2, range_getD (by rw [constsOf, List.length_map, ← hr (x + 16 * k), List.length_map])]
    rfl
theorem lanes_iff {n : ℕ} {p : ℕ → Prop} : (∀ x < 16, ∀ k ∈ List.range n, p (x + 16 * k)) ↔ ∀ c < 16 * n, p c :=
  ⟨fun h c hc => by simpa [Nat.mod_add_div] using h (c % 16) (by omega) (c / 16) (List.mem_range.2 (by omega)),
    fun h x hx k hk => h _ (by have := List.mem_range.1 hk; omega)⟩

/-! ## The tables -/

/-- The relations of lane x of a proof: those of the nonce side, then those of the commitment side. -/
def proofLane (r : Side → ℕ → List (List Bit × Bit)) (fresh attempts x : ℕ) : List (List Bit × Bit) :=
  laneRels (r .Nonce) (80 * fresh) x ++ laneRels (r .Commit) (96 * attempts) x
variable {proof : nunatak.adder.Proof} {fresh attempts : ℕ} {n : Option nunatak.adder.Part} {c : nunatak.adder.Part}
  {r : Side → ℕ → List (List Bit × Bit)}
theorem proofLane_products (hr : ∀ side c, (r side c).map (·.1.length) = products side proof) (x : ℕ) :
    (proofLane r fresh attempts x).map (·.1.length) = laneProducts proof fresh attempts := by
  rw [proofLane, List.map_append, laneRels_products (hr .Nonce), laneRels_products (hr .Commit), laneProducts]
/-- The tables of a verifier, read at lane x. -/
theorem tables_at (hn : n.isSome ↔ 0 < fresh) (pn : ∀ P ∈ n, IsPart P (20 * fresh) (r .Nonce))
    (pc : IsPart c (24 * attempts) (r .Commit)) (hr : ∀ side c, (r side c).map (·.1.length) = products side proof) {x : ℕ}
    (hx : x < 16) :
    (∀ s < (laneProducts proof fresh attempts).sum, seqOf (tableOf (n.map (·.factors, (products .Nonce proof).sum))
      (c.factors, (products .Commit proof).sum)) (x * (laneProducts proof fresh attempts).sum + s) =
        (factorsOf (proofLane r fresh attempts x)).getD s 0) ∧
    ∀ j < (laneProducts proof fresh attempts).length, seqOf (tableOf (n.map (·.linear, (products .Nonce proof).length))
      (c.linear, (products .Commit proof).length)) (x * (laneProducts proof fresh attempts).length + j) =
        (constsOf (proofLane r fresh attempts x)).getD j 0 := by
  have lane (y : ℕ) (hy : y < 16) :
      ((n.map (·.factors, (products .Nonce proof).sum)).elim [] (fun m => laneOf m.1 m.2 y) ++
        laneOf c.factors (products .Commit proof).sum y = factorsOf (proofLane r fresh attempts y)) ∧
      (n.map (·.linear, (products .Nonce proof).length)).elim [] (fun m => laneOf m.1 m.2 y) ++
        laneOf c.linear (products .Commit proof).length y = constsOf (proofLane r fresh attempts y) := by
    obtain ⟨a, b⟩ := pc.lane (hr .Commit) hy
    rw [proofLane, factorsOf_append, constsOf, List.map_append, a, b, show 96 * attempts = 4 * (24 * attempts) by omega]
    cases n with
    | none =>
      obtain rfl : fresh = 0 := by simpa using hn
      exact ⟨rfl, rfl⟩
    | some P =>
      obtain ⟨a', b'⟩ := (pn P rfl).lane (hr .Nonce) hy
      rw [show 80 * fresh = 4 * (20 * fresh) by omega]
      exact ⟨congrArg (· ++ _) a', congrArg (· ++ _) b'⟩
  refine ⟨fun s hs => ?_, fun j hj => ?_⟩
  · rw [seqOf, tableOf, flatMap_range_getD _ (fun y hy => by
      rw [(lane y hy).1, factorsOf_length, proofLane_products hr]) hx hs, (lane x hx).1]
  · rw [seqOf, tableOf, flatMap_range_getD _ (fun y hy => by
      rw [(lane y hy).2, constsOf, List.length_map, ← proofLane_products (fresh := fresh) (attempts := attempts) hr y,
        List.length_map]) hx hj, (lane x hx).2]

theorem assembles : Assembles := by
  intro proof fresh attempts n₁ n₂ c₁ c₂ r₁ r₂ _ _ h₁ h₂ p₁ p₂ q₁ q₂ hr
  have r₁' (side c) := (hr side c).1
  have r₂' (side c) := (hr side c).2
  have cnt (side : Side) : (factorsOf (r₁ side 0)).length = (products side proof).sum := by rw [factorsOf_length, r₁']
  have len (side : Side) : (r₁ side 0).length = (products side proof).length := by rw [← r₁' side 0, List.length_map]
  have same (side : Side) (c : ℕ) : (r₁ side c).length = (r₂ side c).length := by
    simpa using congrArg List.length ((r₁' side c).trans (r₂' side c).symm)
  simp only [cnt, len]
  have lane (x : ℕ) (hx : x < 16) := lane_iff (proofLane_products (fresh := fresh) (attempts := attempts) r₁' x)
    (proofLane_products (fresh := fresh) (attempts := attempts) r₂' x)
  have split (x : ℕ) : List.Forall₂ Adder.Holds (proofLane r₁ fresh attempts x) (proofLane r₂ fresh attempts x) ↔
      (∀ k ∈ List.range (80 * fresh), List.Forall₂ Adder.Holds (r₁ .Nonce (x + 16 * k)) (r₂ .Nonce (x + 16 * k))) ∧
      ∀ k ∈ List.range (96 * attempts), List.Forall₂ Adder.Holds (r₁ .Commit (x + 16 * k)) (r₂ .Commit (x + 16 * k)) := by
    rw [proofLane, proofLane, forall₂_append_iff (by simp only [laneRels, List.length_flatMap, same]), laneRels, laneRels,
      laneRels, laneRels, forall₂_flatMap_iff _ fun k => same _ _, forall₂_flatMap_iff _ fun k => same _ _]
  refine Iff.trans (forall₂_congr fun x hx => Iff.trans (forall₂_congr fun j hj => ?_) ((lane x hx).trans (split x))) ?_
  · obtain ⟨a, b⟩ := tables_at h₁ p₁ q₁ r₁' hx
    obtain ⟨a', b'⟩ := tables_at h₂ p₂ q₂ r₂' hx
    rw [b j hj, b' j hj, Finset.sum_congr rfl fun t ht => ?_]
    have lt : slotOf (laneProducts proof fresh attempts) j t < (laneProducts proof fresh attempts).sum :=
      slotOf_lt hj (List.getD_eq_getElem _ 0 hj ▸ Finset.mem_range.1 ht)
    exact congrArg₂ (· * ·) (a _ lt) (a' _ lt)
  · simp only [imp_and, forall_and]
    rw [lanes_iff (p := fun c => List.Forall₂ Adder.Holds (r₁ .Nonce c) (r₂ .Nonce c)),
      lanes_iff (p := fun c => List.Forall₂ Adder.Holds (r₁ .Commit c) (r₂ .Commit c)),
      show 16 * (80 * fresh) = 1280 * fresh by omega, show 16 * (96 * attempts) = 1536 * attempts by omega]
    exact and_congr_left' ⟨fun h _ => h, fun h c hc => h (by omega) c hc⟩

end Refine.Nunatak
