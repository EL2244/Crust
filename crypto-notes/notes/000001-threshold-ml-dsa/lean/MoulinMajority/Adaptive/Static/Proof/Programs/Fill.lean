-- Counterpart under static corruption: `MoulinMajority.Proof.Programs.Fill`.
import MoulinMajority.Adaptive.Static.Proof.Programs.Assign
open Moulin
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Finset Shared.Games Moulin.Proof

def setCell (v : Dealt) (b : Bool) (N : ℕ) (a : Fp) : Dealt := fun b' k => if b' = b ∧ k = N then a else v b' k
def nextCur (x : Relation Affine) (n : Bool → ℕ) : Bool → ℕ := fun b => if x.mask = some b then n b + 1 else n b
def fillFlight : List (Relation Affine) → (Bool → ℕ) → List Fp → Dealt → Dealt
  | x :: c, n, y :: ys, v => fillFlight c (nextCur x n) ys (x.mask.elim v fun b => setCell v b (n b) (x.truth v - y))
  | _, _, _, v => v
def flightCells : List (Relation Affine) → (Bool → ℕ) → Finset (Bool × ℕ)
  | [], _ => ∅
  | x :: c, n => x.mask.elim ∅ (fun b => {(b, n b)}) ∪ flightCells c (nextCur x n)
def entries (c : List (Relation Affine)) (n : Bool → ℕ) (y : List Fp) : List OpenedRelation :=
  (List.zipWith (fun c r => (c.pairs, c.v - r)) c (assign c n).1).zip y
def ReadsBelow (n : Bool → ℕ) (x : Relation Affine) : Prop := ∀ v v' : Dealt, (∀ b k, k < n b → v b k = v' b k) → x.truth v = x.truth v'

theorem entries_cons (x : Relation Affine) (c : List (Relation Affine)) (n : Bool → ℕ) (y : Fp) (ys : List Fp) :
    entries (x :: c) n (y :: ys) = ((x.pairs, x.v - x.mask.elim 0 fun b => cell b (n b)), y) :: entries c (nextCur x n) ys := rfl
theorem flightCells_range : ∀ (c : List (Relation Affine)) (n : Bool → ℕ), ∀ z ∈ flightCells c n,
    n z.1 ≤ z.2 ∧ z.2 < n z.1 + masksOf c z.1
  | [], _ => by simp [flightCells]
  | x :: c, n => by
    intro z hz
    simp only [flightCells, mem_union] at hz
    rcases hz with hz | hz
    · cases hm : x.mask with
      | none => simp [hm] at hz
      | some b => simp [hm] at hz; subst hz; simp [masksOf, hm]
    · have := flightCells_range c (nextCur x n) z hz
      simp only [nextCur, masksOf, List.countP_cons] at this ⊢
      split_ifs at this with h <;> simp_all <;> omega
theorem fillFlight_off : ∀ (c : List (Relation Affine)) (n : Bool → ℕ) (y : List Fp) (v : Dealt) (b : Bool) (k : ℕ),
    (b, k) ∉ flightCells c n → fillFlight c n y v b k = v b k
  | [], _, _, _, _, _, _ => rfl
  | _ :: _, _, [], _, _, _, _ => rfl
  | x :: c, n, y :: ys, v, b, k, h => by
    simp only [flightCells, mem_union, not_or] at h
    rw [fillFlight, fillFlight_off c _ ys _ b k h.2]
    cases hm : x.mask with
    | none => rfl
    | some b₀ =>
      have : ¬ (b = b₀ ∧ k = n b₀) := fun e => h.1 (by rw [hm, e.1, e.2]; simp)
      simp [setCell, this]
theorem onPoints_sub (v : Dealt) (P : List (Affine × Affine)) (a m : Affine) :
    onPoints (read v) (P, a - m) = onPoints (read v) (P, a) - m v := by
  simp only [onPoints, read, AffineMap.coe_sub, Pi.sub_apply]; ring
theorem setCell_below {n₀ n : Bool → ℕ} (h : ∀ b, n₀ b ≤ n b) (v : Dealt) (b : Bool) (a : Fp) :
    ∀ b' k, k < n₀ b' → setCell v b (n b) a b' k = v b' k := by
  intro b' k hk
  have : ¬ (b' = b ∧ k = n b) := fun e => by rw [e.1] at hk; have := h b; omega
  simp [setCell, this]
theorem nextCur_ge (x : Relation Affine) (n : Bool → ℕ) (b : Bool) : n b ≤ nextCur x n b := by
  simp only [nextCur]; split_ifs <;> omega
theorem not_mem_rest {x : Relation Affine} {c : List (Relation Affine)} {n : Bool → ℕ} {b : Bool} (hm : x.mask = some b) :
    (b, n b) ∉ flightCells c (nextCur x n) := fun h => by
  have := (flightCells_range c _ _ h).1; simp [nextCur, hm] at this
theorem fillFlight_dep {n₀ : Bool → ℕ} : ∀ (c : List (Relation Affine)) (n : Bool → ℕ) (y : List Fp) (v v' : Dealt),
    y.length = c.length → (∀ x ∈ c, ReadsBelow n₀ x) → (∀ b, n₀ b ≤ n b) → (∀ b k, k < n₀ b → v b k = v' b k) →
    ∀ z ∈ flightCells c n, fillFlight c n y v z.1 z.2 = fillFlight c n y v' z.1 z.2
  | [], _, _, _, _, _, _, _, _ => by simp [flightCells]
  | x :: c, n, y :: ys, v, v', hy, hr, hn, hv => by
    intro z hz
    have hx : x.truth v = x.truth v' := hr x (by simp) v v' hv
    have hn' : ∀ b, n₀ b ≤ nextCur x n b := fun b => (hn b).trans (nextCur_ge x n b)
    simp only [flightCells, mem_union] at hz
    simp only [fillFlight]
    cases hm : x.mask with
    | none =>
      simp only [hm, Option.elim] at hz ⊢
      rcases hz with hz | hz
      · simp at hz
      · exact fillFlight_dep c _ ys v v' (by simpa using hy) (fun x hx => hr x (by simp [hx])) hn' hv z hz
    | some b =>
      simp only [hm, Option.elim] at hz ⊢
      rcases hz with hz | hz
      · simp only [mem_singleton] at hz; subst hz
        rw [fillFlight_off c _ ys _ _ _ (not_mem_rest hm), fillFlight_off c _ ys _ _ _ (not_mem_rest hm)]
        simp [setCell, hx]
      · refine fillFlight_dep c _ ys _ _ (by simpa using hy) (fun x hx => hr x (by simp [hx])) hn' (fun b' k hk => ?_) z hz
        rw [setCell_below hn, setCell_below hn, hv b' k hk] <;> exact hk
theorem results_fill {n₀ : Bool → ℕ} : ∀ (c : List (Relation Affine)) (n : Bool → ℕ) (y : List Fp) (v : Dealt),
    y.length = c.length → (∀ x ∈ c, ReadsBelow n₀ x) → (∀ b, n₀ b ≤ n b) →
    ∀ z ∈ c.zip (results c n y), ∀ b, z.1.mask = some b → ∃ N, (b, N) ∈ flightCells c n ∧
      z.2.2 = cell b N + z.2.1 • (1 : Affine) ∧ fillFlight c n y v b N = z.1.truth v - z.2.1
  | [], _, _, _, _, _, _ => by simp
  | x :: c, n, y :: ys, v, hy, hr, hn => by
    intro z hz b hb
    have hn' : ∀ b, n₀ b ≤ nextCur x n b := fun b => (hn b).trans (nextCur_ge x n b)
    rw [results_cons, List.zip_cons_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · change x.mask = some b at hb
      refine ⟨n b, by simp [flightCells, hb], by simp [hb], ?_⟩
      simp only [fillFlight, hb, Option.elim]
      rw [fillFlight_off c _ ys _ _ _ (not_mem_rest hb)]
      simp [setCell]
    · obtain ⟨N, h₁, h₂, h₃⟩ := results_fill c (nextCur x n) ys (x.mask.elim v fun b => setCell v b (n b) (x.truth v - y))
        (by simpa using hy) (fun x hx => hr x (by simp [hx])) hn' z hz b hb
      refine ⟨N, by simp only [flightCells, mem_union]; exact Or.inr h₁, h₂, ?_⟩
      simp only [fillFlight]
      rw [h₃]
      congr 1
      apply hr z.1 (List.mem_cons_of_mem _ (List.of_mem_zip hz).1)
      intro b' k hk
      cases x.mask with
      | none => rfl
      | some b₀ => exact setCell_below hn v b₀ _ b' k hk
theorem met_cons {v : Dealt} {e : OpenedRelation} {l : List OpenedRelation} : Met v (e :: l) ↔ onPoints (read v) e.1 = e.2 ∧ Met v l := by
  simp [Met]
theorem met_append {v : Dealt} {l l' : List OpenedRelation} : Met v (l ++ l') ↔ Met v l ∧ Met v l' := by
  simp only [Met, List.mem_append]; exact ⟨fun h => ⟨fun y hy => h y (.inl hy), fun y hy => h y (.inr hy)⟩, fun h y hy => hy.elim (h.1 y) (h.2 y)⟩
theorem met_fill : ∀ (c : List (Relation Affine)) (n : Bool → ℕ) (y : List Fp) (v : Dealt), y.length = c.length →
    Met v (entries c n y) → ∀ z ∈ flightCells c n, v z.1 z.2 = fillFlight c n y v z.1 z.2
  | [], _, _, _, _, _ => by simp [flightCells]
  | x :: c, n, y :: ys, v, hy, hm => by
    rw [entries_cons, met_cons] at hm
    intro z hz
    simp only [flightCells, mem_union] at hz
    simp only [fillFlight]
    cases hx : x.mask with
    | none =>
      simp only [hx, Option.elim] at hz ⊢
      rcases hz with hz | hz
      · simp at hz
      · exact met_fill c _ ys v (by simpa using hy) hm.2 z hz
    | some b =>
      simp only [hx, Option.elim] at hz hm ⊢
      have hv : v b (n b) = x.truth v - y := by
        have := hm.1; rw [onPoints_sub] at this; simp only [Relation.truth]; simp only [cell] at this ⊢
        change onPoints (read v) (x.pairs, x.v) - v b (n b) = y at this; linear_combination -this
      have hs : setCell v b (n b) (x.truth v - y) = v := by
        funext b' k; simp only [setCell]; split_ifs with h
        · rw [h.1, h.2, hv]
        · rfl
      rw [hs]
      rcases hz with hz | hz
      · simp only [mem_singleton] at hz; subst hz
        rw [fillFlight_off c _ ys _ _ _ (not_mem_rest hx)]
      · exact met_fill c _ ys v (by simpa using hy) hm.2 z hz
theorem met_filled {n₀ : Bool → ℕ} : ∀ (c : List (Relation Affine)) (n : Bool → ℕ) (y : List Fp) (v w : Dealt),
    y.length = c.length → (∀ x ∈ c, ReadsBelow n₀ x) → (∀ b, n₀ b ≤ n b) →
    (∀ z ∈ flightCells c n, w z.1 z.2 = fillFlight c n y v z.1 z.2) → (∀ b k, k < n₀ b → w b k = v b k) →
    (Met w (entries c n y) ↔ ∀ z ∈ c.zip (results c n y), z.1.mask = none → z.2.1 = z.1.truth w)
  | [], _, _, _, _, _, _, _, _, _ => by simp [entries, Met, results]
  | x :: c, n, y :: ys, v, w, hy, hr, hn, hc, hw => by
    have hn' : ∀ b, n₀ b ≤ nextCur x n b := fun b => (hn b).trans (nextCur_ge x n b)
    have hxw : x.truth w = x.truth v := hr x (by simp) w v hw
    let v₁ := x.mask.elim v fun b => setCell v b (n b) (x.truth v - y)
    have hv₁ : ∀ b k, k < n₀ b → w b k = v₁ b k := fun b k hk => by
      rw [hw b k hk]; cases hx : x.mask with
      | none => simp [v₁, hx]
      | some b₀ => simp only [v₁, hx, Option.elim]; exact (setCell_below hn v b₀ _ b k hk).symm
    have ih := met_filled c (nextCur x n) ys v₁ w (by simpa using hy) (fun x hx => hr x (by simp [hx])) hn'
      (fun z hz => by rw [hc z (by simp only [flightCells, mem_union]; exact Or.inr hz)]; rfl) hv₁
    rw [entries_cons, met_cons, ih, results_cons, List.zip_cons_cons, List.forall_mem_cons]
    apply and_congr_left'
    cases hx : x.mask with
    | none =>
      simp only [Option.elim, sub_zero, Relation.truth]
      exact ⟨fun h _ => h.symm, fun h => (h trivial).symm⟩
    | some b =>
      simp only [Option.elim, reduceCtorEq, false_implies, iff_true]
      rw [onPoints_sub]
      have hb := hc (b, n b) (by simp [flightCells, hx])
      simp only [fillFlight, hx, Option.elim] at hb
      rw [fillFlight_off c _ ys _ _ _ (not_mem_rest hx)] at hb
      simp only [setCell, and_self, if_true] at hb
      change x.truth w - w b (n b) = y
      rw [hb, hxw]; ring
end MoulinMajority.Adaptive
