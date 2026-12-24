import SeedEngine.Proof.Tree
import SeedEngine.Proof.LinkJoin

/-! # The tree of the link in any order: whole lists

An honest list passes from the true first claim. A list that passes from a false first claim has a step at which a coin turns a
false value true. For fixed coins the claimed value is linear in the first claim and the parts, so points of these give points
of the claimed value and of each own claim. -/
noncomputable section
namespace SeedEngine.Proof.TreeAt
open Finset Function Classical Common Stage
open scoped ENNReal Polynomial
open LinkTree (Causal coins coins_update mean_redraw shares_add shares_scale shares_mul shares_mono shares_sub shares_extend)
variable {K : Type} [CommRing K] {pos : ℕ → ℕ}

/-! ## Honest lists -/

/-- The honest list for the leaves `V`. It reads the leaves and the coins only. -/
def honest (pos : ℕ → ℕ) (V : List Bool → K) (d : ℕ) (z : ℕ → K) (i : ℕ) : K × K := (afterAt pos 0 0 z i).partAt pos V d

/-- An honest part reads earlier coins only. -/
theorem honest_congr (V : List Bool → K) (d : ℕ) {z z' : ℕ → K} {i : ℕ} (h : ∀ j < i, z j = z' j) :
    honest pos V d z i = honest pos V d z' i := by
  rw [honest, honest, after_congr pos 0 (p' := 0) (fun _ _ => rfl) h]

/-- On any list with the same coins, the honest part of a state is the part of the honest list. -/
theorem part_after (V : List Bool → K) (d : ℕ) (c₀ : K) (p : ℕ → K × K) (z : ℕ → K) (i : ℕ) :
    (afterAt pos c₀ p z i).partAt pos V d = honest pos V d z i :=
  part_congr pos (after_points pos c₀ p z 0 0 i).1 (after_points pos c₀ p z 0 0 i).2

section
variable [CharP K 2] {V : List Bool → K} {d : ℕ} {c₀ : K} {p : ℕ → K × K} {z : ℕ → K}

/-- An honest part keeps a true value true. At the end of a layer it makes any value true. -/
theorem true_succ {i : ℕ} (hi : i < parts d) (hp : p i = honest pos V d z i)
    (h : (afterAt pos c₀ p z i).Ends ∨ (afterAt pos c₀ p z i).c = (afterAt pos c₀ p z i).truthAt pos V d) :
    (afterAt pos c₀ p z (i + 1)).c = (afterAt pos c₀ p z (i + 1)).truthAt pos V d := by
  rw [after_succ, truth_step (after_lt pos c₀ p z hi) (after_le pos c₀ p z i), hp, part_after]
  rcases h with e | e
  · rw [step_ends e, step_ends (t := ⟨_, _, (afterAt pos c₀ p z i).truthAt pos V d⟩) e]
  · rw [← e]

/-- From a true value on, honest parts keep the value true. -/
theorem true_from {n : ℕ} (hn : (afterAt pos c₀ p z n).c = (afterAt pos c₀ p z n).truthAt pos V d)
    (hp : ∀ i, n ≤ i → i < parts d → p i = honest pos V d z i) {i : ℕ} (h : n ≤ i) (hi : i ≤ parts d) :
    (afterAt pos c₀ p z i).c = (afterAt pos c₀ p z i).truthAt pos V d := by
  induction i, h using Nat.le_induction with
  | base => exact hn
  | succ i h ih => exact true_succ (by omega) (hp i h (by omega)) (.inr (ih (by omega)))

omit [CharP K 2] in
/-- At a true value the honest part meets its claim. -/
theorem claim_of_true {i : ℕ} (hi : i < parts d) (hp : p i = honest pos V d z i)
    (h : (afterAt pos c₀ p z i).c = (afterAt pos c₀ p z i).truthAt pos V d) (e : (afterAt pos c₀ p z i).Ends) :
    (p i).1 * (p i).2 = (afterAt pos c₀ p z i).c := by
  rw [h, truth_ends (after_lt pos c₀ p z hi) e, hp, part_after]

/-- A list whose parts are honest passes from the true first claim, for all coins. -/
theorem accepts_of_honest (h₀ : c₀ = ∏ x : List.Vector Bool d, V x.toList)
    (hp : ∀ i < parts d, p i = (afterAt pos c₀ p z i).partAt pos V d) : AcceptsAt pos V d c₀ p z := by
  have hp' : ∀ i < parts d, p i = honest pos V d z i := fun i hi => (hp i hi).trans (part_after ..)
  have tr : ∀ i ≤ parts d, (afterAt pos c₀ p z i).c = (afterAt pos c₀ p z i).truthAt pos V d := fun i hi =>
    true_from (n := 0) (h₀.trans (truth_zero V d c₀).symm) (fun j _ => hp' j) (Nat.zero_le i) hi
  exact ⟨fun i hi => claim_of_true hi (hp' i hi) (tr i hi.le), (tr _ le_rfl).trans (truth_last ..)⟩

/-- The honest list passes from the true first claim, for all coins. -/
theorem accepts_honest (V : List Bool → K) (d : ℕ) (z : ℕ → K) :
    AcceptsAt pos V d (∏ x : List.Vector Bool d, V x.toList) (honest pos V d z) z :=
  accepts_of_honest rfl fun _ _ => (part_after ..).symm
end

/-! ## A false first claim -/

/-- After `i` parts, all claims `A B = c` so far hold and the value is true. -/
def Holds (pos : ℕ → ℕ) (V : List Bool → K) (d : ℕ) (c₀ : K) (p : ℕ → K × K) (z : ℕ → K) (i : ℕ) : Prop :=
  (∀ j < i, (afterAt pos c₀ p z j).Ends → (p j).1 * (p j).2 = (afterAt pos c₀ p z j).c) ∧
    (afterAt pos c₀ p z i).c = (afterAt pos c₀ p z i).truthAt pos V d

section
variable {V : List Bool → K} {d : ℕ} {c₀ : K} {p p' : ℕ → K × K} {z z' : ℕ → K}

theorem holds_last : Holds pos V d c₀ p z (parts d) ↔ AcceptsAt pos V d c₀ p z := by rw [Holds, truth_last]; rfl

/-- The test after `i` parts reads the first `i` parts and coins only. -/
theorem holds_congr {i : ℕ} (hp : ∀ j < i, p j = p' j) (hz : ∀ j < i, z j = z' j) :
    Holds pos V d c₀ p z i ↔ Holds pos V d c₀ p' z' i := by
  rw [Holds, Holds, after_congr pos c₀ hp hz]
  refine and_congr_left fun _ => forall₂_congr fun j hj => ?_
  rw [after_congr pos c₀ (fun l h => hp l (by omega)) fun l h => hz l (by omega), hp j hj]

theorem accepts_congr (hp : ∀ j < parts d, p j = p' j) (hz : ∀ j < parts d, z j = z' j) :
    AcceptsAt pos V d c₀ p z ↔ AcceptsAt pos V d c₀ p' z' := by rw [← holds_last, ← holds_last, holds_congr hp hz]

variable [CharP K 2]

theorem holds_zero : Holds pos V d c₀ p z 0 ↔ c₀ = ∏ x : List.Vector Bool d, V x.toList := by
  rw [← truth_zero V d c₀]; exact ⟨And.right, fun h => ⟨fun _ h => absurd h (Nat.not_lt_zero _), h⟩⟩

/-- If the test fails after `i` parts, at most two values of coin `i` make it hold after the next part. -/
theorem holds_encard [IsDomain K] {i : ℕ} (hi : i < parts d) (h : ¬ Holds pos V d c₀ p z i) :
    {y | Holds pos V d c₀ p (update z i y) (i + 1)}.encard ≤ 2 := by
  have e : ∀ y, ∀ j ≤ i, afterAt pos c₀ p (update z i y) j = afterAt pos c₀ p z j := fun y j hj =>
    after_congr pos c₀ (fun _ _ => rfl) fun l hl => update_of_ne (by omega) ..
  by_cases a : ∀ j ≤ i, (afterAt pos c₀ p z j).Ends → (p j).1 * (p j).2 = (afterAt pos c₀ p z j).c
  · refine le_trans (Set.encard_le_encard fun y hy => ?_) (lucky_encard (after_lt pos c₀ p z hi) (after_le pos c₀ p z i)
      (fun c => h ⟨fun j hj => a j hj.le, c⟩) (a i le_rfl))
    have := hy.2
    rwa [after_succ, e y i le_rfl, update_self] at this
  · rw [Set.eq_empty_of_forall_notMem (s := {y | Holds pos V d c₀ p (update z i y) (i + 1)}) fun y hy => a fun j hj => by
      have := hy.1 j (by omega)
      rwa [e y j hj] at this]
    simp

/-- A list that passes from a false first claim has a step at which the value is false, the part meets its claim, and the coin
makes the value true. -/
theorem exists_lucky (h₀ : c₀ ≠ ∏ x : List.Vector Bool d, V x.toList) (h : AcceptsAt pos V d c₀ p z) :
    ∃ i < parts d, (afterAt pos c₀ p z i).c ≠ (afterAt pos c₀ p z i).truthAt pos V d ∧
      ((afterAt pos c₀ p z i).Ends → (p i).1 * (p i).2 = (afterAt pos c₀ p z i).c) ∧
      (afterAt pos c₀ p z (i + 1)).c = (afterAt pos c₀ p z (i + 1)).truthAt pos V d := by
  by_contra n
  push Not at n
  have : ∀ i ≤ parts d, (afterAt pos c₀ p z i).c ≠ (afterAt pos c₀ p z i).truthAt pos V d := fun i hi => by
    induction i with
    | zero => exact fun e => h₀ (e.trans (truth_zero V d c₀))
    | succ i ih => exact n i hi (ih (by omega)) (h.1 i hi)
  exact this _ le_rfl (h.2.trans (truth_last ..).symm)

/-- If no coin turns a false value true at a part that meets its claim, no list passes from a false first claim. -/
theorem not_accepts (h₀ : c₀ ≠ ∏ x : List.Vector Bool d, V x.toList)
    (h : ∀ i < parts d, (afterAt pos c₀ p z i).c ≠ (afterAt pos c₀ p z i).truthAt pos V d →
      ((afterAt pos c₀ p z i).Ends → (p i).1 * (p i).2 = (afterAt pos c₀ p z i).c) →
      (afterAt pos c₀ p z (i + 1)).c ≠ (afterAt pos c₀ p z (i + 1)).truthAt pos V d) : ¬ AcceptsAt pos V d c₀ p z := fun a =>
  let ⟨i, hi, h1, h2, h3⟩ := exists_lucky h₀ a
  h i hi h1 h2 h3
end

/-- If the test fails after `i` parts, a uniform coin makes it hold after the next part with chance at most `2 / |K|`. -/
theorem holds_step {K : Type} [Field K] [CharP K 2] [Fintype K] {V : List Bool → K} {d : ℕ} {c₀ : K} {p : ℕ → K × K} {z : ℕ → K}
    {i : ℕ} (hi : i < parts d) (h : ¬ Holds pos V d c₀ p z i) :
    mean (unif K) (fun y => ind (Holds pos V d c₀ p (update z i y) (i + 1))) ≤ 2 / Fintype.card K := by
  exact_mod_cast mean_unif_set _ 2 (holds_encard hi h)

theorem causal_honest (V : List Bool → K) (d : ℕ) : Causal (honest pos V d) := fun _ _ _ h => honest_congr V d h

/-- Under fresh uniform coins, a dealer whose parts read earlier coins only passes from a false first claim with chance at most
`2 / |K|` for each part. -/
theorem accepts_fresh {K : Type} [Field K] [CharP K 2] [Fintype K] {V : List Bool → K} {d : ℕ} {c₀ : K}
    (h₀ : c₀ ≠ ∏ x : List.Vector Bool d, V x.toList) {part : (ℕ → K) → ℕ → K × K} (hp : Causal part) :
    mean (unif (Fin (parts d) → K)) (fun v => ind (AcceptsAt pos V d c₀ (part (coins v)) (coins v))) ≤
      parts d * (2 / Fintype.card K) := by
  suffices h : ∀ i ≤ parts d, mean (unif (Fin (parts d) → K)) (fun v => ind (Holds pos V d c₀ (part (coins v)) (coins v) i)) ≤
      i * (2 / Fintype.card K) by simpa only [holds_last] using h _ le_rfl
  intro i hi
  induction i with
  | zero => simp [holds_zero, h₀]
  | succ i ih =>
    refine (mean_ind_mono _ (E' := fun v => Holds pos V d c₀ (part (coins v)) (coins v) i ∨
      ¬ Holds pos V d c₀ (part (coins v)) (coins v) i ∧ Holds pos V d c₀ (part (coins v)) (coins v) (i + 1))
        fun v _ h => by tauto).trans ((mean_ind_or_le ..).trans ?_)
    rw [Nat.cast_succ, add_mul, one_mul]
    refine add_le_add (ih (by omega)) ?_
    rw [mean_redraw (⟨i, hi⟩ : Fin (parts d))]
    refine mean_le _ fun v _ => ?_
    have e : ∀ y, ∀ j < i + 1, part (update (coins v) i y) j = part (coins v) j := fun y j hj =>
      hp _ _ _ fun l hl => update_of_ne (by omega) ..
    simp only [coins_update]
    by_cases h : Holds pos V d c₀ (part (coins v)) (coins v) i
    · refine (mean_le _ fun y _ => (ind_neg fun k => k.1 ?_).le).trans zero_le
      exact (holds_congr (fun j hj => e y j (by omega)) fun j hj => update_of_ne (by omega) ..).2 h
    · exact (mean_ind_mono _ fun y _ k => (holds_congr (e y) fun _ _ => rfl).1 k.2).trans (holds_step hi h)

/-! ## The claimed value is linear -/

section
variable (c₀ c₀' r : K) (p p' : ℕ → K × K) (z : ℕ → K)

theorem ends_iff (i : ℕ) : (afterAt pos c₀ p z i).Ends ↔ (afterAt pos c₀' p' z i).Ends := by
  simp only [Ends, (after_points pos c₀ p z c₀' p' i).1, (after_points pos c₀ p z c₀' p' i).2]

/-- The factors of the old value and of the two elements of the part in step `i`. They read the coins only. -/
def factors (pos : ℕ → ℕ) (z : ℕ → K) (i : ℕ) : K × K × K :=
  if (afterAt pos 0 0 z i).Ends then (0, 1 + z i, z i) else
    let a := (afterAt pos 0 0 z i).u.getD (afterAt pos 0 0 z i).s.length 0
    (1, a + z i, a + z i ^ 2)

theorem after_succ_c (i : ℕ) : (afterAt pos c₀ p z (i + 1)).c =
    (factors pos z i).1 * (afterAt pos c₀ p z i).c + (factors pos z i).2.1 * (p i).1 + (factors pos z i).2.2 * (p i).2 := by
  by_cases e : (afterAt pos c₀ p z i).Ends
  · simp only [after_succ, step_ends e, factors, if_pos ((ends_iff c₀ 0 p 0 z i).1 e)]; ring
  · simp only [after_succ, step_inside e, factors, if_neg (mt (ends_iff c₀ 0 p 0 z i).2 e), (after_points pos c₀ p z 0 0 i).1,
      (after_points pos c₀ p z 0 0 i).2]
    ring

theorem after_add (i : ℕ) : (afterAt pos (c₀ + c₀') (p + p') z i).c = (afterAt pos c₀ p z i).c + (afterAt pos c₀' p' z i).c := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [after_succ_c, ih, Pi.add_apply, Prod.fst_add, Prod.snd_add]; ring

theorem after_smul (i : ℕ) : (afterAt pos (r * c₀) (r • p) z i).c = r * (afterAt pos c₀ p z i).c := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [after_succ_c, ih, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- For fixed coins the claimed value is a linear map of the first claim and the parts. -/
def afterLinear (pos : ℕ → ℕ) (z : ℕ → K) (i : ℕ) : K × (ℕ → K × K) →ₗ[K] K where
  toFun x := (afterAt pos x.1 x.2 z i).c
  map_add' x y := after_add x.1 y.1 x.2 y.2 z i
  map_smul' r x := after_smul x.1 r x.2 z i

/-- The claimed value as a sum, with factors that read the coins only. -/
theorem after_eq_sum (i : ℕ) : (afterAt pos c₀ p z i).c = (∏ l ∈ range i, (factors pos z l).1) * c₀ +
    ∑ j ∈ range i, (∏ l ∈ Ioo j i, (factors pos z l).1) * ((factors pos z j).2.1 * (p j).1 + (factors pos z j).2.2 * (p j).2) := by
  induction i with
  | zero => simp [afterAt]
  | succ i ih =>
    have e : ∀ j ∈ range i, ∏ l ∈ Ioo j (i + 1), (factors pos z l).1 = (factors pos z i).1 * ∏ l ∈ Ioo j i, (factors pos z l).1 :=
      fun j hj => by
        rw [show Ioo j (i + 1) = insert i (Ioo j i) by have := mem_range.1 hj; ext; simp; omega, prod_insert (by simp)]
    rw [after_succ_c, ih, prod_range_succ, sum_range_succ, show Ioo i (i + 1) = ∅ by ext; simp, prod_empty, mul_add, mul_sum,
      sum_congr rfl fun j hj => by rw [← mul_assoc, ← e j hj]]
    ring

theorem exists_combination (i : ℕ) : ∃ (κ : K) (a b : ℕ → K), ∀ (c₀ : K) (p : ℕ → K × K),
    (afterAt pos c₀ p z i).c = κ * c₀ + ∑ j ∈ range i, (a j * (p j).1 + b j * (p j).2) :=
  ⟨∏ l ∈ range i, (factors pos z l).1, fun j => (∏ l ∈ Ioo j i, (factors pos z l).1) * (factors pos z j).2.1,
    fun j => (∏ l ∈ Ioo j i, (factors pos z l).1) * (factors pos z j).2.2,
    fun c₀ p => by rw [after_eq_sum]; simp only [mul_add, mul_assoc]⟩
end

/-! ## Points -/

section
variable {H : Type} {π : Points H K} {a : K} {S : Set H} {f : ℕ}

/-- Points of the first claim and of the parts give points of the claimed value. -/
theorem shares_after {c : H → K} {c₀ : K} {q : H → ℕ → K × K} {p : ℕ → K × K} (z : ℕ → K) {i : ℕ} (hc : π.Shares a S f c c₀)
    (hp : ∀ l < i, π.Shares a S f (fun j => (q j l).1) (p l).1 ∧ π.Shares a S f (fun j => (q j l).2) (p l).2) :
    π.Shares a S f (fun j => (afterAt pos (c j) (q j) z i).c) (afterAt pos c₀ p z i).c := by
  induction i with
  | zero => exact hc
  | succ i ih =>
    simp only [after_succ_c]
    exact shares_add (shares_add (shares_scale _ (ih fun l h => hp l (by omega))) (shares_scale _ (hp i (by omega)).1))
      (shares_scale _ (hp i (by omega)).2)

/-- The claim `A B = c` on points: `A(j) B(j) - c(j)` is a point of degree `2f` of `A B - c`. -/
theorem shares_product {c : H → K} {c₀ : K} {q : H → ℕ → K × K} {p : ℕ → K × K} (z : ℕ → K) {i : ℕ} (hc : π.Shares a S f c c₀)
    (hp : ∀ l ≤ i, π.Shares a S f (fun j => (q j l).1) (p l).1 ∧ π.Shares a S f (fun j => (q j l).2) (p l).2) :
    π.Shares a S (f + f) (fun j => (q j i).1 * (q j i).2 - (afterAt pos (c j) (q j) z i).c)
      ((p i).1 * (p i).2 - (afterAt pos c₀ p z i).c) :=
  shares_sub (shares_mul (hp i le_rfl).1 (hp i le_rfl).2) (shares_mono (by omega) (shares_after z hc fun l h => hp l h.le))

/-- The last claim on points: `c(j)` less the extension of the points of the leaves is a point of degree `f` of its error. -/
theorem shares_last {c : H → K} {c₀ : K} {q : H → ℕ → K × K} {p : ℕ → K × K} (z : ℕ → K) {d : ℕ} {W : H → List Bool → K}
    {V : List Bool → K} (hc : π.Shares a S f c c₀)
    (hp : ∀ l < parts d, π.Shares a S f (fun j => (q j l).1) (p l).1 ∧ π.Shares a S f (fun j => (q j l).2) (p l).2)
    (hV : ∀ x, x.length = d → π.Shares a S f (fun j => W j x) (V x)) :
    π.Shares a S f (fun j => (afterAt pos (c j) (q j) z (parts d)).c - extend (afterAt pos (c j) (q j) z (parts d)).u (W j))
      ((afterAt pos c₀ p z (parts d)).c - extend (afterAt pos c₀ p z (parts d)).u V) := by
  simp only [fun j => (after_points pos (c j) (q j) z c₀ p (parts d)).1]
  exact shares_sub (shares_after z hc hp) (shares_extend _ fun x hx => hV x (hx.trans (after_last pos c₀ p z d).1))
end

/-- A dealer with no slack passes all own claims of its list, for all exponents and coins. -/
theorem link_accepts {K R B : Type} [Field K] [CharP K 2] [Fintype R] [Fintype B] {n d : ℕ} [NeZero n] {w : K}
    (hw : orderOf w = n) (at' : B ↪ List.Vector Bool d) (χ : R → ZMod n) (c : R → B → ℤ) (y : R → ℤ)
    (β : B → Bool) (h : ∀ t, ∑ i, c t i * (β i).toNat = y t) (z : ℕ → K) :
    AcceptsAt pos (placed at' (fun i => leaf w (leafExponent χ c i) (β i).toNat) 1) d (w ^ (∑ t, χ t * (y t : ZMod n)).val)
      (honest pos (placed at' (fun i => leaf w (leafExponent χ c i) (β i).toNat) 1) d z) z := by
  rw [(first_true hw at' χ c y 0 β fun t => by simp [h t]).2 (by simp)]
  exact accepts_honest _ d z

end SeedEngine.Proof.TreeAt
