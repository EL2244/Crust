import SeedEngine.Proof.LinkTree

/-! # The tree of the link: whole lists

An honest list passes from the true first claim. A list that passes from a false first claim has a step at which a coin turns a
false value true. For fixed coins the claimed value is linear in the first claim and the parts, so points of these give points
of the claimed value and of each own claim. -/
noncomputable section
namespace SeedEngine.Proof.LinkTree
open Finset Function Classical Common Stage
open scoped ENNReal Polynomial
variable {K : Type} [CommRing K]

/-! ## Honest lists -/

/-- The honest list for the leaves `V`. It reads the leaves and the coins only. -/
def honest (V : List Bool → K) (d : ℕ) (z : ℕ → K) (i : ℕ) : K × K := (after 0 0 z i).part V d

/-- An honest part reads earlier coins only. -/
theorem honest_congr (V : List Bool → K) (d : ℕ) {z z' : ℕ → K} {i : ℕ} (h : ∀ j < i, z j = z' j) :
    honest V d z i = honest V d z' i := by
  rw [honest, honest, after_congr 0 (p' := 0) (fun _ _ => rfl) h]

/-- On any list with the same coins, the honest part of a state is the part of the honest list. -/
theorem part_after (V : List Bool → K) (d : ℕ) (c₀ : K) (p : ℕ → K × K) (z : ℕ → K) (i : ℕ) :
    (after c₀ p z i).part V d = honest V d z i :=
  part_congr (after_points c₀ p z 0 0 i).1 (after_points c₀ p z 0 0 i).2

section
variable [CharP K 2] {V : List Bool → K} {d : ℕ} {c₀ : K} {p : ℕ → K × K} {z : ℕ → K}

/-- An honest part keeps a true value true. At the end of a layer it makes any value true. -/
theorem true_succ {i : ℕ} (hi : i < parts d) (hp : p i = honest V d z i)
    (h : (after c₀ p z i).Ends ∨ (after c₀ p z i).c = (after c₀ p z i).truth V d) :
    (after c₀ p z (i + 1)).c = (after c₀ p z (i + 1)).truth V d := by
  rw [after_succ, truth_step (after_lt c₀ p z hi) (after_le c₀ p z i), hp, part_after]
  rcases h with e | e
  · rw [step_ends e, step_ends (t := ⟨_, _, (after c₀ p z i).truth V d⟩) e]
  · rw [← e]

/-- From a true value on, honest parts keep the value true. -/
theorem true_from {n : ℕ} (hn : (after c₀ p z n).c = (after c₀ p z n).truth V d)
    (hp : ∀ i, n ≤ i → i < parts d → p i = honest V d z i) {i : ℕ} (h : n ≤ i) (hi : i ≤ parts d) :
    (after c₀ p z i).c = (after c₀ p z i).truth V d := by
  induction i, h using Nat.le_induction with
  | base => exact hn
  | succ i h ih => exact true_succ (by omega) (hp i h (by omega)) (.inr (ih (by omega)))

omit [CharP K 2] in
/-- At a true value the honest part meets its claim. -/
theorem claim_of_true {i : ℕ} (hi : i < parts d) (hp : p i = honest V d z i)
    (h : (after c₀ p z i).c = (after c₀ p z i).truth V d) (e : (after c₀ p z i).Ends) :
    (p i).1 * (p i).2 = (after c₀ p z i).c := by
  rw [h, truth_ends (after_lt c₀ p z hi) e, hp, part_after]

/-- A list whose parts are honest passes from the true first claim, for all coins. -/
theorem accepts_of_honest (h₀ : c₀ = ∏ x : List.Vector Bool d, V x.toList)
    (hp : ∀ i < parts d, p i = (after c₀ p z i).part V d) : Accepts V d c₀ p z := by
  have hp' : ∀ i < parts d, p i = honest V d z i := fun i hi => (hp i hi).trans (part_after ..)
  have tr : ∀ i ≤ parts d, (after c₀ p z i).c = (after c₀ p z i).truth V d := fun i hi =>
    true_from (n := 0) (h₀.trans (truth_zero V d c₀).symm) (fun j _ => hp' j) (Nat.zero_le i) hi
  exact ⟨fun i hi => claim_of_true hi (hp' i hi) (tr i hi.le), (tr _ le_rfl).trans (truth_last ..)⟩

/-- The honest list passes from the true first claim, for all coins. -/
theorem accepts_honest (V : List Bool → K) (d : ℕ) (z : ℕ → K) :
    Accepts V d (∏ x : List.Vector Bool d, V x.toList) (honest V d z) z :=
  accepts_of_honest rfl fun _ _ => (part_after ..).symm
end

/-! ## A false first claim -/

/-- After `i` parts, all claims `A B = c` so far hold and the value is true. -/
def Holds (V : List Bool → K) (d : ℕ) (c₀ : K) (p : ℕ → K × K) (z : ℕ → K) (i : ℕ) : Prop :=
  (∀ j < i, (after c₀ p z j).Ends → (p j).1 * (p j).2 = (after c₀ p z j).c) ∧ (after c₀ p z i).c = (after c₀ p z i).truth V d

section
variable {V : List Bool → K} {d : ℕ} {c₀ : K} {p p' : ℕ → K × K} {z z' : ℕ → K}

theorem holds_last : Holds V d c₀ p z (parts d) ↔ Accepts V d c₀ p z := by rw [Holds, truth_last]; rfl

/-- The test after `i` parts reads the first `i` parts and coins only. -/
theorem holds_congr {i : ℕ} (hp : ∀ j < i, p j = p' j) (hz : ∀ j < i, z j = z' j) :
    Holds V d c₀ p z i ↔ Holds V d c₀ p' z' i := by
  rw [Holds, Holds, after_congr c₀ hp hz]
  refine and_congr_left fun _ => forall₂_congr fun j hj => ?_
  rw [after_congr c₀ (fun l h => hp l (by omega)) fun l h => hz l (by omega), hp j hj]

theorem accepts_congr (hp : ∀ j < parts d, p j = p' j) (hz : ∀ j < parts d, z j = z' j) :
    Accepts V d c₀ p z ↔ Accepts V d c₀ p' z' := by rw [← holds_last, ← holds_last, holds_congr hp hz]

variable [CharP K 2]

theorem holds_zero : Holds V d c₀ p z 0 ↔ c₀ = ∏ x : List.Vector Bool d, V x.toList := by
  rw [← truth_zero V d c₀]; exact ⟨And.right, fun h => ⟨fun _ h => absurd h (Nat.not_lt_zero _), h⟩⟩

/-- If the test fails after `i` parts, at most two values of coin `i` make it hold after the next part. -/
theorem holds_encard [IsDomain K] {i : ℕ} (hi : i < parts d) (h : ¬ Holds V d c₀ p z i) :
    {y | Holds V d c₀ p (update z i y) (i + 1)}.encard ≤ 2 := by
  have e : ∀ y, ∀ j ≤ i, after c₀ p (update z i y) j = after c₀ p z j := fun y j hj =>
    after_congr c₀ (fun _ _ => rfl) fun l hl => update_of_ne (by omega) ..
  by_cases a : ∀ j ≤ i, (after c₀ p z j).Ends → (p j).1 * (p j).2 = (after c₀ p z j).c
  · refine le_trans (Set.encard_le_encard fun y hy => ?_) (lucky_encard (after_lt c₀ p z hi) (after_le c₀ p z i)
      (fun c => h ⟨fun j hj => a j hj.le, c⟩) (a i le_rfl))
    have := hy.2
    rwa [after_succ, e y i le_rfl, update_self] at this
  · rw [Set.eq_empty_of_forall_notMem (s := {y | Holds V d c₀ p (update z i y) (i + 1)}) fun y hy => a fun j hj => by
      have := hy.1 j (by omega)
      rwa [e y j hj] at this]
    simp

/-- A list that passes from a false first claim has a step at which the value is false, the part meets its claim, and the coin
makes the value true. -/
theorem exists_lucky (h₀ : c₀ ≠ ∏ x : List.Vector Bool d, V x.toList) (h : Accepts V d c₀ p z) :
    ∃ i < parts d, (after c₀ p z i).c ≠ (after c₀ p z i).truth V d ∧
      ((after c₀ p z i).Ends → (p i).1 * (p i).2 = (after c₀ p z i).c) ∧
      (after c₀ p z (i + 1)).c = (after c₀ p z (i + 1)).truth V d := by
  by_contra n
  push Not at n
  have : ∀ i ≤ parts d, (after c₀ p z i).c ≠ (after c₀ p z i).truth V d := fun i hi => by
    induction i with
    | zero => exact fun e => h₀ (e.trans (truth_zero V d c₀))
    | succ i ih => exact n i hi (ih (by omega)) (h.1 i hi)
  exact this _ le_rfl (h.2.trans (truth_last ..).symm)

/-- If no coin turns a false value true at a part that meets its claim, no list passes from a false first claim. -/
theorem not_accepts (h₀ : c₀ ≠ ∏ x : List.Vector Bool d, V x.toList)
    (h : ∀ i < parts d, (after c₀ p z i).c ≠ (after c₀ p z i).truth V d →
      ((after c₀ p z i).Ends → (p i).1 * (p i).2 = (after c₀ p z i).c) →
      (after c₀ p z (i + 1)).c ≠ (after c₀ p z (i + 1)).truth V d) : ¬ Accepts V d c₀ p z := fun a =>
  let ⟨i, hi, h1, h2, h3⟩ := exists_lucky h₀ a
  h i hi h1 h2 h3
end

/-- If the test fails after `i` parts, a uniform coin makes it hold after the next part with chance at most `2 / |K|`. -/
theorem holds_step {K : Type} [Field K] [CharP K 2] [Fintype K] {V : List Bool → K} {d : ℕ} {c₀ : K} {p : ℕ → K × K} {z : ℕ → K}
    {i : ℕ} (hi : i < parts d) (h : ¬ Holds V d c₀ p z i) :
    mean (unif K) (fun y => ind (Holds V d c₀ p (update z i y) (i + 1))) ≤ 2 / Fintype.card K := by
  exact_mod_cast mean_unif_set _ 2 (holds_encard hi h)

/-- A dealer's rule whose part `i` reads the coins before `i` only. -/
def Causal (part : (ℕ → K) → ℕ → K × K) : Prop := ∀ z z' i, (∀ j < i, z j = z' j) → part z i = part z' i

theorem causal_honest (V : List Bool → K) (d : ℕ) : Causal (honest V d) := fun _ _ _ h => honest_congr V d h

/-- The first `n` coins, filled with zeros. -/
def coins {n : ℕ} (v : Fin n → K) (j : ℕ) : K := if h : j < n then v ⟨j, h⟩ else 0

theorem coins_update {n : ℕ} (v : Fin n → K) (i : Fin n) (y : K) : coins (update v i y) = update (coins v) i y := by
  funext j
  by_cases e : j = i
  · subst e; simp [coins]
  · rw [update_of_ne e, coins, coins]
    split_ifs with h
    · exact update_of_ne (fun k => e (congrArg Fin.val k)) ..
    · rfl

theorem mean_redraw {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A] (i : ι) (g : (ι → A) → ℝ≥0∞) :
    mean (unif (ι → A)) g = mean (unif (ι → A)) fun v => mean (unif A) fun a => g (update v i a) := by
  have := mean_unif_equiv (Involutive.toPerm (fun x : (ι → A) × A => (update x.1 i x.2, x.1 i)) fun x => by simp) fun x => g x.1
  rw [mean_unif_prod, mean_unif_prod] at this
  simp only [mean_const] at this
  exact this.symm

/-- Under fresh uniform coins, a dealer whose parts read earlier coins only passes from a false first claim with chance at most
`2 / |K|` for each part. -/
theorem accepts_fresh {K : Type} [Field K] [CharP K 2] [Fintype K] {V : List Bool → K} {d : ℕ} {c₀ : K}
    (h₀ : c₀ ≠ ∏ x : List.Vector Bool d, V x.toList) {part : (ℕ → K) → ℕ → K × K} (hp : Causal part) :
    mean (unif (Fin (parts d) → K)) (fun v => ind (Accepts V d c₀ (part (coins v)) (coins v))) ≤
      parts d * (2 / Fintype.card K) := by
  suffices h : ∀ i ≤ parts d, mean (unif (Fin (parts d) → K)) (fun v => ind (Holds V d c₀ (part (coins v)) (coins v) i)) ≤
      i * (2 / Fintype.card K) by simpa only [holds_last] using h _ le_rfl
  intro i hi
  induction i with
  | zero => simp [holds_zero, h₀]
  | succ i ih =>
    refine (mean_ind_mono _ (E' := fun v => Holds V d c₀ (part (coins v)) (coins v) i ∨
      ¬ Holds V d c₀ (part (coins v)) (coins v) i ∧ Holds V d c₀ (part (coins v)) (coins v) (i + 1))
        fun v _ h => by tauto).trans ((mean_ind_or_le ..).trans ?_)
    rw [Nat.cast_succ, add_mul, one_mul]
    refine add_le_add (ih (by omega)) ?_
    rw [mean_redraw (⟨i, hi⟩ : Fin (parts d))]
    refine mean_le _ fun v _ => ?_
    have e : ∀ y, ∀ j < i + 1, part (update (coins v) i y) j = part (coins v) j := fun y j hj =>
      hp _ _ _ fun l hl => update_of_ne (by omega) ..
    simp only [coins_update]
    by_cases h : Holds V d c₀ (part (coins v)) (coins v) i
    · refine (mean_le _ fun y _ => (ind_neg fun k => k.1 ?_).le).trans zero_le
      exact (holds_congr (fun j hj => e y j (by omega)) fun j hj => update_of_ne (by omega) ..).2 h
    · exact (mean_ind_mono _ fun y _ k => (holds_congr (e y) fun _ _ => rfl).1 k.2).trans (holds_step hi h)

/-! ## The claimed value is linear -/

section
variable (c₀ c₀' r : K) (p p' : ℕ → K × K) (z : ℕ → K)

theorem ends_iff (i : ℕ) : (after c₀ p z i).Ends ↔ (after c₀' p' z i).Ends := by
  simp only [Ends, (after_points c₀ p z c₀' p' i).1, (after_points c₀ p z c₀' p' i).2]

/-- The factors of the old value and of the two elements of the part in step `i`. They read the coins only. -/
def factors (z : ℕ → K) (i : ℕ) : K × K × K :=
  if (after 0 0 z i).Ends then (0, 1 + z i, z i) else
    let a := (after 0 0 z i).u.getD (after 0 0 z i).s.length 0
    (1, a + z i, a + z i ^ 2)

theorem after_succ_c (i : ℕ) : (after c₀ p z (i + 1)).c =
    (factors z i).1 * (after c₀ p z i).c + (factors z i).2.1 * (p i).1 + (factors z i).2.2 * (p i).2 := by
  by_cases e : (after c₀ p z i).Ends
  · simp only [after_succ, step_ends e, factors, if_pos ((ends_iff c₀ 0 p 0 z i).1 e)]; ring
  · simp only [after_succ, step_inside e, factors, if_neg (mt (ends_iff c₀ 0 p 0 z i).2 e), (after_points c₀ p z 0 0 i).1,
      (after_points c₀ p z 0 0 i).2]
    ring

theorem after_add (i : ℕ) : (after (c₀ + c₀') (p + p') z i).c = (after c₀ p z i).c + (after c₀' p' z i).c := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [after_succ_c, ih, Pi.add_apply, Prod.fst_add, Prod.snd_add]; ring

theorem after_smul (i : ℕ) : (after (r * c₀) (r • p) z i).c = r * (after c₀ p z i).c := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [after_succ_c, ih, Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- For fixed coins the claimed value is a linear map of the first claim and the parts. -/
def afterLinear (z : ℕ → K) (i : ℕ) : K × (ℕ → K × K) →ₗ[K] K where
  toFun x := (after x.1 x.2 z i).c
  map_add' x y := after_add x.1 y.1 x.2 y.2 z i
  map_smul' r x := after_smul x.1 r x.2 z i

/-- The claimed value as a sum, with factors that read the coins only. -/
theorem after_eq_sum (i : ℕ) : (after c₀ p z i).c = (∏ l ∈ range i, (factors z l).1) * c₀ +
    ∑ j ∈ range i, (∏ l ∈ Ioo j i, (factors z l).1) * ((factors z j).2.1 * (p j).1 + (factors z j).2.2 * (p j).2) := by
  induction i with
  | zero => simp [after]
  | succ i ih =>
    have e : ∀ j ∈ range i, ∏ l ∈ Ioo j (i + 1), (factors z l).1 = (factors z i).1 * ∏ l ∈ Ioo j i, (factors z l).1 :=
      fun j hj => by
        rw [show Ioo j (i + 1) = insert i (Ioo j i) by have := mem_range.1 hj; ext; simp; omega, prod_insert (by simp)]
    rw [after_succ_c, ih, prod_range_succ, sum_range_succ, show Ioo i (i + 1) = ∅ by ext; simp, prod_empty, mul_add, mul_sum,
      sum_congr rfl fun j hj => by rw [← mul_assoc, ← e j hj]]
    ring

theorem exists_combination (i : ℕ) : ∃ (κ : K) (a b : ℕ → K), ∀ (c₀ : K) (p : ℕ → K × K),
    (after c₀ p z i).c = κ * c₀ + ∑ j ∈ range i, (a j * (p j).1 + b j * (p j).2) :=
  ⟨∏ l ∈ range i, (factors z l).1, fun j => (∏ l ∈ Ioo j i, (factors z l).1) * (factors z j).2.1,
    fun j => (∏ l ∈ Ioo j i, (factors z l).1) * (factors z j).2.2, fun c₀ p => by rw [after_eq_sum]; simp only [mul_add, mul_assoc]⟩
end

/-! ## Points -/

section
variable {H : Type} {π : Points H K} {a : K} {S : Set H} {f : ℕ}

theorem shares_add {y y' : H → K} {v v' : K} (h : π.Shares a S f y v) (h' : π.Shares a S f y' v') :
    π.Shares a S f (fun j => y j + y' j) (v + v') := by
  obtain ⟨g, hd, hv, hy⟩ := h
  obtain ⟨g', hd', hv', hy'⟩ := h'
  exact ⟨g + g', (Polynomial.natDegree_add_le ..).trans (max_le hd hd'), by simp [hv, hv'], fun j hj => by simp [hy j hj, hy' j hj]⟩

theorem shares_scale (r : K) {y : H → K} {v : K} (h : π.Shares a S f y v) : π.Shares a S f (fun j => r * y j) (r * v) := by
  obtain ⟨g, hd, hv, hy⟩ := h
  exact ⟨Polynomial.C r * g, (Polynomial.natDegree_C_mul_le r g).trans hd, by simp [hv], fun j hj => by simp [hy j hj]⟩

theorem shares_mul {f' : ℕ} {y y' : H → K} {v v' : K} (h : π.Shares a S f y v) (h' : π.Shares a S f' y' v') :
    π.Shares a S (f + f') (fun j => y j * y' j) (v * v') := by
  obtain ⟨g, hd, hv, hy⟩ := h
  obtain ⟨g', hd', hv', hy'⟩ := h'
  exact ⟨g * g', Polynomial.natDegree_mul_le.trans (add_le_add hd hd'), by simp [hv, hv'], fun j hj => by simp [hy j hj, hy' j hj]⟩

theorem shares_mono {f' : ℕ} (hf : f ≤ f') {y : H → K} {v : K} (h : π.Shares a S f y v) : π.Shares a S f' y v :=
  let ⟨g, hd, e⟩ := h
  ⟨g, hd.trans hf, e⟩

theorem shares_sub {y y' : H → K} {v v' : K} (h : π.Shares a S f y v) (h' : π.Shares a S f y' v') :
    π.Shares a S f (fun j => y j - y' j) (v - v') := by
  simpa only [neg_one_mul, ← sub_eq_add_neg] using shares_add h (shares_scale (-1) h')

/-- Points of the first claim and of the parts give points of the claimed value. -/
theorem shares_after {c : H → K} {c₀ : K} {q : H → ℕ → K × K} {p : ℕ → K × K} (z : ℕ → K) {i : ℕ} (hc : π.Shares a S f c c₀)
    (hp : ∀ l < i, π.Shares a S f (fun j => (q j l).1) (p l).1 ∧ π.Shares a S f (fun j => (q j l).2) (p l).2) :
    π.Shares a S f (fun j => (after (c j) (q j) z i).c) (after c₀ p z i).c := by
  induction i with
  | zero => exact hc
  | succ i ih =>
    simp only [after_succ_c]
    exact shares_add (shares_add (shares_scale _ (ih fun l h => hp l (by omega))) (shares_scale _ (hp i (by omega)).1))
      (shares_scale _ (hp i (by omega)).2)

/-- Points of the leaves give points of their extension. -/
theorem shares_extend (u : List K) {W : H → List Bool → K} {V : List Bool → K}
    (h : ∀ x, x.length = u.length → π.Shares a S f (fun j => W j x) (V x)) :
    π.Shares a S f (fun j => extend u (W j)) (extend u V) := by
  induction u generalizing W V with
  | nil => exact h [] rfl
  | cons b u ih =>
    exact shares_add (shares_scale _ (ih fun x hx => h (false :: x) (by simp [hx])))
      (shares_scale _ (ih fun x hx => h (true :: x) (by simp [hx])))

/-- The claim `A B = c` on points: `A(j) B(j) - c(j)` is a point of degree `2f` of `A B - c`. -/
theorem shares_product {c : H → K} {c₀ : K} {q : H → ℕ → K × K} {p : ℕ → K × K} (z : ℕ → K) {i : ℕ} (hc : π.Shares a S f c c₀)
    (hp : ∀ l ≤ i, π.Shares a S f (fun j => (q j l).1) (p l).1 ∧ π.Shares a S f (fun j => (q j l).2) (p l).2) :
    π.Shares a S (f + f) (fun j => (q j i).1 * (q j i).2 - (after (c j) (q j) z i).c)
      ((p i).1 * (p i).2 - (after c₀ p z i).c) :=
  shares_sub (shares_mul (hp i le_rfl).1 (hp i le_rfl).2) (shares_mono (by omega) (shares_after z hc fun l h => hp l h.le))

/-- The last claim on points: `c(j)` less the extension of the points of the leaves is a point of degree `f` of its error. -/
theorem shares_last {c : H → K} {c₀ : K} {q : H → ℕ → K × K} {p : ℕ → K × K} (z : ℕ → K) {d : ℕ} {W : H → List Bool → K}
    {V : List Bool → K} (hc : π.Shares a S f c c₀)
    (hp : ∀ l < parts d, π.Shares a S f (fun j => (q j l).1) (p l).1 ∧ π.Shares a S f (fun j => (q j l).2) (p l).2)
    (hV : ∀ x, x.length = d → π.Shares a S f (fun j => W j x) (V x)) :
    π.Shares a S f (fun j => (after (c j) (q j) z (parts d)).c - extend (after (c j) (q j) z (parts d)).u (W j))
      ((after c₀ p z (parts d)).c - extend (after c₀ p z (parts d)).u V) := by
  simp only [fun j => (after_points (c j) (q j) z c₀ p (parts d)).1]
  exact shares_sub (shares_after z hc hp) (shares_extend _ fun x hx => hV x (hx.trans (after_last c₀ p z d).1))
end

end SeedEngine.Proof.LinkTree
