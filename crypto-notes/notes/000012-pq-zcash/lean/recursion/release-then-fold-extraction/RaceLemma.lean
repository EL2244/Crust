import Mathlib
open Finset Filter Topology
/-! The race lemma (Lemma 1). -/
namespace Race
variable {O T : Type} [Fintype O] [DecidableEq T]
/-- expectation of g over n i.i.d. trials with law p -/
def E (p : O → ℝ) : ℕ → (List O → ℝ) → ℝ
  | 0, g => g []
  | n+1, g => ∑ o, p o * E p n (fun l => g (o :: l))
def upd (S : Finset T) : Option (T × Bool) → Finset T
  | some x => insert x.1 S
  | none => S
/-- sum of h over the trials that Race(t) executes; S = values seen so far -/
def acc (v : O → Option (T × Bool)) (K : ℕ) (t : T) (h : O → ℝ) : Finset T → List O → ℝ
  | _, [] => 0
  | S, o :: l => if K ≤ (S.erase t).card then 0 else
      h o + if v o = some (t, true) then 0 else acc v K t h (upd S (v o)) l
def hit (v : O → Option (T × Bool)) (t : T) (o : O) : ℝ := if v o = some (t, true) then 1 else 0
variable (p : O → ℝ)
lemma E_aff (h1 : ∑ o, p o = 1) (n : ℕ) (c : ℝ) (g : List O → ℝ) :
    E p n (fun l => c + g l) = c + E p n g := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => simp only [E, ih, mul_add, sum_add_distrib, ← sum_mul, h1, one_mul]
lemma E_zero (n : ℕ) : E p n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [E, ih]
lemma E_const (h1 : ∑ o, p o = 1) (n : ℕ) (c : ℝ) : E p n (fun _ => c) = c := by
  simpa [E_zero] using E_aff p h1 n c (fun _ => 0)
lemma E_mono (h0 : ∀ o, 0 ≤ p o) (n : ℕ) (f g : List O → ℝ) (h : ∀ l, f l ≤ g l) : E p n f ≤ E p n g := by
  induction n generalizing f g with
  | zero => exact h _
  | succ n ih => exact sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (ih _ _ fun l => h _) (h0 o)
lemma E_sum {I : Type} (U : Finset I) (n : ℕ) (g : I → List O → ℝ) :
    E p n (fun l => ∑ i ∈ U, g i l) = ∑ i ∈ U, E p n (g i) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih => simp only [E, ih, mul_sum]; rw [sum_comm]
variable (v : O → Option (T × Bool)) (K : ℕ)
lemma E_step (h1 : ∑ o, p o = 1) (t : T) (h : O → ℝ) (n : ℕ) (S : Finset T) (hs : ¬ K ≤ (S.erase t).card) :
    E p (n+1) (acc v K t h S) = ∑ o, p o * h o +
      ∑ o, p o * if v o = some (t, true) then 0 else E p n (acc v K t h (upd S (v o))) := by
  rw [← sum_add_distrib]
  simp only [E, acc, hs, ite_false]
  refine sum_congr rfl fun o _ => ?_
  rw [E_aff p h1, mul_add]
  by_cases ho : v o = some (t, true)
  · simp [ho, E_zero]
  · simp [ho]
/-- Wald's identity for the race, every horizon n -/
theorem wald (h1 : ∑ o, p o = 1) (t : T) (h : O → ℝ) (n : ℕ) (S : Finset T) :
    E p n (acc v K t h S) = (∑ o, p o * h o) * E p n (acc v K t (fun _ => 1) S) := by
  induction n generalizing S with
  | zero => simp [E, acc]
  | succ n ih =>
    by_cases hs : K ≤ (S.erase t).card
    · simp [E, acc, hs, E_zero]
    · rw [E_step p v K h1 t h n S hs, E_step p v K h1 t _ n S hs]
      simp only [mul_one, h1, mul_add]
      congr 1
      rw [mul_sum]
      refine sum_congr rfl fun o _ => ?_
      by_cases ho : v o = some (t, true)
      · simp [ho]
      · simp only [ho, ite_false, ih]; ring
omit [Fintype O] in
lemma acc_nonneg (t : T) (h : O → ℝ) (hh : ∀ o, 0 ≤ h o) (l : List O) (S : Finset T) : 0 ≤ acc v K t h S l := by
  induction l generalizing S with
  | nil => exact le_rfl
  | cons o l ih =>
    simp only [acc]; split_ifs
    · exact le_rfl
    · simpa using hh o
    · exact add_nonneg (hh o) (ih _)
omit [Fintype O] in
lemma hit_nonneg (t : T) (o : O) : 0 ≤ hit v t o := by unfold hit; split_ifs <;> norm_num
omit [Fintype O] in
lemma own_le_one (t : T) (l : List O) (S : Finset T) : acc v K t (hit v t) S l ≤ 1 := by
  induction l generalizing S with
  | nil => simp [acc]
  | cons o l ih =>
    simp only [acc]; split_ifs with a b
    · norm_num
    · simp [hit, b]
    · simpa [hit, b] using ih _
lemma sub_upd (S : Finset T) (x : Option (T × Bool)) : S ⊆ upd S x := by
  cases x with
  | none => exact Subset.rfl
  | some x => exact subset_insert _ _
omit [Fintype O] in
lemma own_sum (l : List O) (S U D : Finset T) (hD : D ⊆ S) (hd : Disjoint D U) (hK : D.card ≤ K) :
    ∑ t ∈ U, acc v K t (hit v t) S l + D.card ≤ K := by
  induction l generalizing S U D with
  | nil => simpa [acc] using hK
  | cons o l ih =>
    have key : ∀ t, ¬ (v o = some (t, true) ∧ ¬ K ≤ (S.erase t).card) →
        acc v K t (hit v t) S (o :: l) ≤ acc v K t (hit v t) (upd S (v o)) l := by
      intro t ht
      simp only [acc]; split_ifs with a b
      · exact acc_nonneg v K t _ (hit_nonneg v t) _ _
      · exact absurd ⟨b, a⟩ ht
      · simp [hit, b]
    by_cases hx : ∃ t ∈ U, v o = some (t, true) ∧ ¬ K ≤ (S.erase t).card
    · obtain ⟨t, tU, hv, hk⟩ := hx
      have tD : t ∉ D := fun h => disjoint_left.1 hd h tU
      have c1 : D.card ≤ (S.erase t).card :=
        card_le_card fun x hx => mem_erase.2 ⟨fun e => tD (e ▸ hx), hD hx⟩
      have i := ih (upd S (v o)) (U.erase t) (insert t D)
        (by rw [hv]; exact insert_subset_insert _ hD)
        (by rw [disjoint_insert_left]; exact ⟨by simp, hd.mono_right (erase_subset _ _)⟩)
        (by rw [card_insert_of_notMem tD]; omega)
      rw [card_insert_of_notMem tD] at i
      rw [← add_sum_erase U _ tU]
      have a := own_le_one v K t (o :: l) S
      have b : ∑ u ∈ U.erase t, acc v K u (hit v u) S (o :: l) ≤ _ :=
        sum_le_sum fun u hu => key u (by
          rintro ⟨e, -⟩; rw [hv] at e; exact (mem_erase.1 hu).1 (by simpa using e.symm))
      push_cast at i; linarith
    · have i := ih (upd S (v o)) U D (hD.trans (sub_upd _ _)) hd hK
      have b : ∑ u ∈ U, acc v K u (hit v u) S (o :: l) ≤ _ :=
        sum_le_sum fun u hu => key u fun e => hx ⟨u, hu, e⟩
      linarith
variable (h0 : ∀ o, 0 ≤ p o) (h1 : ∑ o, p o = 1) (n : ℕ) (U : Finset T)
include h0 h1
/-- sum over t of Pr[Race(t) ends own within n trials] ≤ K -/
lemma own_mass_upto : ∑ t ∈ U, E p n (acc v K t (hit v t) ∅) ≤ K := by
  rw [← E_sum, ← E_const p h1 n (K : ℝ)]
  exact E_mono p h0 n _ _ fun l => by simpa using own_sum v K l ∅ U ∅ (by simp) (by simp) (by simp)
omit h1 in
lemma E_acc_nonneg (t : T) (h : O → ℝ) (hh : ∀ o, 0 ≤ h o) : 0 ≤ E p n (acc v K t h ∅) := by
  rw [← E_zero p n]; exact E_mono p h0 n _ _ fun l => acc_nonneg v K t h hh l _
/-- entry mass e t ≤ mass of the trials showing (t, true); expected trials of Race(t), weighted by e t and summed, ≤ K -/
lemma trials_upto (e : T → ℝ) (he : ∀ t, e t ≤ ∑ o, p o * hit v t o) :
    ∑ t ∈ U, e t * E p n (acc v K t (fun _ => 1) ∅) ≤ K := by
  refine le_trans (sum_le_sum fun t _ => ?_) (own_mass_upto p v K h0 h1 n U)
  rw [wald p v K h1 t (hit v t)]
  exact mul_le_mul_of_nonneg_right (he t) (E_acc_nonneg p v K h0 n t _ fun _ => zero_le_one)
/-- entry masses m t ≤ e, weighted by the probability that Race(t) ends own -/
lemma marked_upto (m : T → ℝ) (e : ℝ) (e0 : 0 ≤ e) (hm : ∀ t, m t ≤ e) :
    ∑ t ∈ U, m t * E p n (acc v K t (hit v t) ∅) ≤ K * e := by
  have := mul_le_mul_of_nonneg_left (own_mass_upto p v K h0 h1 n U) e0
  rw [mul_sum] at this; rw [mul_comm]
  exact le_trans (sum_le_sum fun t _ =>
    mul_le_mul_of_nonneg_right (hm t) (E_acc_nonneg p v K h0 n t _ (hit_nonneg v t))) this
/-- cl o = class of a trial; entry in class c has mass ≤ mu -/
lemma class_upto {C : Type} [Fintype C] [DecidableEq C] (cl : O → C) (A : T → C → ℝ) (mu : ℝ) (m0 : 0 ≤ mu)
    (hA : ∀ t c, A t c ≤ mu) :
    ∑ t ∈ U, ∑ c, A t c * E p n (acc v K t (fun o => if cl o = c then hit v t o else 0) ∅) ≤ K * mu := by
  refine le_trans (sum_le_sum fun t _ => ?_) (marked_upto p v K h0 h1 n U (fun _ => mu) mu m0 fun _ => le_rfl)
  have : E p n (acc v K t (hit v t) ∅)
      = ∑ c, E p n (acc v K t (fun o => if cl o = c then hit v t o else 0) ∅) := by
    rw [wald p v K h1 t (hit v t), sum_congr rfl fun c _ => wald p v K h1 t _ n ∅, ← sum_mul, sum_comm]
    congr 1; refine sum_congr rfl fun o _ => ?_
    rw [← mul_sum]; simp
  rw [this, mul_sum]
  refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (hA t c) (E_acc_nonneg p v K h0 n t _ fun o => ?_)
  split_ifs
  · exact hit_nonneg v t o
  · exact le_rfl
/-- X t o ≥ 0 is the cost of trial o inside Race(t) -/
lemma payment_upto (e : T → ℝ) (he : ∀ t, e t ≤ ∑ o, p o * hit v t o) (X : T → O → ℝ) (hX : ∀ t o, 0 ≤ X t o) :
    ∑ t ∈ U, e t * E p n (acc v K t (X t) ∅) ≤ ∑ t ∈ U, ∑ o, p o * X t o := by
  refine sum_le_sum fun t _ => ?_
  have a : E p n (acc v K t (hit v t) ∅) ≤ 1 := by
    rw [← E_const p h1 n 1]; exact E_mono p h0 n _ _ fun l => own_le_one v K t l _
  rw [wald p v K h1 t (hit v t)] at a
  rw [wald p v K h1 t (X t)]
  have b := mul_le_mul_of_nonneg_right (he t) (E_acc_nonneg p v K h0 n t _ fun _ => zero_le_one)
  have c : 0 ≤ ∑ o, p o * X t o := sum_nonneg fun o _ => mul_nonneg (h0 o) (hX t o)
  nlinarith [mul_le_mul_of_nonneg_left (b.trans a) c]

/-! The whole race. The first n trials give a lower approximation that grows with n, and its limit is the
expectation over an infinite sequence of trials. -/
/-- the expected sum of h over all the trials that the race for t reads -/
noncomputable def total (t : T) (h : O → ℝ) : ℝ := ⨆ n, E p n (acc v K t h ∅)
/-- the mass α_t of the trials that show (t, 1) -/
def alpha (t : T) : ℝ := ∑ o, p o * hit v t o

lemma E_acc_succ (t : T) (h : O → ℝ) (hh : ∀ o, 0 ≤ h o) (n : ℕ) (S : Finset T) :
    E p n (acc v K t h S) ≤ E p (n+1) (acc v K t h S) := by
  induction n generalizing S with
  | zero =>
    rw [show E p 0 (acc v K t h S) = 0 from rfl, ← E_zero p 1]
    exact E_mono p h0 _ _ _ fun l => acc_nonneg v K t h hh l _
  | succ n ih =>
    by_cases hs : K ≤ (S.erase t).card
    · simp [E, acc, hs, E_zero]
    · rw [E_step p v K h1 t h n S hs, E_step p v K h1 t h (n+1) S hs]
      refine add_le_add le_rfl (sum_le_sum fun o _ => mul_le_mul_of_nonneg_left ?_ (h0 o))
      split_ifs
      exacts [le_rfl, ih _]
/-- for α_t > 0 the approximations converge to the total -/
theorem tendsto_total (t : T) (ht : 0 < alpha p v t) (h : O → ℝ) (hh : ∀ o, 0 ≤ h o) :
    Tendsto (fun n => E p n (acc v K t h ∅)) atTop (𝓝 (total p v K t h)) := by
  refine tendsto_atTop_ciSup (monotone_nat_of_le_succ fun n => E_acc_succ p v K h0 h1 t h hh n _)
    ⟨(∑ o, p o * h o) / alpha p v t, ?_⟩
  rintro _ ⟨n, rfl⟩
  have := payment_upto p v K h0 h1 n {t} (fun t => alpha p v t) (fun _ => le_rfl) (fun _ => h) fun _ => hh
  simp only [sum_singleton] at this
  rw [le_div_iff₀ ht]; linarith

variable (hU : ∀ t ∈ U, 0 < alpha p v t)
include hU
/-- the first bound: the probabilities that the races end own add up to at most K -/
theorem own_mass : ∑ t ∈ U, total p v K t (hit v t) ≤ K :=
  le_of_tendsto' (tendsto_finset_sum U fun t ht => tendsto_total p v K h0 h1 t (hU t ht) _ (hit_nonneg v t))
    fun n => own_mass_upto p v K h0 h1 n U
/-- (a): the race for t is entered with probability e t ≤ α_t -/
theorem trials (e : T → ℝ) (he : ∀ t, e t ≤ alpha p v t) : ∑ t ∈ U, e t * total p v K t (fun _ => 1) ≤ K :=
  le_of_tendsto' (tendsto_finset_sum U fun t ht =>
      (tendsto_total p v K h0 h1 t (hU t ht) _ fun _ => zero_le_one).const_mul _)
    fun n => trials_upto p v K h0 h1 n U e he
/-- (b): the race for t is entered with probability e t ≤ ε -/
theorem marked (e : T → ℝ) (ε : ℝ) (e0 : 0 ≤ ε) (he : ∀ t, e t ≤ ε) :
    ∑ t ∈ U, e t * total p v K t (hit v t) ≤ K * ε :=
  le_of_tendsto' (tendsto_finset_sum U fun t ht =>
      (tendsto_total p v K h0 h1 t (hU t ht) _ (hit_nonneg v t)).const_mul _)
    fun n => marked_upto p v K h0 h1 n U e ε e0 he
/-- (c): cl o is the class of a trial, and the race for t is entered in class c with probability e t c ≤ μ -/
theorem same_class {C : Type} [Fintype C] [DecidableEq C] (cl : O → C) (e : T → C → ℝ) (μ : ℝ) (m0 : 0 ≤ μ)
    (he : ∀ t c, e t c ≤ μ) :
    ∑ t ∈ U, ∑ c, e t c * total p v K t (fun o => if cl o = c then hit v t o else 0) ≤ K * μ :=
  le_of_tendsto' (tendsto_finset_sum U fun t ht => tendsto_finset_sum _ fun c _ =>
      (tendsto_total p v K h0 h1 t (hU t ht) _ fun o => by
        split_ifs
        exacts [hit_nonneg v t o, le_rfl]).const_mul _)
    fun n => class_upto p v K h0 h1 n U cl e μ m0 he
/-- (d): the race for t pays X o on each of its trials o that shows the value t -/
theorem payment (e : T → ℝ) (he : ∀ t, e t ≤ alpha p v t) (X : O → ℝ) (hX : ∀ o, 0 ≤ X o) :
    ∑ t ∈ U, e t * total p v K t (fun o => if (v o).map Prod.fst = some t then X o else 0)
      ≤ ∑ o, p o * if (v o).isSome then X o else 0 := by
  have nn : ∀ t o, 0 ≤ if (v o).map Prod.fst = some t then X o else 0 := fun t o => by
    split_ifs
    exacts [hX o, le_rfl]
  refine le_of_tendsto' (tendsto_finset_sum U fun t ht =>
      (tendsto_total p v K h0 h1 t (hU t ht) _ (nn t)).const_mul _)
    fun n => (payment_upto p v K h0 h1 n U e he _ nn).trans ?_
  rw [sum_comm]
  refine sum_le_sum fun o _ => ?_
  rw [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (h0 o)
  cases v o with
  | none => simp
  | some x =>
    simp only [Option.map_some, Option.some.injEq, sum_ite_eq, Option.isSome_some, if_true]
    split_ifs
    exacts [le_rfl, hX o]

omit hU in
lemma own_upto_few (W : Finset T) (hW : ∀ o x, v o = some x → x.1 ∈ W) (t : T) (hK : (W.erase t).card < K)
    (n : ℕ) (S : Finset T) (hS : S ⊆ W) : E p n (acc v K t (hit v t) S) = 1 - (1 - alpha p v t) ^ n := by
  induction n generalizing S with
  | zero => simp [E, acc]
  | succ n ih =>
    rw [E_step p v K h1 t _ n S (not_le.2 ((card_le_card (erase_subset_erase t hS)).trans_lt hK))]
    have : ∀ o, p o * (if v o = some (t, true) then 0 else E p n (acc v K t (hit v t) (upd S (v o))))
        = (p o - p o * hit v t o) * (1 - (1 - alpha p v t) ^ n) := fun o => by
      rw [ih]
      · unfold hit; split_ifs <;> ring
      · cases hv : v o with
        | none => exact hS
        | some x => exact insert_subset (hW o x hv) hS
    simp only [this, ← sum_mul, sum_sub_distrib, h1]
    unfold alpha; ring
/-- The first bound is attained: if only the K values of U are ever shown, every race ends own. -/
theorem own_mass_eq (hW : ∀ o x, v o = some x → x.1 ∈ U) (hK : U.card = K) :
    ∑ t ∈ U, total p v K t (hit v t) = K := by
  suffices h : ∀ t ∈ U, total p v K t (hit v t) = 1 by rw [sum_congr rfl h]; simp [hK]
  intro t ht
  have a1 : alpha p v t ≤ 1 := by
    rw [← h1]
    exact sum_le_sum fun o _ => mul_le_of_le_one_right (h0 o) (by unfold hit; split_ifs <;> norm_num)
  have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - alpha p v t) (by linarith)
    (by linarith [hU t ht])).const_sub 1
  have h3 := (tendsto_total p v K h0 h1 t (hU t ht) _ (hit_nonneg v t)).congr fun n =>
    own_upto_few p v K h0 h1 U hW t (hK ▸ card_erase_lt_of_mem ht) n ∅ (empty_subset _)
  simpa using tendsto_nhds_unique h3 h2
end Race
#print axioms Race.wald
#print axioms Race.tendsto_total
#print axioms Race.own_mass
#print axioms Race.trials
#print axioms Race.marked
#print axioms Race.same_class
#print axioms Race.payment
#print axioms Race.own_mass_eq
