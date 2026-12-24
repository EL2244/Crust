import LowerBounds.CoinStores.Main

/-! # Linear stores at 17 of 25, and controls

The premises of the lower bounds are met at the real numbers, by the least stores and by the store on pairs. Each control
drops one condition and shows a store under the bound. -/

set_option linter.unusedSectionVars false

noncomputable section

namespace LowerBounds.CoinStores.Witness

open Finset LowerBounds.Entropy Moulin
open scoped Classical

/-- Uniform secrets. -/
def flat (X : Type) [Fintype X] : X → ℝ := fun _ => 1 / Fintype.card X

theorem flat_pos (X : Type) [Fintype X] (x : X) : 0 < flat X x :=
  one_div_pos.2 (by exact_mod_cast Fintype.card_pos_iff.2 ⟨x⟩)

theorem flat_prob (X : Type) [Fintype X] [Nonempty X] : IsProb (flat X) :=
  ⟨fun x => (flat_pos X x).le, by simp [flat]⟩

theorem choose_lt : Nat.choose 25 (25 - 17 + 1) < P := by decide +kernel

/-- At 17 of 25, modulo the prime `P`, a store for squares with 20 residues at each party is private under uniform
secrets, and each nine parties of each private store hold 180 residues or more. -/
theorem squares_real :
    (∃ s : LinearStore (ZMod P) (fun _ : Fin 25 => ZMod P) 17 1 square, (∀ i, s.d i = 20) ∧ s.Private (flat _)) ∧
    ∀ s : LinearStore (ZMod P) (fun _ : Fin 25 => ZMod P) 17 1 square, s.Private (flat _) →
      ∀ H : Finset (Fin 25), H.card = 9 → 180 ≤ ∑ i ∈ H, s.d i := by
  refine ⟨?_, fun s hs H hH => ?_⟩
  · obtain ⟨s, hd, hs⟩ := (storesExist P 25 17 (by norm_num) (by norm_num) choose_lt).1 1
    exact ⟨s, fun i => by rw [hd, counts.2.2.1]; norm_num, hs _ (flat_prob _)⟩
  · have := (squaresAtLeast P 25 17 (by norm_num) (by norm_num) (by norm_num) 1 s _ (flat_prob _) (flat_pos _) hs H hH).1
    rw [counts.2.2.1, le_div_iff₀ (by norm_num)] at this
    have : ((180 : ℕ) : ℚ) ≤ (∑ i ∈ H, s.d i : ℕ) := by push_cast at this ⊢; linarith
    exact_mod_cast this

/-- At 17 of 25, each coin on sums of bits that is not constant has a private store with 120,175 residues at each party,
and each nine parties of each private store hold 1,081,575 residues or more. -/
theorem coins_real (n : ℕ) (E : (Fin n → ZMod 2) → ZMod P) (hE : ∃ u v, E u ≠ E v) :
    let target := fun (S : Finset (Fin 25)) (x : Fin 25 → Fin n → ZMod 2) => E (∑ i ∈ S, x i)
    (∃ s : LinearStore (ZMod P) (fun _ : Fin 25 => Fin n → ZMod 2) 17 1 target,
      (∀ i, s.d i = 120175) ∧ s.Private (flat _)) ∧
    ∀ s : LinearStore (ZMod P) (fun _ : Fin 25 => Fin n → ZMod 2) 17 1 target, s.Private (flat _) →
      ∀ H : Finset (Fin 25), H.card = 9 → 1081575 ≤ ∑ i ∈ H, s.d i := by
  intro target
  refine ⟨?_, fun s hs H hH => ?_⟩
  · obtain ⟨s, hd, hs⟩ := (storesExist P 25 17 (by norm_num) (by norm_num) choose_lt).2 _ target 1
    exact ⟨s, fun i => by rw [hd, counts.2.2.2.1]; norm_num, hs _ (flat_prob _)⟩
  · obtain ⟨h1, h2⟩ := (bitsAreCoins P 25 17 n E (by norm_num)).2 (by norm_num) hE
    have := (coinsAtLeast P 25 17 _ target (by norm_num) (by norm_num) h1 h2 1 s _ (flat_prob _) (flat_pos _) hs H hH).1
    rw [counts.2.2.2.1, le_div_iff₀ (by norm_num)] at this
    have : ((1081575 : ℕ) : ℚ) ≤ (∑ i ∈ H, s.d i : ℕ) := by push_cast at this ⊢; linarith
    exact_mod_cast this

theorem mass_equiv {Ω α : Type} [Fintype Ω] {w : Ω → ℝ} (e : Ω ≃ Ω) (hw : ∀ ω, w (e ω) = w ω) (X : Ω → α) {a b : α}
    (h : ∀ ω, X ω = a ↔ X (e ω) = b) : mass w X a = mass w X b := by
  rw [mass_eq_sum, mass_eq_sum, ← e.sum_comp fun ω => if X ω = b then w ω else 0]
  exact sum_congr rfl fun ω _ => if_congr (h ω) (hw ω).symm rfl

/-- Shares are uniform if a shift of the masks moves them by any list of sum zero, and moves no residue outside. -/
theorem uniform_of_shift {F : Type} [Field F] [Fintype F] {N : ℕ} {Y : Fin N → Type} [∀ i, Fintype (Y i)] {T q : ℕ}
    {target : Finset (Fin N) → (∀ i, Y i) → F} (s : LinearStore F Y T q target) (ν : (∀ i, Fin q → Y i) → ℝ)
    (H : Finset (Fin N)) (S : Fin q → Finset (Fin N)) (hS : ∀ l, (S l).card = T ∧ H ⊆ S l)
    (h : ∀ δ : Fin q → H → F, (∀ l, ∑ i, δ l i = 0) → ∃ r, (∀ k : Σ i, Fin (s.d i), k.1 ∉ H → s.U.mulVec r k = 0) ∧
      ∀ l (i : H), ∑ c, s.form l (S l) i c * s.U.mulVec r ⟨i, c⟩ = δ l i) : s.SharesUniform ν H := by
  refine ⟨S, hS, fun z z' hz known => ?_⟩
  intro view
  obtain ⟨r, h1, h2⟩ := h (z' - z) fun l => by simp only [Pi.sub_apply, sum_sub_distrib, hz, sub_self]
  have res : ∀ (ω : s.Dealing) i c, s.residues (ω.1, ω.2 + r) i c = s.residues ω i c + s.U.mulVec r ⟨i, c⟩ :=
    fun ω i c => by
      simp only [LinearStore.residues, Matrix.mulVec_add, Pi.add_apply]
      ring
  have key : ∀ ω : s.Dealing, view (ω.1, ω.2 + r) = ((view ω).1 + (z' - z), (view ω).2) := fun ω => by
    refine Prod.ext (funext fun l => funext fun i => ?_) (Prod.ext rfl (funext fun i => funext fun c => ?_))
    · simp only [view, LinearStore.share, res, mul_add, sum_add_distrib, Pi.add_apply, h2]
      ring
    · simp only [view, res, h1 ⟨i, c⟩ i.2, add_zero]
  refine mass_equiv ((Equiv.refl _).prodCongr (Equiv.addRight r)) (fun _ => rfl) view fun ω => ?_
  show _ ↔ view (ω.1, ω.2 + r) = _
  rw [key]
  generalize view ω = v
  obtain ⟨v, v'⟩ := v
  simp only [Prod.mk.injEq]
  exact and_congr_left fun _ => ⟨fun e => by rw [e, add_sub_cancel], fun e => by linear_combination e⟩

section OnPairs
variable (F : Type) [Field F] [Fintype F] (n T : ℕ)

/-- Masks, one for each ordered pair, enter a residue as a difference. -/
def pairMasks : Matrix (Σ _ : Fin (n + 1), Fin n) (Fin ((n + 1) * (n + 1))) F := fun k z =>
  (if z = finProdFinEquiv (k.1, k.1.succAbove k.2) then 1 else 0) -
    if z = finProdFinEquiv (k.1.succAbove k.2, k.1) then 1 else 0

theorem pairMasks_mulVec (r : Fin (n + 1) → Fin (n + 1) → F) (k : Σ _ : Fin (n + 1), Fin n) :
    (pairMasks F n).mulVec (fun z => r (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2) k =
      r k.1 (k.1.succAbove k.2) - r (k.1.succAbove k.2) k.1 := by
  simp only [Matrix.mulVec, dotProduct, pairMasks, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq',
    mem_univ, if_true, Equiv.symm_apply_apply]

theorem sum_partners (S : Finset (Fin (n + 1))) (i : Fin (n + 1)) (hi : i ∈ S) (f : Fin (n + 1) → F) :
    ∑ c : Fin n, (if i.succAbove c ∈ S then 1 else 0) * f (i.succAbove c) = ∑ j ∈ S, f j - f i := by
  have := Fin.sum_univ_succAbove (fun j => (if j ∈ S then 1 else 0) * f j) i
  simp only [ite_mul, one_mul, zero_mul, sum_ite_mem, univ_inter, if_pos hi] at this ⊢
  rw [this]
  ring

/-- The store on pairs: one masked product for each partner. -/
def onPairs : LinearStore F (fun _ : Fin (n + 1) => F) T 1 square where
  d _ := n
  masks := (n + 1) * (n + 1)
  U := pairMasks F n
  ψ x k := x k.1 0 * x (k.1.succAbove k.2) 0
  form _ S i c := if i.succAbove c ∈ S then 1 else 0
  own _ _ _ y := y 0 ^ 2
  sums l S _ x r := by
    obtain rfl : l = 0 := Subsingleton.elim _ _
    let ρ : Fin (n + 1) → Fin (n + 1) → F := fun i j => r (finProdFinEquiv (i, j))
    have hr : r = fun z => ρ (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2 := funext fun z => by
      simp only [ρ, Prod.mk.eta, Equiv.apply_symm_apply]
    rw [hr, sum_congr rfl (g := fun i => ∑ j ∈ S, (ρ i j - ρ j i + x i 0 * x j 0)) fun i hi => by
      simp only [Pi.add_apply, pairMasks_mulVec]
      rw [sum_partners F n S i hi fun j => ρ i j - ρ j i + x i 0 * x j 0]
      ring]
    simp only [sum_add_distrib, sum_sub_distrib, square]
    rw [sum_comm (f := fun i j => ρ j i), sub_self, zero_add, sq, sum_mul_sum]

theorem onPairs_private (ν : (∀ _ : Fin (n + 1), Fin 1 → F) → ℝ) : (onPairs F n T).Private ν := by
  refine LinearStore.private_of_shifts _ (fun C _ x x' hx => ⟨_, fun k hk => (pairMasks_mulVec F n
    (fun i j => if i ∈ C ∧ j ∉ C then x i 0 * x j 0 - x' i 0 * x' j 0 else 0) k).trans ?_⟩) ν
  by_cases hj : k.1.succAbove k.2 ∈ C
  · simp [onPairs, hk, hj, hx _ hk, hx _ hj]
  · simp [onPairs, hk, hj]

theorem onPairs_uniform (ν : (∀ _ : Fin (n + 1), Fin 1 → F) → ℝ) (H : Finset (Fin (n + 1))) (hH : H.Nonempty)
    (hT : H.card ≤ T) (hN : T ≤ n + 1) : (onPairs F n T).SharesUniform ν H := by
  obtain ⟨S, hHS, -, hS⟩ := exists_subsuperset_card_eq (subset_univ H) hT (by simpa using hN)
  obtain ⟨h₀, hh₀⟩ := hH
  refine uniform_of_shift _ ν H (fun _ => S) (fun _ => ⟨hS, hHS⟩) fun z hz => ?_
  let δ : Fin (n + 1) → F := fun i => if hi : i ∈ H then z 0 ⟨i, hi⟩ else 0
  have hδ : ∑ i ∈ S, δ i = 0 := by
    rw [← sum_subset hHS fun i _ hi => dif_neg hi, ← sum_coe_sort H,
      sum_congr rfl (g := fun i => z 0 i) fun i _ => dif_pos i.2, hz]
  let ρ : Fin (n + 1) → Fin (n + 1) → F := fun i j => if j = h₀ then δ i else 0
  refine ⟨fun z : Fin ((n + 1) * (n + 1)) => ρ (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2,
    fun k hk => (pairMasks_mulVec F n ρ k).trans ?_, fun l i => ?_⟩
  · have : k.1 ≠ h₀ := fun e => hk (e ▸ hh₀)
    simp only [ρ, if_neg this, show δ k.1 = 0 from dif_neg hk, ite_self, sub_self]
  · obtain rfl : l = 0 := Subsingleton.elim _ _
    have e := sum_partners F n S i (hHS i.2) fun j => ρ i j - ρ j i
    have e' : ∑ j ∈ S, (ρ i j - ρ j i) = z 0 i := by
      rw [sum_sub_distrib, sum_ite_eq', if_pos (hHS hh₀), show δ i = z 0 i from dif_pos i.2]
      by_cases hi : i.1 = h₀
      · simp only [ρ, hi, if_true, hδ, sub_zero]
      · simp [ρ, hi]
    rw [e', sub_self, sub_zero] at e
    exact (sum_congr rfl fun c _ => congrArg _ (pairMasks_mulVec F n ρ ⟨i, c⟩)).trans e

end OnPairs

/-- At 17 of 25 the store on pairs, with 24 residues at each party, is private and has uniform shares for each nine
parties. So the premises of the third bound can hold together. -/
theorem pairs_real : ∃ s : LinearStore (ZMod P) (fun _ : Fin 25 => ZMod P) 17 1 square, (∀ i, s.d i = 24) ∧
    s.Private (flat _) ∧ ∀ H : Finset (Fin 25), H.card = 9 → s.SharesUniform (flat _) H :=
  ⟨onPairs _ 24 17, fun _ => rfl, onPairs_private _ 24 17 _, fun H hH =>
    onPairs_uniform _ 24 17 _ H (card_pos.1 (by omega)) (by omega) (by omega)⟩

/-- With no privacy, party `i` holds its products with the parties before it, in the clear. -/
def inClear (F : Type) [Field F] (N T : ℕ) : LinearStore F (fun _ : Fin N => F) T 1 square where
  d i := i
  masks := 0
  U := 0
  ψ x k := x k.1 0 * x (k.2.castLE k.1.2.le) 0
  form _ S i c := if c.castLE i.2.le ∈ S then 2 else 0
  own _ _ _ y := y 0 ^ 2
  sums l S _ x r := by
    obtain rfl : l = 0 := Subsingleton.elim _ _
    have e : ∀ i : Fin N, ∑ c : Fin i, (if c.castLE i.2.le ∈ S then 2 else 0) * (x i 0 * x (c.castLE i.2.le) 0) =
        ∑ j ∈ S, if j < i then 2 * (x i 0 * x j 0) else 0 := fun i => by
      rw [← sum_filter]
      simp only [ite_mul, zero_mul]
      rw [← sum_filter]
      refine sum_bij (fun c _ => c.castLE i.2.le) (fun c hc => mem_filter.2 ⟨(mem_filter.1 hc).2, c.2⟩)
        (fun c _ c' _ h => Fin.castLE_injective _ h) (fun j hj => ?_) fun _ _ => rfl
      exact ⟨⟨j, (mem_filter.1 hj).2⟩, mem_filter.2 ⟨mem_univ _, (mem_filter.1 hj).1⟩, rfl⟩
    simp only [Matrix.zero_mulVec, zero_add, e, square]
    clear * -
    induction S using Finset.induction_on_max with
    | empty => simp
    | insert a S ha ih =>
      have ha' : a ∉ S := fun h => lt_irrefl a (ha a h)
      have e : ∑ i ∈ S, ((∑ j ∈ insert a S, if j < i then 2 * (x i 0 * x j 0) else 0) + x i 0 ^ 2) =
          ∑ i ∈ S, ((∑ j ∈ S, if j < i then 2 * (x i 0 * x j 0) else 0) + x i 0 ^ 2) :=
        sum_congr rfl fun i hi => by rw [sum_insert ha', if_neg (ha i hi).not_gt, zero_add]
      rw [sum_insert ha', e, ih, sum_insert ha', sum_insert ha', if_neg (lt_irrefl a),
        sum_congr rfl fun j hj => if_pos (ha j hj), ← mul_sum, ← mul_sum]
      ring

/-- Control: with no privacy, nine parties of a store for squares at 17 of 25 hold 36 residues, under the bound 180. -/
theorem no_privacy : ∃ (s : LinearStore (ZMod P) (fun _ : Fin 25 => ZMod P) 17 1 square) (H : Finset (Fin 25)),
    H.card = 9 ∧ ∑ i ∈ H, s.d i = 36 :=
  ⟨inClear _ 25 17, univ.filter (· < 9), by decide +kernel, by simp only [inClear]; decide +kernel⟩

/-- All chance on one point. -/
def point {X : Type} (a : X) : X → ℝ := fun x => if x = a then 1 else 0

theorem point_prob {X : Type} [Fintype X] (a : X) : IsProb (point a) :=
  ⟨fun x => by unfold point; split_ifs <;> norm_num, by simp [point]⟩

theorem inClear_private (F : Type) [Field F] [Fintype F] (N T : ℕ) : (inClear F N T).Private (point 0) := by
  intro C _ a b g
  have one : ∀ {α : Type} (X : (inClear F N T).Dealing → α) (v : α),
      mass ((inClear F N T).weight (point 0)) X v = if X (0, 0) = v then 1 else 0 := by
    intro α X v
    have hc : Fintype.card (Fin (inClear F N T).masks → F) = 1 := by
      rw [Fintype.card_fun, Fintype.card_fin]; exact pow_zero _
    rw [mass_eq_sum, sum_eq_single (0, 0)]
    · simp [LinearStore.weight, hc, point]
    · rintro ⟨x, r⟩ _ hne
      have hr : r = 0 := funext fun i => i.elim0
      have : x ≠ 0 := fun e => hne (by rw [e, hr])
      simp [LinearStore.weight, this, point]
    · simp
  simp only [one, Prod.mk.injEq]
  split_ifs <;> simp_all

/-- Control: if all chance lies on one list of secrets, the store in the clear is private, and nine parties hold 36
residues. So the bound needs a positive chance on each list. -/
theorem point_mass : ∃ (s : LinearStore (ZMod P) (fun _ : Fin 25 => ZMod P) 17 1 square) (ν : _ → ℝ)
    (H : Finset (Fin 25)), IsProb ν ∧ s.Private ν ∧ H.card = 9 ∧ ∑ i ∈ H, s.d i = 36 :=
  ⟨inClear _ 25 17, point 0, univ.filter (· < 9), point_prob 0, inClear_private _ 25 17, by decide +kernel,
    by simp only [inClear]; decide +kernel⟩

/-- A target that sums functions of one secret needs no residue. -/
def empty {F : Type} [Field F] {N : ℕ} {Y : Fin N → Type} (T : ℕ) (target : Finset (Fin N) → (∀ i, Y i) → F)
    (one : ∀ i, Y i → F) (h : ∀ S x, target S x = ∑ i ∈ S, one i (x i)) : LinearStore F Y T 1 target where
  d _ := 0
  masks := 0
  U := 0
  ψ := 0
  form := 0
  own l _ i y := one i (y l)
  sums l S _ x r := by simp [h]

theorem not_atLeast {F : Type} [Field F] [Fintype F] {N : ℕ} {Y : Fin N → Type} [∀ i, Fintype (Y i)]
    [∀ i, Nonempty (Y i)] {T g : ℕ} {target : Finset (Fin N) → (∀ i, Y i) → F} (hT : 1 ≤ T) (hN : T ≤ N)
    (s : LinearStore F Y T 1 target) (hs : s.Private (flat _)) (d : ℕ) (hd : ∀ i, s.d i = d) (hl : d < least N T g) :
    ¬ AtLeast F Y T g target := fun h => by
  obtain ⟨H, -, hH⟩ := exists_subset_card_eq (s := (univ : Finset (Fin N))) (n := N - T + 1) (by simp; omega)
  have := (h 1 s _ (flat_prob _) (flat_pos _) hs H hH).1
  have hm : (0 : ℚ) < N - T + 1 := by
    have : (T : ℚ) ≤ N := by exact_mod_cast hN
    linarith
  simp only [hd, sum_const, hH, nsmul_eq_mul, Nat.cast_add, Nat.cast_sub hN, Nat.cast_one, one_mul] at this
  rw [mul_div_cancel_left₀ _ hm.ne'] at this
  exact absurd hl this.not_gt

theorem empty_private {F : Type} [Field F] [Fintype F] {N : ℕ} {Y : Fin N → Type} [∀ i, Fintype (Y i)] (T : ℕ)
    (target : Finset (Fin N) → (∀ i, Y i) → F) (one : ∀ i, Y i → F) (h : ∀ S x, target S x = ∑ i ∈ S, one i (x i))
    (ν : (∀ i, Fin 1 → Y i) → ℝ) : (empty T target one h).Private ν :=
  LinearStore.private_of_shifts _ (fun _ _ _ _ _ => ⟨0, fun k _ => k.2.elim0⟩) ν

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- Control: at `T = N - 1` the bound for squares fails. At 3 of 4, modulo 7, two residues serve, under `5/2`. -/
theorem one_spare_party : ¬ AtLeast (ZMod 7) (fun _ : Fin 4 => ZMod 7) 3 2 square := by
  obtain ⟨s, hd, hs⟩ := (storesExist 7 4 3 (by norm_num) (by norm_num) (by decide)).2 _ square 1
  exact not_atLeast (by norm_num) (by norm_num) s (hs _ (flat_prob _)) 2
    (fun i => by rw [hd]; norm_num [least, Nat.choose]) (by norm_num [least, Nat.choose])

/-- Control: modulo 2 a square is linear, and the bound fails at 17 of 25. -/
theorem small_prime : ¬ AtLeast (ZMod 2) (fun _ : Fin 25 => ZMod 2) 17 2 square :=
  not_atLeast (by norm_num) (by norm_num) _
    (empty_private 17 square (fun _ y => y ^ 2) (fun S x => sum_pow_char 2 S x) _) 0 (fun _ => rfl)
    (by rw [counts.2.2.1]; norm_num)

/-- Control: the sum of the secrets reads its set and has no mixed difference, and the bound for coins fails at 17 of 25. -/
theorem no_mixed_difference : Reads 17 (fun (S : Finset (Fin 25)) (x : Fin 25 → ZMod P) => ∑ i ∈ S, x i) ∧
    ¬ AtLeast (ZMod P) (fun _ : Fin 25 => ZMod P) 17 17 fun S x => ∑ i ∈ S, x i :=
  ⟨fun _ _ _ _ h => sum_congr rfl h, not_atLeast (by norm_num) (by norm_num) _
    (empty_private 17 _ (fun _ y => y) (fun _ _ => rfl) _) 0 (fun _ => rfl) (by rw [counts.2.2.2.1]; norm_num)⟩

/-- Control: at `T = 1` the secret itself has both properties of a finished coin, and the bound fails. -/
theorem threshold_one : Reads 1 (fun (S : Finset (Fin 25)) (x : Fin 25 → ZMod P) => ∑ i ∈ S, x i) ∧
    Mixes 1 (fun (S : Finset (Fin 25)) (x : Fin 25 → ZMod P) => ∑ i ∈ S, x i) ∧
    ¬ AtLeast (ZMod P) (fun _ : Fin 25 => ZMod P) 1 1 fun S x => ∑ i ∈ S, x i := by
  refine ⟨fun _ _ _ _ h => sum_congr rfl h, fun S hS => ⟨0, 1, ?_⟩, not_atLeast le_rfl (by norm_num) _
    (empty_private 1 _ (fun _ y => y) (fun _ _ => rfl) _) 0 (fun _ => rfl) (by norm_num [least])⟩
  obtain ⟨i, rfl⟩ := card_eq_one.1 hS
  rw [mixed, show ({i} : Finset (Fin 25)).powerset = {∅, {i}} from by ext; simp [subset_singleton_iff],
    sum_pair (singleton_ne_empty i).symm]
  simp

end LowerBounds.CoinStores.Witness

end
