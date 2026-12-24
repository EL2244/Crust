import SeedEngine.Proof.Slots
import SeedEngine.Witness.Rings
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-! # Slots: the premises can be met, and the bounds are sharp -/
noncomputable section
namespace SeedEngine.Witness
open Finset Function Classical Polynomial Points Proof

variable {H R σ : Type} [CommRing R] [Fintype σ] {π : Points H R} (S : Slots π σ) {M : Finset H}

/-- Holders and slots in the field with 256 elements. -/
theorem exists_slots (N κ : ℕ) [NeZero κ] (h : N + κ ≤ 256) :
    ∃ π : Points (Fin N) (GaloisField 2 8), Nonempty (Slots π (Fin κ)) :=
  let ⟨s, _⟩ := exists_spots (H := Fin N) (GaloisField 2 8) (by rw [GaloisField.card 2 8 (by norm_num)]; simpa using h) (0 : Fin κ)
  ⟨s.points, ⟨s.slots⟩⟩

/-- **A packed place at 25 preparers, `f = 8` and nine slots.** Keys exist for sets of ten preparers, and all values have sharings
of degree 16 in which no point equals the value. -/
theorem packed_met : ∃ (π : Points (Fin 25) (GaloisField 2 8)) (S : Slots π (Fin 9)) (family : Finset (Finset (Fin 25))),
    2 * 8 + Fintype.card (Fin 9) ≤ #(univ : Finset (Fin 25)) ∧ family.Nonempty ∧
    (∀ B ∈ family, B ⊆ univ ∧ #B = Fintype.card (Fin 9) + 1) ∧
    ∀ τ : Fin 9 → _, ∃ y : Fin 9 → Fin 25 → _, (∀ s, π.Shares (S.a s) Set.univ (2 * 8) (y s) (τ s)) ∧ ∀ s j, y s j ≠ τ s := by
  obtain ⟨π, ⟨S⟩⟩ := exists_slots 25 9 (by norm_num)
  refine ⟨π, S, powersetCard 10 univ, by simp, powersetCard_nonempty.2 (by simp), fun B hB => by simpa using hB,
    fun τ => ⟨fun s j => (π.x j - S.a s) ^ 16 + τ s, fun s => ⟨(X - C (S.a s)) ^ 16 + C (τ s), ?_, by simp, by simp⟩,
      fun s j => by simpa using ((S.slot s).symm j).ne_zero⟩⟩
  compute_degree

omit [Fintype σ] in
/-- A monic polynomial of degree `M` decodes with an error, the product of the distances from the slot to the points. -/
theorem decode_monic [Nontrivial R] {g : R[X]} (hg : g.Monic) (hd : g.natDegree = #M) (hM : 0 < #M) (s : σ) :
    S.decode M (fun j => g.eval (π.x j)) s ≠ g.eval (S.a s) := by
  have low := IsMonicOfDegree.natDegree_sub_lt hM.ne' ⟨hd, hg⟩
    ⟨natDegree_finsetProd_X_sub_C_eq_card M π.x, monic_prod_X_sub_C π.x M⟩
  rw [Packing.decode_eq S ⟨_, le_rfl, rfl, fun j hj => by simpa [eval_prod] using prod_eq_zero hj (sub_self _)⟩ low, eval_sub,
    eval_prod, Ne, sub_eq_self]
  exact (IsUnit.prod_iff.2 fun j _ => by simpa using S.slot s j).ne_zero

/-- **One slot more fails.** With `κ = M - 2f + 1` slots, in each ring other than zero, some sharings of degree `2f` decode to
other values. -/
theorem packed_sharp [Nontrivial R] [Nonempty σ] {f : ℕ} (hf : 1 ≤ f) (h : 2 * f + Fintype.card σ = #M + 1) :
    ∃ (y : σ → H → R) (τ : σ → R), (∀ s, π.Shares (S.a s) M (2 * f) (y s) (τ s)) ∧
      S.decode M (fun j => ∑ s, S.basis s (π.x j) * y s j) ≠ τ := by
  obtain ⟨t⟩ := ‹Nonempty σ›
  have pos : 0 < Fintype.card σ := Fintype.card_pos
  let c := ∏ u ∈ univ.erase t, (S.a t - S.a u)
  refine ⟨fun s j => if s = t then c * π.x j ^ (2 * f) else 0, fun s => if s = t then c * S.a s ^ (2 * f) else 0,
    fun s => .ite _ ⟨C c * X ^ (2 * f), natDegree_C_mul_X_pow_le _ _, by simp, by simp⟩ (.zero _ _ _ _), fun e => ?_⟩
  refine decode_monic S (M := M) ((monic_prod_X_sub_C S.a (univ.erase t)).mul (monic_X_pow (2 * f))) ?_ (by omega) t ?_
  · rw [(monic_prod_X_sub_C _ _).natDegree_mul (monic_X_pow _), natDegree_finsetProd_X_sub_C_eq_card, natDegree_X_pow,
      card_erase_of_mem (mem_univ _), card_univ]
    omega
  · refine Eq.trans (congrArg (S.decode M · t) (funext fun j => ?_)) ((congrFun e t).trans (by simp [eval_prod, c]))
    have := Interp.prod_self S.a (S.a t) (univ.erase t) fun u hu => S.apart _ _ (ne_of_mem_erase hu).symm
    rw [prod_mul_distrib] at this
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, Slots.basis, prod_mul_distrib, eval_mul, eval_prod, eval_sub,
      eval_X, eval_C, eval_pow]
    linear_combination -((∏ u ∈ univ.erase t, (π.x j - S.a u)) * π.x j ^ (2 * f)) * this

/-- **Ten slots fail at 25 preparers and `f = 8`,** in the field with 256 elements. -/
theorem packed_fails : ∃ (π : Points (Fin 25) (GaloisField 2 8)) (S : Slots π (Fin 10)) (y : Fin 10 → Fin 25 → _) (τ : Fin 10 → _),
    (∀ s, π.Shares (S.a s) Set.univ (2 * 8) (y s) (τ s)) ∧
      S.decode univ (fun j => ∑ s, S.basis s (π.x j) * y s j) ≠ τ :=
  let ⟨π, ⟨S⟩⟩ := exists_slots 25 10 (by norm_num)
  ⟨π, S, by simpa using packed_sharp S (M := univ) (f := 8) (by norm_num) (by simp)⟩

/-- **A key of only `κ` preparers moves the replies.** Its cover decodes to a value other than zero in each slot. -/
theorem cover_sharp [Nontrivial R] {B : Finset H} (hB : B ⊆ M) (h : #B = Fintype.card σ) (s : σ) :
    S.decode M (S.cover M {B} 1) s ≠ 0 := fun e => by
  have pos : 0 < Fintype.card σ := Fintype.card_pos_iff.2 ⟨s⟩
  have := card_le_card hB
  refine decode_monic S (M := M) ((monic_prod_X_sub_C S.a univ).mul (monic_prod_X_sub_C π.x (M \ B))) ?_ (by omega) s ?_
  · rw [(monic_prod_X_sub_C _ _).natDegree_mul (monic_prod_X_sub_C _ _), natDegree_finsetProd_X_sub_C_eq_card,
      natDegree_finsetProd_X_sub_C_eq_card, card_sdiff_of_subset hB, card_univ]
    omega
  · refine Eq.trans (sum_congr rfl fun j hj => ?_) (e.trans ?_)
    · simp [Packing.cover_eq S _ _ hj, Slots.word, eval_prod]
    · rw [eval_mul, eval_prod, prod_eq_zero (mem_univ s) (by simp), zero_mul]

/-- **A basis for joining.** In a Galois ring of degree `d`, distinct lists of `d` values modulo 16 join to distinct elements. -/
theorem join_injective {d : ℕ} [NeZero d] (G : Galois d) :
    Injective fun τ : Fin d → ZMod 16 => ∑ c, G.basis c * algebraMap _ G.R (τ c) :=
  LeftInverse.injective (g := fun y b => G.basis.repr y b) fun τ => funext (coordinates _ _ _ G.basis τ)

/-- **Anchors at 25 holders.** With groups of 12 and 13, each set that misses at most eight holders has nine in one group. -/
theorem anchors_met (A : Finset (Fin 25)) (hA : #Aᶜ ≤ 8) :
    ∃ O ⊆ A, #O = 9 ∧ ((∀ j ∈ O, j.val < 12) ∨ ∀ j ∈ O, 12 ≤ j.val) := by
  obtain ⟨O, h, hO, i, hi⟩ := anchors (Fin 25) 2 9 8 univ A (fun j => if j.val < 12 then 0 else 1) (by convert hA) (by simp)
  refine ⟨O, fun j hj => by simpa using hO hj, h, ?_⟩
  fin_cases i
  · exact .inl fun j hj => by simpa using hi j hj
  · exact .inr fun j hj => by simpa using hi j hj

/-- **One holder less fails.** With two groups of 12, a set that misses four holders of each group has no nine in one group. -/
theorem anchors_sharp : ∃ A : Finset (Fin 2 × Fin 12), #Aᶜ ≤ 8 ∧ 8 + 2 * (9 - 1) = Fintype.card (Fin 2 × Fin 12) ∧
    ¬ ∃ O ⊆ A, #O = 9 ∧ ∃ i, ∀ j ∈ O, j.1 = i := by
  refine ⟨univ.filter fun j : Fin 2 × Fin 12 => j.2.val < 8, by decide, by simp, fun ⟨O, hO, h, i, hi⟩ => ?_⟩
  have : #O ≤ #(univ.filter fun j : Fin 2 × Fin 12 => j.2.val < 8 ∧ j.1 = i) :=
    card_le_card fun j hj => by simpa using ⟨by simpa using hO hj, hi j hj⟩
  have : #(univ.filter fun j : Fin 2 × Fin 12 => j.2.val < 8 ∧ j.1 = i) = 8 := by fin_cases i <;> decide
  omega

/-- **The test stops a single false value.** If one slot holds a value other than zero and the others hold zero, the values of
`f + 1` holders lie on no polynomial of degree under `f`. -/
theorem slotTest_stops {f : ℕ} (hf : 1 ≤ f) (hM : #M = f + 1) {p : σ → H → R} {t : σ} {v : R} (hv : v ≠ 0)
    (hp : ∀ s, π.Shares (S.a s) M f (p s) (Pi.single (M := fun _ => R) t v s)) :
    ¬ ∃ g : R[X], g.natDegree ≤ f - 1 ∧ ∀ j ∈ M, g.eval (π.x j) = ∑ s, p s j * Ring.inverse (π.x j - S.a s) := fun fits => by
  have := (slotTest H R σ π S f M p _ hf hp).1 hM fits
  rw [sum_eq_single t (fun s _ h => by simp [h]) (by simp), Pi.single_eq_same] at this
  exact hv ((IsUnit.prod_iff.2 fun j _ => (S.slot t j).ringInverse).mul_left_eq_zero.1 this)

/-- **Degree `f` tests nothing.** All values of `f + 1` holders lie on a polynomial of degree at most `f`. -/
theorem slotTest_sharp {f : ℕ} (hM : #M = f + 1) (p : σ → H → R) :
    ∃ g : R[X], g.natDegree ≤ f ∧ ∀ j ∈ M, g.eval (π.x j) = ∑ s, p s j * Ring.inverse (π.x j - S.a s) :=
  let ⟨g, hg, _, h⟩ := Shares.through π 0 M fun j => ∑ s, p s j * Ring.inverse (π.x j - S.a s)
  ⟨g, by omega, h⟩

/-- **So a false value passes at degree `f`.** In each ring other than zero, some sharings fit a polynomial of degree at most `f`
while the tested sum is not zero. -/
theorem slotTest_fails [Nontrivial R] [Nonempty σ] {f : ℕ} (hM : #M = f + 1) : ∃ (p : σ → H → R) (δ : σ → R),
    (∀ s, π.Shares (S.a s) M f (p s) (δ s)) ∧
    (∃ g : R[X], g.natDegree ≤ f ∧ ∀ j ∈ M, g.eval (π.x j) = ∑ s, p s j * Ring.inverse (π.x j - S.a s)) ∧
    ∑ s, δ s * ∏ j ∈ M, Ring.inverse (S.a s - π.x j) ≠ 0 := by
  obtain ⟨t⟩ := ‹Nonempty σ›
  refine ⟨fun s _ => if s = t then 1 else 0, fun s => if s = t then 1 else 0, fun s => .const _ _ _ _ _,
    slotTest_sharp S hM _, ?_⟩
  simpa using (IsUnit.prod_iff.2 fun j (_ : j ∈ M) => (S.slot t j).ringInverse).ne_zero

/-- **Both cases occur,** at nine holders, `f = 8` and nine slots. Sharings of zero with no zero point pass. Sharings with the value
1 in one slot fail under degree `f` and pass at degree `f`. -/
theorem slotTest_met : ∃ (π : Points (Fin 9) (GaloisField 2 8)) (S : Slots π (Fin 9)) (p p' : Fin 9 → Fin 9 → _),
    let Fits (d : ℕ) (p : Fin 9 → Fin 9 → _) :=
      ∃ g : (GaloisField 2 8)[X], g.natDegree ≤ d ∧ ∀ j, g.eval (π.x j) = ∑ s, p s j * Ring.inverse (π.x j - S.a s)
    (∀ s, π.Shares (S.a s) Set.univ 8 (p s) 0) ∧ (∀ s j, p s j ≠ 0) ∧ Fits 7 p ∧
    (∀ s, π.Shares (S.a s) Set.univ 8 (p' s) (if s = 0 then 1 else 0)) ∧ ¬ Fits 7 p' ∧ Fits 8 p' := by
  obtain ⟨π, ⟨S⟩⟩ := exists_slots 9 9 (by norm_num)
  have zero : ∀ s, π.Shares (S.a s) Set.univ 8 (fun j => (π.x j - S.a s) ^ 8) 0 := fun s =>
    ⟨(X - C (S.a s)) ^ 8, by compute_degree, by simp, by simp⟩
  refine ⟨π, S, fun s j => (π.x j - S.a s) ^ 8, fun s _ => if s = 0 then 1 else 0, zero,
    fun s j => (((S.slot s).symm j).pow 8).ne_zero, ?_, fun s => .const _ _ _ _ _, ?_, ?_⟩
  · simpa using (slotTest _ _ _ π S 8 univ _ 0 (by norm_num) fun s => (zero s).of_univ _).2 rfl
  · simpa using slotTest_stops S (M := univ) (f := 8) (by norm_num) (by simp) (t := 0) one_ne_zero
      (p := fun s _ => if s = 0 then 1 else 0) fun s => (Shares.const _ _ _ _ _).congr (fun _ _ => rfl) (by simp [Pi.single_apply])
  · simpa using slotTest_sharp S (M := univ) (f := 8) (by simp) fun s _ => if s = 0 then 1 else 0

end SeedEngine.Witness
