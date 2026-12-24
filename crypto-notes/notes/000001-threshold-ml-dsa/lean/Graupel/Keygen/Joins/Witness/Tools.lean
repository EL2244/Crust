import Graupel.Keygen.Joins.Witness.Spec
import Graupel.Keygen.Joins.Proof.Engine.Opens
import Graupel.Keygen.Joins.Proof.Shares
import Graupel.Keygen.Joins.Proof.Engine.Spread
import Graupel.Keygen.Whole.Witness.RelayRates
/-! # Small facts on sure programs, on records of shares and on seeds -/
noncomputable section
namespace Graupel.Keygen.Joins.Control
open Classical Finset Function Common Whole
open Whole.Joins (Sharing.least_subset Sharing.card_least Sharing.at_zero Sharing.opening_of)
open Graupel.Control (sure_bind)
variable {T N : ℕ} {C : Finset Party} {D α : Type}

theorem sure_of_fixed {Z β : Type} {V : Z → Type} {g : (z : Z) → V z} {p : Prog Z V β} {P : β → Prop}
    (h : ∀ b ∈ (fixed g p).support, P b) : Graupel.Control.Sure g p P := by
  induction p with
  | ret a => exact h a ((PMF.mem_support_pure_iff ..).2 rfl)
  | draw q k ih => exact fun b m => ih b fun a u => h a ((PMF.mem_support_bind_iff ..).2 ⟨b, m, u⟩)
  | ask z k ih => exact ih _ h
/-- The answers in closing. -/
def closes (F : After D α) : (x : F.Q ⊕ Oracle) → F.S → Prog Oracle Oracle.Ans (Two F.R Oracle.Ans x × F.S)
  | .inl x, s => F.answer x s | .inr z, s => (·, s) <$> call z
theorem Sure.closes {F : After D α} {p} (h : Sure F p) {t : Table} {s} (o : Graupel.Control.Opens t.pk s) {l : List (Stored D)} (ne : l ≠ [])
    (same : ∀ y ∈ l, y.secrets.table = t) (g) : Graupel.Control.Sure g ((p t).serve (closes F) (l.foldr F.store F.init))
      fun r => Graupel.Control.Sure g (F.last r.1 r.2) id := by
  have := sure_of_fixed (P := id) (h t ⟨s, o⟩ l ne same g)
  rw [closing, show (fun (x : F.Q ⊕ Oracle) (s : F.S) => _) = Control.closes F from funext fun x => funext fun _ => by cases x <;> rfl] at this
  exact sure_bind.1 this
theorem Sure.all {F : After D α} {p} (h : Sure F p) (n) : SureAll F n p := fun t o l ne _ => h t o l ne
theorem SureAll.closes {F : After D α} {n p} (h : SureAll F n p) {t : Table} {s} (o : Graupel.Control.Opens t.pk s) {l : List (Stored D)}
    (ne : l ≠ []) (all : ∀ i : Party, i.val < n → ∃ y ∈ l, y.secrets.id = i) (same : ∀ y ∈ l, y.secrets.table = t) (g) :
    Graupel.Control.Sure g ((p t).serve (Control.closes F) (l.foldr F.store F.init)) fun r => Graupel.Control.Sure g (F.last r.1 r.2) id := by
  have := sure_of_fixed (P := id) (h t ⟨s, o⟩ l ne all same g)
  rw [closing, show (fun (x : F.Q ⊕ Oracle) (s : F.S) => _) = Control.closes F from funext fun x => funext fun _ => by cases x <;> rfl] at this
  exact sure_bind.1 this

/-! ## The key of a record -/
theorem key_eq (many : T ≤ #(honest N C)) {f : Formed} {x : Party → RQ} (h : ∀ j ∈ honest N C, f j = some (x j)) :
    f.key T N C = some (∑ j ∈ least T N C, lagrange (least T N C) j • x j) := by
  unfold Formed.key
  dsimp only
  rw [if_pos ⟨many, fun j m => by rw [h j (Sharing.least_subset m)]; rfl⟩]
  exact congrArg _ (sum_congr rfl fun j m => by rw [h j (Sharing.least_subset m)]; rfl)
theorem true_sum (pos : 0 < T) (many : T ≤ #(honest N C)) {κ : Made} {x : Party → RQ} (h : TrueShares T κ (honest N C) x) :
    ∑ j ∈ least T N C, lagrange (least T N C) j • x j = ringElement κ.ok :=
  Sharing.opening_of pos h _ least_sub (card_least many)
theorem lagrange_unit (S : Finset Party) (j : Party) : IsUnit (lagrange S j) := IsUnit.prod_iff.2 fun k m =>
  ((zero_sub (Adaptive.point k)).symm ▸ (Adaptive.point_unit k).neg).mul (Adaptive.gap_unit (ne_of_mem_erase m).symm).ringInverse
variable {M : Type} [AddCommGroup M] [Module ZQ M]
theorem sum_single {S : Finset Party} {j : Party} (hj : j ∈ S) (x : Party → M) (y : M) :
    ∑ i ∈ S, lagrange S i • (x i + Pi.single (M := fun _ => M) j y i) = ∑ i ∈ S, lagrange S i • x i + lagrange S j • y := by
  simp only [smul_add, sum_add_distrib]
  congr 1
  rw [sum_eq_single_of_mem j hj fun i _ n => by rw [Pi.single_eq_of_ne n, smul_zero], Pi.single_eq_same]
theorem moved_ne {S : Finset Party} {j : Party} {k y : M} (ne : y ≠ 0) : k + lagrange S j • y ≠ k :=
  fun e => ne ((lagrange_unit S j).smul_eq_zero.1 (add_eq_left.1 e))
theorem away_sum (few : #C < T) {U : Finset Party} (many : T ≤ #U) (k : M) : ∑ j ∈ U, lagrange U j • Tamper.away C j • k = k := by
  let f : Polynomial ZQ := ∏ c ∈ C, (1 - .C (Ring.inverse ((c.val + 1 : ℕ) : ZQ)) * .X)
  have low : f.natDegree ≤ #C := (Polynomial.natDegree_prod_le ..).trans ((sum_le_card_nsmul _ _ 1 fun c _ =>
    (Polynomial.natDegree_sub_le ..).trans (max_le (by simp) ((Polynomial.natDegree_C_mul_le ..).trans Polynomial.natDegree_X_le))).trans (by simp))
  have := Sharing.at_zero (RingHom.id ZQ) (Nat.zero_lt_of_lt few) many f
    (Polynomial.degree_le_natDegree.trans_lt (by exact_mod_cast low.trans_lt few))
  simp only [f, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    mul_zero, sub_zero, prod_const_one, RingHom.id_apply] at this
  simp only [smul_smul]
  rw [← Finset.sum_smul]
  exact (congrArg (· • k) this).trans (one_smul ..)
/-- A set of T honest parties that holds a given one. -/
theorem set_with (pos : 0 < T) (many : T ≤ #(honest N C)) {j} (hj : j ∈ honest N C) : ∃ U ⊆ honest N C, j ∈ U ∧ #U = T :=
  have ⟨U, a, b, c⟩ := exists_subsuperset_card_eq (singleton_subset_iff.2 hj) ((card_singleton j).trans_le pos) many
  ⟨U, b, a (mem_singleton_self j), c⟩
theorem carrying_ok (x : RQ) : ringElement (carrying x).ok = x := by
  show RQ.ofCoefficients (coefficients x) = x
  rw [← coefficientElement_eq, ← coefficients.injective.eq_iff, coefficients, LinearEquiv.symm_apply_eq, LinearEquiv.ofBijective_apply]

theorem reads : Reads := fun E T N C f κ₀ => by
  refine ⟨fun κ a pos many h => ?_, fun h p a k v ⟨x, m, _⟩ => ?_⟩
  · have e := (key_eq many h).trans (congrArg _ (Adaptive.lagrange_shares pos _ a (Sharing.card_least many)))
    funext p a k v
    simp only [Count.test, e, Option.mem_def, Option.some.injEq, exists_eq_left', Tamper.Release.Opens, phase, carrying_ok]
  · unfold Formed.key at m
    dsimp only at m
    split_ifs at m with c
    · rcases h with ⟨j, u, e⟩ | h
      · simpa [e] using c.2 j u
      · exact h.not_ge c.1
    · cases m
open IdealKeygen.Written (bytes number) in
open Whole.Joins.Spreading in
theorem spreads : Spreads := by
  refine ⟨fun ω => ?_, mass_le⟩
  let r := (ω 3 1).val + Checks.P' * (ω 3 2).val
  have lt : r < Checks.P' ^ 2 := two_lt (ZMod.val_lt _) (ZMod.val_lt _)
  have back : number (bytes r) = r := ((bytes_iff _ _).1 rfl).symm.trans (Nat.mod_eq_of_lt (lt.trans (by decide)))
  have low : ω.bytes 10 = bytes (Start.number Start.digit ω).val := by rw [Start.number_val]; rfl
  have high : ω.bytes 12 = bytes ((Start.number Start.digit ω).val + Checks.P' ^ 10 * r) := by
    rw [Start.number_val]; exact congrArg bytes (sum_twelve Checks.P' fun k a => (ω k a).val)
  refine ⟨bytes r, ?_⟩
  rw [spread, back, Nat.mod_eq_of_lt lt, bytes_iff, ← (bytes_iff ..).1 low.symm, Nat.mod_add_mod, ← bytes_iff, high]
end Graupel.Keygen.Joins.Control
