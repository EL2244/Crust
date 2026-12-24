import ExactSeeds.Shares.Proof.Base
import SeedEngine.Proof.CheckLevel
/-! The error of the first claim of a check is the weighted sum of all rows, and uniform weights rarely hide a false row. -/
noncomputable section
namespace ExactSeeds.Shares.Proof.Checks
open Classical Finset Function Common Engine
open SeedEngine (Triple)
open scoped ENNReal

section Sums
variable {σ : Slots} {M : Type} [AddCommMonoid M]
theorem sum_bitPlace (f : BitPlace σ → M) :
    ∑ x, f x = ∑ p : Fin (6 * 256) × Fin 4, f (.top p.1 p.2) + ∑ s, f (.mark s) := by
  let e : (Fin (6 * 256) × Fin 4) ⊕ Seat σ ≃ BitPlace σ :=
    ⟨fun | .inl p => .top p.1 p.2 | .inr s => .mark s, fun | .top k i => .inl (k, i) | .mark s => .inr s,
      by rintro (_ | _) <;> rfl, by rintro (_ | _) <;> rfl⟩
  rw [← e.sum_comp, Fintype.sum_sum_type]; rfl
theorem sum_shortPlace (f : ShortPlace σ → M) :
    ∑ x, f x = ∑ p : (s : Seat σ) × Fin s.1.height, f (.fetch p.1 p.2) + ∑ s, f (.shift s) := by
  let e : ((s : Seat σ) × Fin s.1.height) ⊕ Seat σ ≃ ShortPlace σ :=
    ⟨fun | .inl p => .fetch p.1 p.2 | .inr s => .shift s, fun | .fetch k i => .inl ⟨k, i⟩ | .shift s => .inr s,
      by rintro (_ | _) <;> rfl, by rintro (_ | _) <;> rfl⟩
  rw [← e.sum_comp, Fintype.sum_sum_type]; rfl
end Sums

/-- Products that stand at distinct positions of two vectors add up to the inner product. -/
theorem inner_lay {T K : Type} [Fintype T] [CommRing K] {lay : T → ℕ} {N : ℕ} (inj : Injective lay) (lt : ∀ t, lay t < N)
    (x y : T → K) : SeedEngine.inner N (fun n => ∑ t with lay t = n, x t) (fun n => ∑ t with lay t = n, y t) = ∑ t, x t * y t := by
  unfold SeedEngine.inner
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range N) (g := lay) fun t _ => mem_range.2 (lt t)]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_mul_sum]
  refine sum_congr rfl fun t ht => sum_eq_single_of_mem t ht fun t' ht' ne => absurd (inj ?_) ne
  rw [(mem_filter.1 ht).2, (mem_filter.1 ht').2]
theorem sum_joined {I J L K : Type} [Fintype I] [Fintype J] [Fintype L] [CommRing K] (l : J → K) (r : L → K) (b : J → I → K)
    (e : L → I → K) : ∑ i, (∑ j, l j * b j i) * ∑ h, r h * e h i = ∑ j, ∑ h, l j * r h * ∑ i, b j i * e h i := by
  simp only [sum_mul_sum]
  simp only [mul_sum]
  refine Finset.sum_comm.trans (sum_congr rfl fun j _ => Finset.sum_comm.trans ?_)
  exact sum_congr rfl fun h _ => sum_congr rfl fun i _ => by ring

variable {Γ : Profile} {G : Engine Γ} (A : Mat) (s : G.Seen) (u : G.Hand)
/-- The products of the check sum to the weighted products of the rows. -/
theorem factors_sum (V : G.Valid) (f : Γ.fast = false) (c : Rg) : ∑ t, (s.factors u c t).1 * (s.factors u c t).2 =
    ∑ x, G.weight c (s.wt c) x * G.emb c (s.cross u false c x) := by
  cases c
  · rw [sum_bitPlace, Fintype.sum_prod_type]
    simp only [Seen.factors, Seen.cross, Engine.emb, map_zero, mul_zero, sum_const_zero, zero_add, map_sum, map_mul, mul_sum, mul_assoc]
  · rw [sum_shortPlace, Fintype.sum_sum_type]
    congr 1
    · simp only [Fintype.sum_sigma, Seen.factors, Seen.cross, Seen.inner, Engine.emb, V.joined f, map_sum, map_mul, sum_range]
      exact sum_congr rfl fun P _ => sum_joined ..
    · rw [Fintype.sum_sigma]
      simp only [Seen.factors, Seen.cross, Engine.emb, map_sum, map_mul, mul_sum, mul_assoc, Bool.false_eq_true, if_false]
  · simp [Seen.cross]
/-- The error of the first claim is the weighted sum of all rows. -/
theorem batch_error (V : G.Valid) (f : Γ.fast = false) (one : Bool) {c : Rg} (n : c ≠ .long) :
    (s.batch A u one c).error (G.blocks one c).prod = ∑ x, G.weight c (s.wt c) x * G.emb c (s.row A u c x) := by
  obtain ⟨-, -, -, -, inj, lt⟩ := V.folds f one c n
  simp only [Triple.error, Seen.batch, univ_unique, sum_singleton]
  rw [inner_lay inj lt, Fintype.sum_option]
  simp only [Option.elim, mul_zero, zero_add, factors_sum s u V f, Seen.row, map_add, mul_add, sum_add_distrib, sub_neg_eq_add]

/-- A field is its own residue field. -/
theorem residues_field (K : Type) [Field K] [Fintype K] : SeedEngine.residues K = Fintype.card K := by
  rw [SeedEngine.residues, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (Equiv.ofBijective (IsLocalRing.residue K) ⟨RingHom.injective _, IsLocalRing.residue_surjective⟩)).symm

section Values
variable {X : Setup} (V : X.Vals) (s : X.G.Seen)
/-- Rows on values are values. -/
theorem row_value (c : Rg) (x : Place X.Γ.σ c) : ∃ d, X.G.up c d = s.row X.A (V.hand s) c x := by
  cases c
  · have w (y : Wire .two) : (V.hand s).wire .two y ∈ (X.G.up .two).range := ⟨_, rfl⟩
    refine RingHom.mem_range.1 (add_mem ?_ (sub_mem (sub_mem ?_ (zero_mem _)) ⟨_, rfl⟩))
    · cases x with
      | top => exact zero_mem _
      | mark x =>
        refine sum_mem fun i _ => ?_
        simp only [Seen.markPair]
        cases (mixed (s.got (.plain .short (.shift x))))[i.val]? with
        | none => exact mul_mem (zero_mem _) (zero_mem _)
        | some h => rw [Option.map_some, Option.getD_some]; dsimp only; exact mul_mem (w _) (sum_mem fun l _ => w _)
    · cases x with
      | top => exact w _
      | mark x => exact add_mem (w _) (sum_mem fun l _ => w _)
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
/-- Uniform weights hide a false row with chance at most 2 over the size of the check field. -/
theorem weights_rare {short : Bool} {k : Check} {c : Rg} (n : ¬ V.Rows s short k c) :
    mean (unif (X.G.Wt c)) (fun w => ind (∑ x with Covers short k c x, X.G.weight c w x * X.G.emb c (s.row X.A (V.hand s) c x) = 0)) ≤
      2 / Fintype.card (X.G.K c) := by
  choose d hd using row_value V s c
  have := X.fits.engine.weights short k c (fun x => if Covers short k c x then d x else 0) (fun e => n fun x hx => by
    have := congrFun e x
    rw [if_pos hx] at this
    rw [← hd, this]; exact map_zero _) fun x hx => if_neg hx
  refine le_of_eq_of_le (congrArg _ (funext fun w => congrArg (fun t => ind (t = 0)) ?_)) this
  rw [sum_filter]
  refine sum_congr rfl fun x _ => ?_
  split_ifs
  · rw [hd]
  · simp
/-- Check 1 covers all rows on bits and modulo the short prime. -/
theorem covers_first {c : Rg} (n : c ≠ .long) (short : Bool) (x : Place X.Γ.σ c) : Covers short .first c x := by
  cases c
  · trivial
  · trivial
  · exact absurd rfl n
theorem error_zero (f : X.Γ.fast = false) (one : Bool) {c : Rg} (n : c ≠ .long) : V.error s one c 0 =
    ∑ x with Covers false .first c x, X.G.weight c (s.wt c) x * X.G.emb c (s.row X.A (V.hand s) c x) := by
  rw [filter_true_of_mem fun x _ => covers_first n false x]
  exact batch_error X.A s _ X.fits.engine f one n
end Values
end ExactSeeds.Shares.Proof.Checks
