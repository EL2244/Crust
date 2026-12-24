import ExactSeeds.SlotRuns.Proof.Parts
import SeedEngine.Proof.CheckLevel
/-! The error of the first claim of a check is the weighted sum of all rows, and uniform weights rarely hide a false row. -/
noncomputable section
namespace ExactSeeds.SlotRuns.Proof.Checks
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
theorem inner_lay {T K : Type} [Fintype T] [CommRing K] {S : T → Prop} {lay : T → ℕ} {N : ℕ} (inj : Set.InjOn lay {t | S t})
    (lt : ∀ t, S t → lay t < N) (x y : T → K) :
    SeedEngine.inner N (fun n => ∑ t with S t ∧ lay t = n, x t) (fun n => ∑ t with S t ∧ lay t = n, y t) = ∑ t with S t, x t * y t := by
  unfold SeedEngine.inner
  rw [← sum_fiberwise_of_maps_to (s := {t | S t}) (t := range N) (g := lay) fun t h => mem_range.2 (lt t (mem_filter.1 h).2)]
  refine sum_congr rfl fun n _ => ?_
  rw [sum_mul_sum, filter_filter]
  refine sum_congr rfl fun t ht => sum_eq_single_of_mem t ht fun t' ht' ne =>
    absurd (inj (mem_filter.1 ht').2.1 (mem_filter.1 ht).2.1 ?_) ne
  rw [(mem_filter.1 ht).2.2, (mem_filter.1 ht').2.2]
theorem sum_joined {I J L K : Type} [Fintype I] [Fintype J] [Fintype L] [CommRing K] (l : J → K) (r : L → K) (b : J → I → K)
    (e : L → I → K) : ∑ i, (∑ j, l j * b j i) * ∑ h, r h * e h i = ∑ j, ∑ h, l j * r h * ∑ i, b j i * e h i := by
  simp only [sum_mul_sum]
  simp only [mul_sum]
  refine Finset.sum_comm.trans (sum_congr rfl fun j _ => Finset.sum_comm.trans ?_)
  exact sum_congr rfl fun h _ => sum_congr rfl fun i _ => by ring

variable {Γ : Profile} {G : Engine Γ} (A : Mat) (s : G.Seen) (u : G.Hands)
/-- In each slot the products of the check sum to the weighted products of the rows. -/
theorem factors_sum (V : G.Valid) (f : Γ.fast = false) (c : Rg) (t : G.Sl) :
    ∑ p with s.lay.1.Has c p t, (s.factors u t c p).1 * (s.factors u t c p).2 =
      ∑ x, G.weight c (s.wt c) x * G.emb c (s.crossAt u false c x t) := by
  rw [sum_filter]
  cases c
  · rw [sum_bitPlace, Fintype.sum_prod_type]
    simp only [Seen.crossAt, Seen.cross, ite_self, map_zero, mul_zero, sum_const_zero, zero_add]
    refine sum_congr rfl fun x _ => ?_
    by_cases e : s.lay.1.table x.1 x.2 = t
    · simp only [Layout.Has, Seen.home, e, if_true, Seen.factors, Engine.emb, map_sum, map_mul, mul_sum, mul_assoc]
    · simp only [Layout.Has, Seen.home, e, if_false, sum_const_zero, map_zero, mul_zero]
  · rw [sum_shortPlace, Fintype.sum_sum_type]
    congr 1
    · simp only [Fintype.sum_sigma]
      refine sum_congr rfl fun P _ => ?_
      have := sum_joined (fun j : Fin (Γ.σ.count P) => if s.lay.1.short P j = t then G.left (s.wt .short) ⟨P, j⟩ else 0)
        (G.right (s.wt .short) P) (fun j (i : Fin P.width) => G.embP ((u t).wire .short (.b (s.owner P) P j i)))
        fun h (i : Fin P.width) => G.embP (s.shifts (u t) P h i)
      refine Eq.trans (sum_congr rfl fun i _ => ?_) (this.trans (sum_congr rfl fun j _ => sum_congr rfl fun h _ => ?_))
      · split_ifs with e
        · simp only [Seen.factors, sum_filter, ite_mul, zero_mul]
        · rw [sum_eq_zero fun j _ => by rw [if_neg fun r => e ⟨j, r⟩, zero_mul], zero_mul]
      · by_cases e : s.lay.1.short P j = t
        · simp only [Seen.crossAt, Seen.home, e, if_true, Seen.cross, Seen.inner, Engine.emb, V.joined f, map_sum, map_mul, sum_range]
        · simp only [Seen.crossAt, Seen.home, e, if_false, map_zero, mul_zero, zero_mul]
    · rw [Fintype.sum_sigma]
      refine sum_congr rfl fun x _ => ?_
      by_cases e : s.lay.1.short x.1 x.2 = t
      · simp only [Layout.Has, Seen.crossAt, Seen.home, e, if_true, Seen.factors, Seen.cross, Engine.emb, map_sum, map_mul, mul_sum,
          mul_assoc, Bool.false_eq_true, if_false]
      · simp only [Layout.Has, Seen.crossAt, Seen.home, e, if_false, sum_const_zero, map_zero, mul_zero]
  · simp [Seen.crossAt, Seen.cross]
/-- The error of the first claim is the weighted sum of all rows, each summed over the slots. -/
theorem batch_error (V : G.Valid) (f : Γ.fast = false) (one : Bool) {c : Rg} (n : c ≠ .long) :
    (s.batch A u one c).error (G.blocks one c).prod = ∑ x, G.weight c (s.wt c) x * G.emb c (∑ t, s.row A u c x t) := by
  obtain ⟨-, -, -, -, l⟩ := V.folds f one c n
  simp only [Triple.error, Seen.batch, map_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t _ => ?_
  have := factors_sum s u V f c t
  rw [sum_filter] at this
  rw [inner_lay (l s.lay t).1 (l s.lay t).2, sum_filter, Fintype.sum_option]
  simp only [Option.elim, mul_zero, ite_self, zero_add, Layout.Stands, Seen.row, map_add, mul_add, sum_add_distrib, sub_neg_eq_add]
  exact congrArg (· + _) this
/-- With no fold the summed wire is the weighted sum of the rows under the check. -/
theorem tested_plain {one : Bool} {k : Check} {c : Rg} (f : ¬ Folds Γ k c) (w) : ∑ t, s.tested A u one k w c none t =
    ∑ x with Covers (Γ.fast && one) k c x, G.weight c (w c) x * G.emb c (∑ t, s.row A u c x t) := by
  simp only [Seen.tested, if_neg f, if_true, map_sum, mul_sum]
  exact sum_comm

/-- A field is its own residue field. -/
theorem residues_field (K : Type) [Field K] [Fintype K] : SeedEngine.residues K = Fintype.card K := by
  rw [SeedEngine.residues, ← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (Equiv.ofBijective (IsLocalRing.residue K) ⟨RingHom.injective _, IsLocalRing.residue_surjective⟩)).symm

section Values
variable {X : Setup} (V : X.Vals) (s : X.G.Seen)
/-- Rows on values are values. -/
theorem row_value (c : Rg) (x : Place X.Γ.σ c) : ∃ d, X.G.up c d = ∑ t, s.row X.A (V.hand s) c x t := by
  rw [V.row_eq]
  cases c
  · have w (y : Wire .two) : (V.flat s).wire .two y ∈ (X.G.up .two).range := ⟨_, rfl⟩
    refine RingHom.mem_range.1 (sub_mem (sub_mem (add_mem (add_mem ?_ ?_) (zero_mem _)) (zero_mem _)) ⟨_, rfl⟩)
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
    mean (unif (X.G.Wt c)) (fun w => ind (∑ x with Covers short k c x,
      X.G.weight c w x * X.G.emb c (∑ t, s.row X.A (V.hand s) c x t) = 0)) ≤ 2 / Fintype.card (X.G.K c) := by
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
    ∑ x with Covers false .first c x, X.G.weight c (s.wt c) x * X.G.emb c (∑ t, s.row X.A (V.hand s) c x t) := by
  rw [filter_true_of_mem fun x _ => covers_first n false x]
  exact batch_error X.A s _ X.fits.engine f one n
end Values
end ExactSeeds.SlotRuns.Proof.Checks
