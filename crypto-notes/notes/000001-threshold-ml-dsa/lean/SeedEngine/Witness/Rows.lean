import SeedEngine.Proof.Rows
import SeedEngine.Witness.Rings

/-! # From wires to rows: factors that test values, lanes at full size, and controls -/
noncomputable section
namespace SeedEngine.Witness
open Finset Function Classical Common Module Proof
open scoped ENNReal

variable {H σ : Type}

/-! ## Factors -/

/-- **Each row of the table has its factor.** Under an embedding of the points into a check ring, the factor 1 tests whole values
and residues, the factor 1 tests bits, and the factor `2⁴⁻ⁿ` tests values modulo `2ⁿ`. -/
theorem factors_test {Λ : Type} [CommRing Λ] :
    (∀ (R : Type) [CommRing R] [Fintype R] (s : Spots H σ R) (φ : R →+* Λ), Injective φ → (whole s).Tests φ 1) ∧
    (∀ (m : ℕ) (s : Spots H σ (GaloisField 2 m)) (φ : GaloisField 2 m →+* Λ), Injective φ →
      Fintype.card (bits s).V = 2 ∧ (bits s).Tests φ 1) ∧
    ∀ (d n : ℕ) [NeZero d] (G : Galois d) (hn : n ≤ 4) (t : Spots H σ G.R) (φ : G.R →+* Λ), Injective φ →
      (words G hn t).Tests φ (2 ^ (4 - n)) := by
  refine ⟨fun R _ _ s φ inj w _ => ?_, fun m s φ inj => ⟨ZMod.card 2, ?_⟩, fun d n _ G hn t φ inj w hw => ?_⟩
  · rw [one_mul]; exact map_eq_zero_iff φ inj
  · rintro _ ⟨c, rfl⟩
    rw [one_mul, show (bits s).pr (algebraMap (ZMod 2) (GaloisField 2 m) c) = c from (bits s).pr_up c]
    exact (map_eq_zero_iff φ inj).trans (map_eq_zero_iff _ (algebraMap (ZMod 2) (GaloisField 2 m)).injective)
  · refine Iff.trans ?_ (words_zero G hn t w hw)
    rw [← map_ofNat φ 2, ← map_pow]
    exact (congrArg (· = 0) (map_mul φ _ _).symm).to_iff.trans (map_eq_zero_iff φ inj)

/-- **A mask with a minus sign is a wire.** -/
theorem holds_neg [Fintype H] {f : ℕ} {s : σ} {k : Kind H σ} {y : H → k.P} {v : k.P} (h : Kind.Holds f s k y v) :
    Kind.Holds f s k (fun j => -y j) (-v) :=
  h.map ⟨-AddMonoidHom.id _, fun _ _ => (mul_neg _ _).symm, fun _ _ => (mul_neg _ _).symm, fun _ => neg_mem⟩

/-- **Control: no factor.** Modulo 4 the values 3 and 1 have the true reply 0. The row `3 + 1 - 0` is not zero in the Galois ring,
and it is zero with the factor 4. -/
theorem factor_needed {d : ℕ} [NeZero d] (G : Galois d) (t : Spots H σ G.R) :
    let k := words G (show 2 ≤ 4 by norm_num) t
    ∃ (x y : k.P) (e : k.V), x ∈ k.W ∧ y ∈ k.W ∧ e = k.pr (x + y) ∧ x + y - k.up e ≠ 0 ∧ 2 ^ (4 - 2) * (x + y - k.up e) = 0 := by
  intro k
  have m : ∀ c : ℕ, (c : G.R) ∈ k.W := fun c => natCast_mem k.W c
  have row : ((3 : ℕ) : G.R) + (1 : ℕ) - ((0 : ZMod (2 ^ 2)).val : G.R) = (4 : ℕ) := by rw [ZMod.val_zero]; norm_num
  have zero : (2 : G.R) ^ (4 - 2) * (((3 : ℕ) : G.R) + (1 : ℕ)) = 0 := by linear_combination G.sixteen
  refine ⟨((3 : ℕ) : G.R), ((1 : ℕ) : G.R), (0 : ZMod (2 ^ 2)), m 3, m 1,
    ((words_zero G _ t _ (add_mem (m 3) (m 1))).1 zero).symm, fun e => ?_, ?_⟩
  · exact absurd ((CharP.cast_eq_zero_iff G.R 16 4).1 (row.symm.trans e)) (by norm_num)
  · have : (2 : G.R) ^ (4 - 2) * (((3 : ℕ) : G.R) + (1 : ℕ) - ((0 : ZMod (2 ^ 2)).val : G.R)) = 0 := by
      rw [ZMod.val_zero, Nat.cast_zero, sub_zero, zero]
    exact this

/-- **Control: no test.** If all points of a field of four or more elements count as values, a kind still has two values to send,
and some value of a wire is neither 0 nor 1. -/
theorem untested_no_bit {m : ℕ} (hm : 2 ≤ m) (s : Spots H σ (GaloisField 2 m)) :
    let k : Kind H σ := { bits s with W := ⊤, up_mem := fun _ => trivial }
    Fintype.card k.V = 2 ∧ ∃ w ∈ k.W, w ≠ 0 ∧ w ≠ 1 := by
  refine ⟨ZMod.card 2, ?_⟩
  have big : 2 < Fintype.card (GaloisField 2 m) := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 m (by omega)]
    exact lt_of_lt_of_le (by norm_num) (Nat.pow_le_pow_right two_pos hm)
  obtain ⟨w, -, hw⟩ := exists_mem_notMem_of_card_lt_card (s := ({0, 1} : Finset (GaloisField 2 m))) (t := univ)
    (card_le_two.trans_lt big)
  exact ⟨w, trivial, fun e => hw (by simp [show w = 0 from e]), fun e => hw (by simp [show w = 1 from e])⟩

/-! ## Lanes -/

/-- The field with `p ^ m` elements has `m` elements that are independent over the residues modulo `p`. -/
theorem exists_lanes (p m : ℕ) [Fact p.Prime] [NeZero m] : ∃ θ : Fin m → GaloisField p m, LinearIndependent (ZMod p) θ :=
  ⟨_, (finBasisOfFinrankEq (ZMod p) _ (GaloisField.finrank p (NeZero.ne m))).linearIndependent⟩

/-- With `m` lanes in each group and one weight for a group, a false row of residues modulo `p` passes with chance at most
`p⁻ᵐ`. -/
theorem lanes_sound (p m : ℕ) [Fact p.Prime] [NeZero m] : ∃ θ : Fin m → GaloisField p m, ∀ (A : Type) [Fintype A]
    (v : A × Fin m → ZMod p), v ≠ 0 → mean (unif ((A → GaloisField p m) × (Empty → GaloisField p m)))
      (fun α => ind (∑ r, α.1 r.1 * θ r.2 * algebraMap _ _ (v r) = 0)) ≤ 1 / (p : ℝ≥0∞) ^ m := by
  obtain ⟨θ, free⟩ := exists_lanes p m
  refine ⟨θ, fun A _ v hv => ?_⟩
  have sep := lanes (ZMod p) _ _ A Empty (A × Fin m) θ free (fun r => (r.1, none)) (fun r => some r.2)
    (fun r => algebraMap _ _ (v r)) (fun r r' ne e => ⟨_, _, rfl, rfl, fun z => ne (Prod.ext (Prod.mk.inj e).1 z)⟩)
    fun r _ => ⟨_, rfl⟩
  have := (groups _ A Empty _ _ _ _ (fun z => hv (funext fun r =>
    (map_eq_zero_iff _ (algebraMap (ZMod p) (GaloisField p m)).injective).1 (congrFun z r))) sep).2 fun _ => rfl
  rw [residues_galoisField, Nat.cast_pow] at this
  simp only [weigh, Option.map_none, Option.map_some, Option.getD_none, Option.getD_some, mul_one] at this
  convert this

/-- **Lanes at full size.** Rows of bits in groups of 256, and rows of residues modulo `q = 8380417` in groups of 11, with one
uniform weight for each group. A false row passes with chance at most `2⁻²⁵⁶`, or `q⁻¹¹`. -/
theorem lanes_at_size :
    (∃ θ : Fin 256 → GaloisField 2 256, ∀ (A : Type) [Fintype A] (v : A × Fin 256 → ZMod 2), v ≠ 0 →
      mean (unif ((A → GaloisField 2 256) × (Empty → GaloisField 2 256)))
        (fun α => ind (∑ r, α.1 r.1 * θ r.2 * algebraMap _ _ (v r) = 0)) ≤ 1 / ((2 : ℕ) : ℝ≥0∞) ^ 256) ∧
    ∃ θ : Fin 11 → GaloisField 8380417 11, ∀ (A : Type) [Fintype A] (v : A × Fin 11 → ZMod 8380417), v ≠ 0 →
      mean (unif ((A → GaloisField 8380417 11) × (Empty → GaloisField 8380417 11)))
        (fun α => ind (∑ r, α.1 r.1 * θ r.2 * algebraMap _ _ (v r) = 0)) ≤ 1 / ((8380417 : ℕ) : ℝ≥0∞) ^ 11 :=
  ⟨lanes_sound 2 256, lanes_sound 8380417 11⟩

/-- **Control: rows outside the ring of values.** In one group with two independent lanes, the rows `θ₁` and `-θ₀` are not zero,
and their weighted sum is zero for all weights. -/
theorem lanes_cancel {V Λ : Type} [CommRing V] [Nontrivial V] [CommRing Λ] [Algebra V Λ] (θ : Bool → Λ)
    (free : LinearIndependent V θ) : ∃ row : Bool → Λ, (∀ p, row p ≠ 0) ∧
      ¬ Separates (fun _ => (((), none) : Unit × Option Unit)) θ row ∧
      ∀ α, ∑ p, weigh (fun _ => (((), none) : Unit × Option Unit)) θ α p * row p = 0 := by
  have ne : ∀ p : Bool, (if p then -θ false else θ true) ≠ 0 := fun p => by
    cases p <;> simp [free.ne_zero]
  refine ⟨_, ne, fun h => ne true (h _ (by simp [mul_comm]) true rfl), fun α => ?_⟩
  simp [weigh]
  ring

/-- **Control.** The claim on lanes fails without the premise that rows in lanes have their values in the ring of values. -/
theorem lanes_need_values : ¬ ∀ (V Λ L A B R : Type) [CommRing V] [CommRing Λ] [Algebra V Λ] [Fintype R] (θ : L → Λ),
    LinearIndependent V θ → ∀ (group : R → A × Option B) (lane : R → Option L) (row : R → Λ),
      (∀ p p', p ≠ p' → group p = group p' → ∃ l l', lane p = some l ∧ lane p' = some l' ∧ l ≠ l') →
        Separates group (fun p => ((lane p).map θ).getD 1) row := fun h => by
  obtain ⟨θ, free⟩ := exists_lanes 2 256
  have free := free.comp (fun b : Bool => if b then 1 else 0) (by decide)
  obtain ⟨row, -, no, -⟩ := lanes_cancel _ free
  exact no (h _ _ _ _ _ _ _ free _ some row fun p p' ne _ => ⟨_, _, rfl, rfl, ne⟩)

end SeedEngine.Witness
