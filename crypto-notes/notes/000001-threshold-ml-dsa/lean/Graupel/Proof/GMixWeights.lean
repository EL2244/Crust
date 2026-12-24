import Graupel.Proof.GMixNonce
import Graupel.Proof.GMixReads
import Graupel.Proof.GMixSigns
open Graupel.Rejection
noncomputable section
namespace Graupel.Proof.Plan
open Classical Finset Function Mldsa.LawG Mldsa.LawG.VG
open Graupel (Site)
open Graupel.Proof.Run (Place)
open Graupel.Rejection.Abstract (rho)
open Graupel.Proof.Gate (Hidden source)
set_option synthInstance.maxSize 2048

abbrev realSigns (ξ : State) : Co → Bool := Mask.sub ξ.1.1 fun k => (ξ.2 k).1
theorem state_iff (ω : Seeds) (ξ : State) : state ω = ξ ↔
    ((∀ i, (state ω).1.2 i = ξ.1.2 i) ∧ (∀ k, ((state ω).2 k).2 = (ξ.2 k).2) ∧
      ∀ i, plus ω.1 (co i).1 (co i).2 = realSigns ξ i) ∧ ω.2 = fun m => ξ.1.1 (.inl m, true) := by
  constructor
  · rintro rfl
    exact ⟨⟨fun _ => rfl, fun _ => rfl, fun i => (sub_state ω i).symm⟩, rfl⟩
  · rintro ⟨⟨a, b, c⟩, d⟩
    refine Prod.ext (Prod.ext (funext fun i => ?_) (funext a)) (funext fun k => Prod.ext (funext fun i => ?_) (b k))
    · rcases i with ⟨⟨k, i, e⟩ | p, _ | _⟩
      exacts [c _, congrFun d _, c _, c _]
    · have x := c (.inl (k, i, false), true)
      have y := c (.inl (k, i, true), true)
      rw [co_mask] at x y
      exact Prod.ext x y

theorem shifted_bij : Bijective shifted := (Equiv.addRight (384 : ZP)).bijective
def four (g : Bool × Bool → ZP) : VU.Om :=
  ((shifted (g (false, false)), shifted (g (false, true))), shifted (g (true, false)), shifted (g (true, true)))
theorem four_bij : Bijective four := by
  refine ⟨fun g g' h => ?_, ?_⟩
  · simp only [four, Prod.mk.injEq, shifted_bij.injective.eq_iff] at h
    funext ⟨a, b⟩
    cases a <;> cases b <;> simp only [h]
  · rintro ⟨⟨a, b⟩, c, d⟩
    obtain ⟨a, rfl⟩ := shifted_bij.surjective a; obtain ⟨b, rfl⟩ := shifted_bij.surjective b
    obtain ⟨c, rfl⟩ := shifted_bij.surjective c; obtain ⟨d, rfl⟩ := shifted_bij.surjective d
    exact ⟨fun x => cond x.1 (cond x.2 d c) (cond x.2 b a), rfl⟩
theorem four_law (c : VU.Om) : prob (fun g => four g = c) = 1 / 769 ^ 4 := by
  rw [prob_point four_bij]
  simp only [Nat.card_prod, Nat.card_fin]; norm_num
def headFrom (g : Heads × Bool → ZP) : Fin P4 := modP4 (noiseOf fun i => step0 (g (i, false)) + step1 (g (i, true)))
theorem residue_val (h : Fin P4) : modP4 h.val = h := Fin.ext (by
  show ((h.val : ℤ) % (P4 : ℕ)).toNat = h.val
  rw [← Int.natCast_mod, Int.toNat_natCast, Nat.mod_eq_of_lt h.2])
theorem head_law (h : Fin P4) : prob (fun g => headFrom g = h) = noiseChance h.val := by
  let e : (Heads × Bool → ZP) ≃ (Heads → ZP × ZP) :=
    ⟨fun g i => (g (i, false), g (i, true)), fun φ x => cond x.2 (φ x.1).2 (φ x.1).1,
      fun g => funext fun ⟨i, b⟩ => by cases b <;> rfl, fun _ => rfl⟩
  rw [noiseChance, chance_unif, ENNReal.toReal_ofReal (prob_nonneg _), residue_val, ← prob_equiv e]
  rfl
theorem plus_eq (φ : Residues) (d : Fin 2) (b : Bool) (s : Spot) (h) :
    plus φ ⟨2 * d + b.toNat, h⟩ s = plusOf b fun z => entry φ z s ⟨6 + d, by omega⟩ := by
  have e : (decide ((2 * d.val + b.toNat) % 2 = 1) = b) ∧ 6 + (2 * d.val + b.toNat) / 2 = 6 + d := by
    revert d b; decide
  simp only [plus, plusOf, signs_block, e.1, e.2]

theorem inputs_law (ω₂ : Fin 7 × Fin 12 × Bool → Bool) (ξ : State) :
    prob (fun φ : Residues => (∀ i, (state (φ, ω₂)).1.2 i = ξ.1.2 i) ∧ (∀ k, ((state (φ, ω₂)).2 k).2 = (ξ.2 k).2) ∧
      ∀ i, plus φ (co i).1 (co i).2 = realSigns ξ i) = (∏ _i : Co, (1 / 769 ^ 4 : ℝ)) * ((∏ k, noiseChance (ξ.2 k).2.val) *
      ∏ p : Pairs, Mask.φ2 (1 / 769 ^ 3) (realSigns ξ (p, false)) (realSigns ξ (p, true)) / 4) := by
  have a := prob_rows fun (i : Co) g => four g = ξ.1.2 i
  have b := prob_rows fun (k : Fin 7) g => headFrom g = (ξ.2 k).2
  have c := prob_rows fun (p : Pairs) g =>
    plusOf false g = realSigns ξ (p, false) ∧ plusOf true g = realSigns ξ (p, true)
  simp only [four_law, head_law, pair_law] at a b c
  rw [← a, ← b, ← c, ← prob_sum, ← prob_sum, ← prob_look]
  refine prob_congr fun φ => and_congr Iff.rfl (and_congr (forall_congr' fun k => ?_) ?_)
  · have e : ((state (φ, ω₂)).2 k).2 = headFrom fun l => look φ (.inr (.inl (k, l))) :=
      congrArg (fun u => modP4 (noiseOf u)) (funext fun i => pv_block φ 8 _)
    rw [e]
  · have e (p : Pairs) (b : Bool) : plus φ (co (p, b)).1 (co (p, b)).2 = plusOf b fun z => look φ (.inr (.inr (p, z))) :=
      plus_eq φ _ b _ _
    simp only [Prod.forall (β := Bool), Bool.forall_bool, e]

theorem weights : Weights := fun ξ => by
  have fresh : (Nat.card (Fin 7 × Fin 12 × Bool → Bool) : ℝ) = 2 ^ (Fintype.card (Fin 7) * 24) := by
    simp only [Nat.card_fun, Nat.card_prod, Nat.card_fin, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
      Fintype.card_fin]
    norm_num
  have two : (2 : ℝ) ^ Fintype.card Co = ∏ _p : Pairs, (4 : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_bool, prod_const, card_univ, mul_comm, pow_mul]; norm_num
  have real := Mask.real_law fixed0 fixed1 ξ.1.1 fun k => (ξ.2 k).1
  rw [unif_map, prob_congr (state_iff · ξ)]
  refine congrArg _ (Eq.trans ?_ (prob_prod (fun φ : Residues => (∀ i, (state (φ, fun _ => true)).1.2 i = ξ.1.2 i) ∧
    (∀ k, ((state (φ, fun _ => true)).2 k).2 = (ξ.2 k).2) ∧ ∀ i, plus φ (co i).1 (co i).2 = realSigns ξ i)
    fun r : Fin 7 × Fin 12 × Bool → Bool => r = fun m => ξ.1.1 (.inl m, true)).symm)
  rw [inputs_law, prob_point (f := fun r => r) bijective_id, fresh, prod_div_distrib (g := fun _ => (4 : ℝ)), ← real, ← two]
  show signLaw.φ ξ.1.1 * ((∏ _i : Co, (1 / 769 ^ 4 : ℝ)) / 2 ^ Fintype.card Co) *
    ∏ k, Mask.κ (1 / 769 ^ 3) k ξ.1.1 (ξ.2 k).1 * noiseChance (ξ.2 k).2.val = _
  rw [prod_mul_distrib]
  generalize ∏ _i : Co, (1 / 769 ^ 4 : ℝ) = w, Fintype.card Co = n, Fintype.card (Fin 7) * 24 = m
  field_simp
end Graupel.Proof.Plan
