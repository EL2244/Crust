import Pingo.Robust.Proof.Owner.Ties
import Pingo.Robust.Witness.Owner

/-! # Ties of responses: the numbers of the design, and what fails with common weights -/
noncomputable section
namespace Pingo.Robust.Witness.Owner
open Finset Function Classical Common Seeds Robust.Proof.Owner
open scoped ENNReal
variable {V E ι κ : Type} [Field E] [Fintype ι] [Fintype κ] {T : ℕ}

/-- The game of `Tied`, where the ties read the weights through `use`. The claim has `use = id`. -/
def ties (D : Entered V E ι κ T) (use : Weights E ι κ T → Weights E ι κ T)
    (A : Prog (V ⊕ V × Fin T × E × E) (Sealed.Ans (ι := ι) (κ := κ)) (V × (Fin T → Fin T → E) × (Fin T → E))) :
    Prog (V ⊕ V × Fin T × E × E) (Sealed.Ans (ι := ι) (κ := κ)) Prop := do
  let (v, ψ, g) ← A; let ω ← call (R := Sealed.Ans) (.inl v)
  let ϑ ← each T fun i => call (R := Sealed.Ans) (.inr (v, i, g i, D.sent v ω i + pads univ ψ i))
  pure ((∀ i, D.tie v (use ω) ψ i (g i) (ϑ i) = 0) ∧ ¬ (∑ i, D.response v i = 0 ∧ ∀ i, D.cell v i = 0))
/-- The two random oracles. -/
def oracles (V E ι κ : Type) [Field E] [Fintype E] [Fintype ι] [Fintype κ] (T : ℕ) :
    Env (V ⊕ V × Fin T × E × E) (Sealed.Ans (ι := ι) (κ := κ)) := .random fun | .inl _ => unif _ | .inr _ => unif E

/-- **The ties of 17 signers** over the field with `q⁸` elements, for responses of 1,280 and cells of 1,536 coefficients: `(k + 18)/q⁸` after `k` calls. -/
theorem tied_signers (D : Entered V Ext (Fin 1280) (Fin 1536) 17) (A) (k : ℕ) (h : Law.Calls (fun _ => true) A k) :
    (oracles V Ext _ _ 17).Pr (ties D id A) ≤ (k + 18) / q ^ 8 := by
  have := tied V Ext _ _ 17 D A k h
  rw [card_ext] at this
  refine this.trans (le_of_eq ?_)
  push_cast
  ring

/-- **True entries exist** for any masks, covers and masks of sketches, and all their ties are zero. -/
theorem true_ties (M : Fin T → Fin T → ι → E) (cover : Fin T → E) (r : Fin T → Fin T → E) :
    let D : Entered Unit E ι κ T := ⟨fun _ i => -pads univ M i, 0, fun _ => cover, fun _ => r, 0⟩
    ∑ i, D.response () i = 0 ∧ ∀ ω i ϑ, D.tie () ω (fun j l => ∑ t, ω.1 t * M j l t - r j l) i (cover i) ϑ = 0 :=
  ⟨by simp [Seeds.Proof.sum_pads], fun ω i ϑ => tieZero Unit E ι κ T _ () ω M i ϑ rfl rfl⟩

lemma pads_single {a b : Fin T} (h : a < b) (x : E) (i : Fin T) :
    pads univ (Pi.single a (Pi.single b x)) i = (Pi.single a x - Pi.single b x : Fin T → E) i := by
  have e (i l : Fin T) : (if i < l then (Pi.single a (Pi.single b x) : Fin T → Fin T → E) i l else
      if l < i then -(Pi.single a (Pi.single b x) : Fin T → Fin T → E) l i else 0) =
      (if l = b then if i = a then x else 0 else 0) - if l = a then if i = b then x else 0 else 0 := by
    simp only [Pi.single_apply, ite_apply, Pi.zero_apply]
    split_ifs <;> first | omega | simp
  simp only [pads, e]
  simp [sum_sub_distrib, Pi.single_apply]

/-- **Control: weights on cells must differ between signers.** If signer `b` uses the weights of signer `a`, false cells `c` and `-c` cancel through the sketch of the pair, and all ties are zero after one call. -/
theorem common_weights_fail [Fintype E] {a b : Fin T} (h : a < b) {c : κ → E} (hc : c ≠ 0) :
    let D : Entered Unit E ι κ T := ⟨0, fun _ => Pi.single a c - Pi.single b c, 0, 0, 0⟩
    ∃ A, Law.Calls (fun _ => true) A 1 ∧ (oracles Unit E ι κ T).Pr (ties D (fun ω => (ω.1, update ω.2 b (ω.2 a))) A) = 1 := by
  intro D
  refine ⟨call (R := Sealed.Ans) (.inl ()) >>= fun ω => pure ((), Pi.single a (Pi.single b (-∑ t, ω.2 a t * c t)), 0),
    ⟨le_rfl, fun _ => trivial⟩, pr_one fun r hr => ?_⟩
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨x, hx', hx⟩ := mem_lawWith_seq.1 hx
  obtain rfl := mem_lawWith_pure.1 hx
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨z, -, hr⟩ := mem_lawWith_seq.1 hr
  obtain rfl := mem_lawWith_pure.1 hr
  refine ⟨fun i => ?_, fun e => hc (by simpa [D, h.ne'] using e.2 a)⟩
  simp only [Entered.tie, D, again hx' hy, Pi.zero_apply, add_zero, pads_single h]
  by_cases p : i = a
  · simp [p, h.ne]
  · by_cases p' : i = b <;> simp [p, p', h.ne']

lemma can_give {Z : Type} {R : Z → Type} {ν : (z : Z) → PMF (R z)} (z : Z) {v : R z} (h : v ∈ (ν z).support) :
    ∃ T', (v, T') ∈ (lawWith (ro ν) (call z) fun _ => none).support := by
  rw [lawWith_call, ro_none ν rfl]
  exact ⟨_, (PMF.mem_support_map_iff ..).2 ⟨v, h, rfl⟩⟩

/-- **The event of `Tied` can occur.** A false cell passes if its weights vanish. -/
theorem false_cell_passes [Fintype E] (a : Fin T) {c : κ → E} (hc : c ≠ 0) :
    let D : Entered Unit E ι κ T := ⟨0, fun _ => Pi.single a c, 0, 0, 0⟩
    0 < (oracles Unit E ι κ T).Pr (ties D id (pure ((), 0, 0))) := by
  intro D
  obtain ⟨T', hT⟩ : ∃ T', ((0 : Weights E ι κ T), T') ∈
      (lawWith (oracles Unit E ι κ T).answer (call (R := Sealed.Ans) (.inl ())) fun _ => none).support :=
    can_give _ (PMF.mem_support_uniformOfFintype _)
  obtain ⟨z, hz⟩ := (lawWith (oracles Unit E ι κ T).answer
    (each T fun i => call (R := Sealed.Ans) (.inr ((), i, 0, 0 + pads univ 0 i))) T').support_nonempty
  refine ENNReal.toReal_pos ((PMF.mem_support_bind_iff ..).2 ⟨_, (PMF.mem_support_pure_iff ..).2 rfl, (PMF.mem_support_map_iff ..).2
    ⟨(True, z.2), mem_lawWith_seq.2 ⟨_, mem_lawWith_pure.2 rfl, mem_lawWith_seq.2 ⟨_, hT, mem_lawWith_seq.2 ⟨z, hz,
      mem_lawWith_pure.2 (Prod.ext (eq_true ?_).symm rfl)⟩⟩⟩, rfl⟩⟩) (PMF.apply_ne_top _ _)
  exact ⟨fun i => by simp [Entered.tie, D, pads], fun e => hc (by simpa [D] using e.2 a)⟩

/-- **Linear forms over the field with `q⁸` elements** vanish with chance at most `q⁻⁸`. -/
theorem vanishes_ext (u : ι → Ext) (hu : u ≠ 0) : (unif (ι → Ext)).toOuterMeasure {ω | ∑ t, ω t * u t = 0} ≤ 1 / q ^ 8 := by
  refine (vanishes Ext ι u hu).trans (le_of_eq ?_)
  rw [IsLocalRing.ResidueField, IsLocalRing.maximalIdeal_eq_bot, Nat.card_congr (RingEquiv.quotientBot Ext).toEquiv,
    Nat.card_eq_fintype_card, card_ext, one_div, Nat.cast_pow]

/-- **Control: the size of the ring is not the bound.** Modulo 4 the form `2 ω` vanishes with chance 1/2, which is one over the size of the residue field. -/
theorem vanishes_four : IsLocalRing (ZMod 4) ∧ (unif (Unit → ZMod 4)).toOuterMeasure {ω | ∑ t, ω t * 2 = 0} = 1 / 2 := by
  have : Nontrivial (ZMod 4) := ⟨0, 1, by decide⟩
  refine ⟨.of_isUnit_or_isUnit_one_sub_self fun a => by simp only [isUnit_iff_exists_inv]; revert a; decide, ?_⟩
  rw [PMF.toOuterMeasure_uniformOfFintype_apply, show Fintype.card {ω : Unit → ZMod 4 | ∑ t, ω t * 2 = 0} = 2 by decide,
    show Fintype.card (Unit → ZMod 4) = 2 * 2 by simp]
  push_cast
  rw [ENNReal.div_eq_div_iff] <;> norm_num

end Pingo.Robust.Witness.Owner
