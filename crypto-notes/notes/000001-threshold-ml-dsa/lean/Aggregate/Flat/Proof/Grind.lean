import Aggregate.Flat.Statement.Rounds
import Aggregate.Outer.Proof.WordReading.Top
open Aggregate.Iop Compressed

/-! # Proof of work before each run of draws -/

noncomputable section
namespace Aggregate.Flat
open Classical Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.WordReading Aggregate.Iop.StreamProof
open scoped ENNReal
variable {S : Type}

theorem pr_unif {C : Type} [Fintype C] [Nonempty C] (B : Set C) :
    Pr (PMF.uniformOfFintype C) B = ENNReal.ofReal (chance B : ℚ) := by
  rw [Pr, PMF.toOuterMeasure_uniformOfFintype_apply, chance, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  push_cast
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

theorem pr_tested {C : Type} (μ : PMF C) (A : Set Word) (B : Set C) :
    Pr ((PMF.uniformOfFintype Word).bind fun w => μ.map (w, ·)) {c | c.1 ∈ A ∧ c.2 ∈ B} =
      Pr (PMF.uniformOfFintype Word) A * Pr μ B := by
  rw [Pr, PMF.toOuterMeasure_bind_apply, Pr, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun w => ?_
  rw [PMF.toOuterMeasure_map_apply]
  by_cases h : w ∈ A
  · rw [Set.indicator_of_mem h]; congr 2; ext c; simp [h]
  · rw [Set.indicator_of_notMem h, zero_mul, show ((w, ·) ⁻¹' {c : Word × C | c.1 ∈ A ∧ c.2 ∈ B}) = ∅ by ext c; simp [h]]
    simp

/-- A nonce before each run of draws multiplies the error of each round by the chance of its test. -/
theorem doomed_grind {g : ℕ} (hg : g % 64 ≤ 56) {x κ : ℚ} (hx : x * Iop.pass g ≤ κ) {R : S → Prop} :
    ∀ {p : Prot S}, Doomed (ENNReal.ofReal x) R p → Doomed (ENNReal.ofReal κ) R (grind g p)
  | .done none, _ => trivial
  | .done (some _), h => h
  | .send _ _, h => fun m => doomed_grind hg hx (h m)
  | .chal C μ k, h => by
    refine doomed_chal_of_bad {c | c.1 ∈ {w : Word | passes g w} ∧ c.2 ∈ {c | ¬ Doomed (ENNReal.ofReal x) R (k c)}} ?_
      fun c hc => doomed_check.2 fun hw => doomed_grind hg hx (not_not.1 fun hn => hc ⟨hw, hn⟩)
    have hp : (0 : ℝ) ≤ (Iop.pass g : ℚ) := by exact_mod_cast (show 0 ≤ Iop.pass g by unfold Iop.pass; positivity)
    rw [pr_tested, pr_unif, chance_passes hg]
    refine (mul_le_mul_right h _).trans ?_
    rw [← ENNReal.ofReal_mul hp, mul_comm]
    exact ENNReal.ofReal_le_ofReal (by exact_mod_cast hx)

/-- Rounds of degree 4 at most over the field of 2^128 elements, under nonces of 16 bits. -/
theorem doomed_grind16 {R : S → Prop} {p : Prot S} (h : Doomed (ENNReal.ofReal (4 / 2 ^ 128 : ℚ)) R p) :
    Doomed κ R (grind 16 p) := doomed_grind (by norm_num) (by norm_num [Iop.pass, eighths]) h

theorem unif_prod {A B : Type} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] :
    PMF.uniformOfFintype (A × B) = (PMF.uniformOfFintype A).bind fun a => (PMF.uniformOfFintype B).map (a, ·) := by
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_eq_single a fun a' h => by rw [PMF.map_apply]; simp [Ne.symm h], PMF.map_apply,
    tsum_eq_single b fun b' h => by simp [Ne.symm h]]
  simp [ENNReal.mul_inv]

theorem law_tested {C : Type} (d : Decode C) :
    (PMF.uniformOfFintype (Fin (Decode.word.pair d).w → Word)).map (Decode.word.pair d).run =
      (PMF.uniformOfFintype Word).bind fun w => ((PMF.uniformOfFintype (Fin d.w → Word)).map d.run).map (w, ·) := by
  have h : (Decode.word.pair (⟨d.w, id⟩ : Decode (Fin d.w → Word))).Uniform := pair_uniform word_uniform (PMF.map_id _)
  refine ((PMF.map_comp (Decode.word.pair (⟨d.w, id⟩ : Decode (Fin d.w → Word))).run _ (Prod.map id d.run)).symm.trans
    (congrArg _ h)).trans ?_
  rw [unif_prod, PMF.map_bind]
  exact congrArg _ (funext fun w => by rw [PMF.map_comp, PMF.map_comp]; rfl)

theorem follows_grind (g : ℕ) : ∀ {p : Prot S} {ss : List Step}, Follows p ss → Follows (grind g p) (tested ss)
  | .done none, _, _ => trivial
  | .done (some _), _, h => by obtain rfl : _ = [] := h; rfl
  | .send _ _, _, h => by
    obtain ⟨d, ss, rfl, h1, h2⟩ := follows_send_inv h
    exact follows_send h1 fun m => follows_grind g (h2 m)
  | .chal _ _ _, _, h => by
    obtain ⟨d, ss, rfl, rfl, h2⟩ := follows_chal_inv h
    exact ⟨⟨rfl, law_tested d⟩, fun c => follows_check (follows_grind g (h2 c.2))⟩

theorem tested_msg {M : Type} (d : Decode M) (ss) : tested (.msg d :: ss) = .msg d :: tested ss := rfl
theorem tested_draw {C : Type} (d : Decode C) (ss) : tested (.draw d :: ss) = .draw (Decode.word.pair d) :: tested ss := rfl
/-- A run of draws under its own nonce. -/
theorem follows_ground' {g : ℕ} {C : Type} [Fintype C] [Nonempty C] {k : C → Prot S} {ss : List Step} {d : Decode C}
    (hd : d.Uniform) (h : ∀ c, Follows (k c) (tested ss)) : Follows (ground g C k) (tested (.draw d :: ss)) :=
  follows_ground (pair_uniform word_uniform hd) h

end Aggregate.Flat
