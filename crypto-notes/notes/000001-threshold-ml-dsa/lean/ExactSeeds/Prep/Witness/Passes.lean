import ExactSeeds.Prep.Witness.Picker
import ExactSeeds.Prep.Proof.Passes
/-! # Witness: a batch among nine holders passes inside the bound -/
noncomputable section
namespace ExactSeeds.Prep.Witness
open Classical Finset Design
open Common (q mean ind)
open SeedEngine.Setting (real bound sampler)
open scoped BigOperators ENNReal

variable (κ : Key)
/-- The plan for the first request, on any known streams. -/
def Key.plan (known : κ.design.setting.Table) : κ.design.setting.Plan where
  prog := program (κ.order false 0)
  known := known
  lasting _ _ := none
  priv _ := ()
  salt := 0
  name ν := (ν, none)
  source _ c := (0, ((address (κ.order false 0) c).map (·.tag)).getD (.gate 0))
  first _ _ := ()
  entry _ _ _ := ()
  rule _ _ m := ∑ j, m j
  write _ m := (Fintype.equivFin κ.design.setting.Msg m : ℕ)
  lead := (0 : Fin 9)
theorem Key.plan_fits (known) : (κ.plan known).Fits κ.profile where
  parse _ _ := rfl
  fresh s c := if_neg fun ⟨_, lt, ne⟩ => ne (by
    obtain ⟨a, t⟩ := c
    obtain rfl : a = 0 := Fin.ext (Nat.lt_one_iff.1 lt)
    exact ite_self _)
  allowed _ _ := trivial
  needs _ l := l.elim
  shared _ l := l.elim
  read r m _ _ _ := by
    have key {α : Type} [Fintype α] (a : α) : (if h : (Fintype.equivFin α a : ℕ) < Fintype.card α then
        some ((Fintype.equivFin α).symm ⟨_, h⟩) else none) = some a := (dif_pos (Fin.is_lt _)).trans (by simp)
    dsimp only [Key.profile, Key.plan]
    exact key m
/-- **A batch passes inside the bound.** Among nine holders, of which five or more are honest, the first request passes on the engine
but for a chance of `2⁻²²⁰`, and over the preparation but for `2⁻¹¹⁹`. Its counts are within the caps. -/
theorem passes_met (known : κ.design.setting.Table) (h : κ.design.Sound) : let X := κ.profile; let p := κ.plan known
    p.Fits X ∧ 5 ≤ #{j | p.Honest j} ∧ (counted p).Bound (p.run X) ∧ (counted p).Capped X ∧
    mean ((real X).law (p.run X)) (fun r => ind (¬ ∀ j, p.Honest j → (r.2.2 j).isSome)) ≤ 1 / 2 ^ 220 ∧
    mean ((κ.picker.world h X (sampler tools)).law (p.run X)) (fun r => ind (¬ ∀ j, p.Honest j → (r.2.2 j).isSome)) ≤
      1 / 2 ^ 119 := by
  obtain ⟨calls, real, ideal⟩ := Proof.passes _ _ h _ κ.design_ok _ κ.serves (q ^ 11) (Nat.one_le_pow _ _ (by decide))
    (realized_met κ).2.2.2.2.2.1 _ (κ.plan_fits known) rfl
  have small : (counted (κ.plan known)).hashes ≤ 2 ^ 64 := by
    have last := last_lt κ false 0
    have las : Fintype.card ((s : κ.design.setting.S) × κ.design.setting.Las s) = 0 :=
      Fintype.card_eq_zero_iff.2 ⟨fun x => x.2.elim⟩
    have nine : Fintype.card κ.design.setting.H = 9 := Fintype.card_fin 9
    have parts : SeedEngine.parts κ.design.setting.deep = 325 := (by decide : SeedEngine.parts 25 = 325)
    simp only [counted, las, nine, parts, show (κ.plan known).prog = program (κ.order false 0) from rfl]
    omega
  obtain ⟨cap, lt, -⟩ := (bound_small κ).2 (counted (κ.plan known)) (small.trans (by norm_num)) (small.trans (by norm_num))
    (small.trans (by norm_num)) (small.trans (by norm_num)) (by decide : 1 ≤ 2 ^ 64)
  refine ⟨κ.plan_fits known, ?_, calls, cap, real.trans (node_le ..), (ideal _ (.inr rfl)).trans
    ((add_le_add (node_le ..) (ENNReal.ofReal_le_ofReal lt.le)).trans ?_)⟩
  · have c : #κ.C ≤ 4 := (card_le_card κ.within).trans_eq κ.plus.2
    have : ({j | (κ.plan known).Honest j} : Finset (Fin 9)) = κ.Cᶜ := by
      ext j
      exact mem_filter.trans ((and_iff_right (mem_univ _)).trans ((and_iff_right (mem_univ _)).trans mem_compl.symm))
    refine le_trans ?_ (congrArg card this).ge
    rw [card_compl, Fintype.card_fin]
    omega
  · rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
      ENNReal.toReal_ofReal (by positivity)]
    simp only [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_one]
    norm_num
end ExactSeeds.Prep.Witness
