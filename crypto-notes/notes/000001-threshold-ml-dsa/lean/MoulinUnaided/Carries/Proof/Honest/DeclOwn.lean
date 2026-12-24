import MoulinUnaided.Carries.Witness.EngineParty
import MoulinUnaided.Proof.EngineWitness.DeclOwn
open _root_.Common Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Decl
open Classical Finset Real
open scoped ENNReal
variable {G : Setup}
attribute [local irreducible] co Moulin.Engine.size pos cen elt challenge

theorem err_ofC (D : Scene G) (j : Party G) (τ : Tape G) {γ : O} (hγ : In 128 γ) (l : Relation G) (h1 : l.mod = Q0)
    (h2 : τ.sentC D j γ (.tau l) = pos Q0 (D.plain τ.mask l + τ.me l))
    (h3 : D.b (τ.sentC D j γ) l = pos Q0 (D.plain τ.x.w l + τ.x.e l + 0))
    (h4 : D.map (τ.z γ) l = D.plain (τ.mask + γ • τ.w) l) (h5 : D.plain τ.x.w l = D.plain τ.w l) :
    Moulin.Engine.size (D.err γ (τ.sentC D j γ) (τ.z γ) l) ≤ Moulin.Engine.size (τ.me l + γ * τ.x.e l) := by
  rw [Scene.err, h1, h2, h3, h4]
  exact err_aux D hγ τ.mask τ.w τ.x.w _ _ _ h5
attribute [local irreducible] Scene.plain in
theorem err_leC (D : Scene G) (j : Party G) (τ : Tape G) {γ : O} (hγ : In 128 γ) (i) :
    Moulin.Engine.size (D.err γ (τ.sentC D j γ) (τ.z γ) (lineAt j i)) ≤ Moulin.Engine.size (τ.me (lineAt j i) + γ * τ.x.e (lineAt j i)) := by
  refine err_ofC D j τ hγ _ ?_ ?_ ?_ ?_ (plain_w D j τ i) <;> rcases i with i | i | i | i <;> rfl
theorem own18_outC (j : Party G) (sc : Tape G → Scene G) (c : Coin3) : mean (lawD false (taped j)) (fun τ =>
    miss ((sc τ).Binds {j} 1 (challenge c) (τ.sentC (sc τ) j (challenge c)) (τ.z (challenge c)))) ≤ nano 5 := by
  refine (mean_taped_le j _).trans ((mul_le_mul_right ((mean_union univ _ (fun i τ => Sum.elim
    (fun i => Moulin.Engine.size (τ.mw (partAt j i) + challenge c * τ.x.w (partAt j i)) ≤ 4600)
    (fun i => Moulin.Engine.size (τ.me (lineAt j i) + challenge c * τ.x.e (lineAt j i)) ≤ 4600) i) fun τ _ h => ?_).trans
    (sum_le_sum (g := fun _ => ENNReal.ofReal (1 / 32 / 10 ^ 9)) fun i _ => ?_)) _).trans ?_)
  · have hp i := h (.inl i) (mem_univ _)
    have hl i := (err_leC (sc τ) j τ (In_gamma c) i).trans (h (.inr i) (mem_univ _))
    refine ⟨fun k hk i => ?_, hp (.inr (.inr 0)), hp (.inr (.inr 1)), hp (.inr (.inr 2)), hl (.inr (.inr (.inr ()))),
      fun g => hl (.inr (.inr (.inl g))), fun g => ⟨hp (.inr (.inl g)), hl (.inr (.inl g))⟩⟩
    obtain rfl := mem_singleton.1 hk
    exact ⟨hp (.inl i), hl (.inl i)⟩
  · rcases i with i | i
    · exact part_out j c i
    · exact line_out j c i
  · rw [sum_const, card_univ]
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
end MoulinUnaided.Engine.Witness.Decl
