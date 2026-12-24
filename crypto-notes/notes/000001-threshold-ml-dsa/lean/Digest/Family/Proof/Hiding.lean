import Digest.Family.Statement
import Digest.Proof.Hiding

/-!
# Hiding in the family

Table k has its first k lower rows planted and the others uniform. Reduction r gives table r on uniform samples and
table r + 1 on real ones. Each identity is a bijection of coins that leaves some coins unread.
-/

namespace Digest.Family

open Matrix PMF Finset Function

/-- A bijection onto pairs, of which the second part is not read. -/
theorem bind_uniform_drop {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Nonempty α] [Nonempty β] [Nonempty γ]
    (e : α ≃ β × γ) (f : α → PMF δ) (g : β → PMF δ) (h : ∀ a, f a = g (e a).1) :
    (uniformOfFintype α).bind f = (uniformOfFintype β).bind g := by
  rw [funext h, bind_uniform_equiv e fun z => g z.1, ← bind_uniform_pair fun b (_ : γ) => g b]
  simp only [bind_const]

variable {p : Params} {A : Type} [Fintype A] [DecidableEq A] (D : (A → KeyMatrix p) → PMF Bool)

private instance {I : Type} : Nonempty (RowCoins p I) := inferInstance

/-- The upper blocks, and the coins of each lower row. -/
abbrev Draw (p : Params) (A : Type) :=
  (A × Fin p.width → Fin p.rank → RP p) × (Fin p.width → RowCoins p (A × Fin p.width))

def table (k : ℕ) (ω : Draw p A) (α : A) : KeyMatrix p :=
  stack p (fun c => ω.1 (α, c)) fun r c =>
    if r.val < k then lwe p (ω.2 r).1 (ω.1 (α, c)) ((ω.2 r).2.1 (α, c)) else (ω.2 r).2.2 (α, c)

noncomputable def hybrid (k : ℕ) : PMF Bool := (uniformOfFintype (Draw p A)).bind fun ω => D (table k ω)

theorem mix_uniform (r : Fin p.width) :
    (uniformOfFintype (Samples p (A × Fin p.width))).bind (mix p r D) = hybrid D r := by
  let e : Samples p (A × Fin p.width) × (Fin p.width → RowCoins p (A × Fin p.width)) ≃
      Draw p A × (A × Fin p.width → RP p) :=
    { toFun z := ((fun i => (z.1 i).1, update z.2 r ((z.2 r).1, (z.2 r).2.1, fun i => (z.1 i).2)), (z.2 r).2.2)
      invFun z := (fun i => (z.1.1 i, (z.1.2 r).2.2 i), update z.1.2 r ((z.1.2 r).1, (z.1.2 r).2.1, z.2))
      left_inv z := by simp
      right_inv z := by simp }
  unfold mix hybrid
  rw [bind_uniform_pair]
  refine bind_uniform_drop e _ _ fun z => ?_
  congr 1
  funext α
  refine congrArg _ (funext₂ fun r' c => ?_)
  by_cases h : r' = r
  · subst h; simp [e]
  · simp [e, h]

theorem mix_real (r : Fin p.width) :
    (realSamples p (A × Fin p.width)).bind (mix p r D) = hybrid D (r + 1) := by
  let e : (Secret p × (A × Fin p.width → (Fin p.rank → RP p) × Coins p p.ηE)) ×
        (Fin p.width → RowCoins p (A × Fin p.width)) ≃
      Draw p A × (Secret p × (A × Fin p.width → Coins p p.ηE)) :=
    { toFun z := ((fun i => (z.1.2 i).1, update z.2 r (z.1.1, fun i => (z.1.2 i).2, (z.2 r).2.2)),
        (z.2 r).1, (z.2 r).2.1)
      invFun z := (((z.1.2 r).1, fun i => (z.1.1 i, (z.1.2 r).2.1 i)),
        update z.1.2 r (z.2.1, z.2.2, (z.1.2 r).2.2))
      left_inv z := by simp
      right_inv z := by simp }
  unfold mix hybrid realSamples
  rw [bind_map, Function.comp_def, bind_uniform_pair]
  refine bind_uniform_drop e _ _ fun z => ?_
  congr 1
  funext α
  refine congrArg _ (funext₂ fun r' c => ?_)
  by_cases h : r' = r
  · subst h; simp [e]
  · have : r'.val < r.val + 1 ↔ r' < r := by rw [Fin.lt_def]; have := Fin.val_ne_of_ne h; omega
    simp [e, h, this]

theorem hybrid_zero : hybrid D 0 = (uniformOfFintype (A → KeyMatrix p)).bind D := by
  let e : Draw p A ≃ (A → KeyMatrix p) × (Fin p.width → Secret p × (A × Fin p.width → Coins p p.ηE)) :=
    { toFun ω := (table 0 ω, fun r => ((ω.2 r).1, (ω.2 r).2.1))
      invFun z := (fun i t => z.1 i.1 (.inl t) i.2, fun r => ((z.2 r).1, (z.2 r).2, fun i => z.1 i.1 (.inr r) i.2))
      left_inv _ := rfl
      right_inv z := Prod.ext (by funext α t c; rcases t with t | r <;> rfl) rfl }
  exact bind_uniform_drop e _ _ fun _ => rfl

theorem hybrid_last : hybrid D p.width = (world p A).bind fun w => D w.2 := by
  let e : Draw p A ≃ ((Fin p.width → Secret p) ×
      (A → Fin p.width → (Fin p.rank → RP p) × (Fin p.width → Coins p p.ηE))) ×
        (Fin p.width → A × Fin p.width → RP p) :=
    { toFun ω := ((fun r => (ω.2 r).1, fun α c => (ω.1 (α, c), fun r => (ω.2 r).2.1 (α, c))), fun r => (ω.2 r).2.2)
      invFun z := (fun i => (z.1.2 i.1 i.2).1, fun r => (z.1.1 r, fun i => (z.1.2 i.1 i.2).2 r, z.2 r))
      left_inv _ := rfl
      right_inv _ := rfl }
  unfold world
  rw [bind_map, Function.comp_def]
  refine bind_uniform_drop e _ _ fun ω => ?_
  congr 1
  funext α
  exact congrArg _ (funext₂ fun r c => if_pos r.isLt)

theorem hides (p : Params) : Hiding p := by
  intro A _ _ D
  simp only [mlweAdv, mix_uniform, mix_real]
  rw [← hybrid_zero, ← hybrid_last, ← sum_range_sub fun k => chance (hybrid D k),
    Fin.sum_univ_eq_sum_range fun k => |chance (hybrid D (k + 1)) - chance (hybrid D k)|]
  exact abs_sum_le_sum_abs _ _

theorem hidesMarked (p : Params) : HidingMarked p := by
  intro A _ _ α D
  rw [← bind_uniform_equiv (shift p α) D]
  exact hides p fun T => D (shift p α T)

end Digest.Family
