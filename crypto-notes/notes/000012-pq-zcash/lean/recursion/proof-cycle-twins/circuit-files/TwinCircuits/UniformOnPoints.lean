import TwinCircuits.PointFunction
/-! The values that a uniform function on cells shows at the points in use are those of one uniform function on these points. -/
open Finset Classical
attribute [-instance] instDecidableEqProd Fintype.decidablePiFintype instDecidableEqSum
namespace RecursiveGate
open TowerProofs Rows RecursiveVerifier.WholeMessageStep
open ChildLayoutSteps (Cell)
attribute [-instance] instDecidableEqD instDecidableEqIn instDecidableEqOut
noncomputable instance : Fintype Use := .ofInjective _ at_inj
noncomputable def shows (ω : Wi ⊕ In → Cell) (x : Use) : Out := x.rd (ω x.at.1 x.at.2)
noncomputable def put (ω : Wi ⊕ In → Cell) (O : Use → Out) (c : Wi ⊕ In) : Cell := fun j => Function.extend Use.at (fun x => x.rd.symm (O x)) (fun p => ω p.1 p.2) (c, j)
theorem put_at (ω O) (x : Use) : put ω O x.at.1 x.at.2 = x.rd.symm (O x) := at_inj.extend_apply (fun x : Use => x.rd.symm (O x)) _ x
theorem shows_put (ω O) : shows (put ω O) = O := funext fun x => by rw [shows, put_at, Equiv.apply_symm_apply]
theorem put_put (ω O) : put (put ω O) (shows ω) = ω := funext₂ fun c j => by
  by_cases u : ∃ x : Use, x.at = (c, j)
  · obtain ⟨x, e⟩ := u; have := put_at (put ω O) (shows ω) x; rwa [shows, Equiv.symm_apply_apply, e] at this
  · simp only [put, Function.extend_apply' _ _ _ u]
theorem unif (E : (Use → Out) → Prop) : (rf (Wi ⊕ In) Cell).Pr (fun ω => E (shows ω)) = (rf Use Out).Pr E := by
  have c : #(({ω | E (shows ω)} : Finset (rf (Wi ⊕ In) Cell).Ω) ×ˢ (univ : Finset (rf Use Out).Ω)) = #((univ : Finset (rf (Wi ⊕ In) Cell).Ω) ×ˢ ({O | E O} : Finset (rf Use Out).Ω)) :=
    card_nbij' (fun p => (put p.1 p.2, shows p.1)) (fun p => (put p.1 p.2, shows p.1)) (fun p m => mem_product.2 ⟨mem_univ _, mf.2 ⟨mem_univ _, (mf.1 (mem_product.1 m).1).2⟩⟩)
      (fun p m => mem_product.2 ⟨mf.2 ⟨mem_univ _, (shows_put ..).symm ▸ (mf.1 (mem_product.1 m).2).2⟩, mem_univ _⟩) (fun _ _ => Prod.ext (put_put ..) (shows_put ..)) fun _ _ => Prod.ext (put_put ..) (shows_put ..)
  rw [card_product, card_product, card_univ, card_univ] at c
  exact (div_eq_div_iff (Nat.cast_pos.2 Fintype.card_pos).ne' (Nat.cast_pos.2 Fintype.card_pos).ne').2 (by rw [← Nat.cast_mul, ← Nat.cast_mul, c, mul_comm])
#print axioms unif
end RecursiveGate
