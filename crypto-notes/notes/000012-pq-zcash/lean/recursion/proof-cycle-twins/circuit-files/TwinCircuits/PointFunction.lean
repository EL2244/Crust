import TwinCircuits.HistorySlots
/-! Both kinds of cells show one function on points (key, message, output block): distinct points lie at distinct places. -/
open Classical
namespace RecursiveGate
open TowerProofs TowerField Rows RecursiveVerifier.WholeMessageStep
open ChildLayoutSteps (Cell own cT w8)
open TowerProofs.BlakeCipher (outp)
abbrev Pnt := D × List K × ℕ
/-- block j of a whole message, or a tagged call -/
abbrev Use := Wi × Fin 257 ⊕ {z : In // ∃ u, z.ct = cT u ∧ CompiledCircuits.MaskedVerifierText.Slice u 0x1b00000040}
def Use.pt : Use → Pnt | .inl x => (x.1.1, ms x.1, x.2) | .inr z => (z.1.cv, w8 z.1, z.1.ct.c.toNat)
noncomputable def Use.at : Use → (Wi ⊕ In) × Fin 257 | .inl x => (.inl x.1, x.2) | .inr z => (.inr (own z.1).1, (own z.1).2)
/-- how a message log and ChildLayoutSteps.prim read the place -/
def Use.rd : Use → Out ≃ Out | .inl _ => .refl _ | .inr z => outp z.1.cv
theorem pt_inj : Function.Injective Use.pt := by
  have k : ∀ z : {z : In // ∃ u, z.ct = cT u ∧ CompiledCircuits.MaskedVerifierText.Slice u 0x1b00000040}, z.1.ct = cT z.1.ct.c ∧ 257 ≤ z.1.ct.c.toNat := fun ⟨z, u, e, a⟩ => by dsimp only; rw [e]; exact ⟨rfl, Gt.apart a⟩
  rintro (x | x) (y | y) e <;> simp only [Use.pt, Prod.mk.injEq] at e
  · exact congrArg _ (Prod.ext (Prod.ext e.1 (Subtype.ext e.2.1)) (Fin.ext e.2.2))
  · have := (k y).2; have := x.2.2; omega
  · have := (k x).2; have := y.2.2; omega
  have c : x.1.ct = y.1.ct := by rw [(k x).1, (k y).1, BitVec.eq_of_toNat_eq e.2.2]
  refine congrArg _ (Subtype.ext ?_); obtain ⟨a, b, -⟩ := e; generalize x.1 = p, y.1 = q at a b c
  obtain ⟨_, _, ⟨⟩, ⟨⟩⟩ := p; obtain ⟨_, _, ⟨⟩, ⟨⟩⟩ := q; cases a; cases c; cases b; rfl
theorem at_inj : Function.Injective Use.at := by
  rintro (x | x) (y | y) e <;> simp only [Use.at, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and] at e
  exacts [congrArg _ (Prod.ext e.1 e.2), congrArg _ (Subtype.ext (ChildLayoutSteps.own_inj (Prod.ext e.1 e.2)))]
theorem one_O : let S := fun (ω : Wi ⊕ In → Cell) (O : Pnt → Out) => ∀ x : Use, x.rd (ω x.at.1 x.at.2) = O x.pt
    (Function.Injective Use.pt ∧ Function.Injective Use.at) ∧ (∀ ω, ∃ O, S ω O) ∧ ∀ O, ∃ ω, S ω O :=
  ⟨⟨pt_inj, at_inj⟩, fun ω => ⟨_, fun x => (pt_inj.extend_apply (fun x => x.rd (ω x.at.1 x.at.2)) default x).symm⟩,
    fun O => ⟨Function.curry (Function.extend Use.at (fun x => x.rd.symm (O x.pt)) default), fun x => (congrArg x.rd (at_inj.extend_apply _ _ x)).trans (x.rd.apply_symm_apply _)⟩⟩
#print axioms one_O
end RecursiveGate
