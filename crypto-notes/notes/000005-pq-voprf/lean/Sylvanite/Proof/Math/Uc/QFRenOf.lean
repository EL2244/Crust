import Sylvanite.Proof.Math.Uc.QFMid
import Sylvanite.Proof.Math.Uc.QFSideA
import Sylvanite.Proof.Math.Uc.QConj
/-! The renaming step of the foreign hop, for any transformer that does what game B does. -/
open ENNReal
namespace Sylvanite.Quantum.Foreign
variable {K T Z : Type} {RK : K → Type} {RZ : Z → Type} {A N Ref Key Ld CK : Type}
  {F : Foreign RK T RZ N Ref Key Ld CK} [DecidableEq Ref] [DecidableEq K] [DecidableEq T]
  [DecidableEq Z] [DecidableEq N] [∀ c, Fintype (RK c)] [∀ c, Nonempty (RK c)] [Fintype A]
  [DecidableEq A] [Nonempty A] [∀ z, Fintype (RZ z)] [∀ z, Nonempty (RZ z)] [Fintype T] [Fintype N]
  {M : Reg (Q3 K T Z)} {α β ρ : Type} {d : ℕ}

theorem Laws.renames_of (h : F.Laws d) {cl} (hl : ∀ l, (F.load l).QBound cl) {rel e}
    (he : ∀ H r, Insens rel e fun p => evalD H none (F.find p r))
    (Φ : Renamer (RK := RK) (T := T) (RZ := RZ) (N := N) (Ref := Ref) (Key := Key) (Ld := Ld)
      (CK := CK) A M)
    (hB : ∀ (α : Type) (c : F.Ctx A M α) (g : α → ℝ≥0∞), (∀ a, g a ≤ 1) →
      Below (h.val true c g) (Ex (F.w2 Φ c) g)) : F.Renames Φ (dRen cl e) :=
  fun α _ pre hon _ _ _ _ hp hq hn ho g hg => below_of (hB α _ g hg) fun H₀ => by
    rw [h.valA _ hg]
    exact h.mid hl (fun _ _ _ _ hK hQ _ hg s φ =>
      (Ren.conj_from (h.ren H₀) (closed _) (he H₀) hK hQ hg s φ).1) pre hon hp hq hn ho hg

end Sylvanite.Quantum.Foreign
