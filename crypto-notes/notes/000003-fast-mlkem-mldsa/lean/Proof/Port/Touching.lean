import Proof.Top.Serves
/-! # Constant time for functions that follow stored pointers -/
namespace PQ.Port
open NistP.Edge

def TouchingWith (P : Program) (X : Outside) (Λ : Leak) (name : String) (μ : Meaning)
    (shown : Nat → List Val → List Bytes → List Event → List Event) : Prop :=
    ∀ m args ins, P.Loaded m → μ.sig.Fits m args → μ.sig.Plain m args → μ.sig.inCells m args = ins.map cells → μ.pre ins →
      ∃ v m', Ev P X Λ (.call name args) #[] m (.ok [v]) #[] m' (shown m.size args (μ.seen ins) (μ.sig.touched m args)) ∧
        ((∃ outs, μ.post ins outs ∧ μ.sig.outCells m' args v = outs.map cells ∧
          if μ.sig.status then ∃ n, n < 2 ^ 64 ∧ v = .int n else v = .unset) ∨ v = .int 0 ∧ μ.fails ins ∧ μ.sig.Spared args m m') ∧
        m'.size = m.size ∧ (∀ b, form m' b = form m b) ∧
        ∀ b o, m'.cell b o = m.cell b o ∨ μ.sig.Writes args b o ∧ plainCell (m'.cell b o)

/-- As `Steady`, but the trace may also depend on the areas of the signature, including those reached through stored pointers. -/
def Touching (P : Program) (X : Outside) (Λ : Leak) (name : String) (μ : Meaning) : Prop := ∃ shown, TouchingWith P X Λ name μ shown

/-- The same in each world, with one trace function. -/
def Touchingly {ι : Type} (P : Program) (X : ι → Outside) (Λ : ι → Leak) (name : String) (μ : ι → Meaning) : Prop :=
  ∃ shown, ∀ w, TouchingWith P (X w) (Λ w) name (μ w) shown

theorem Touchingly.of {ι : Type} {P X Λ name} {μ : ι → Meaning} (h : Steadily P X Λ name μ) : Touchingly P X Λ name μ :=
  let ⟨s, h⟩ := h
  ⟨fun n a x _ => s n a x, fun w m args ins a b c d e => let ⟨v, m', _, ev, t, r⟩ := h w m args ins a b c d e; ⟨v, m', by cases t; exact ev, r⟩⟩

theorem Touching.of {P X Λ name μ} (h : Steady P X Λ name μ) : Touching P X Λ name μ :=
  let ⟨s, h⟩ := h
  ⟨fun n a x _ => s n a x, fun m args ins a b c d e => let ⟨v, m', _, ev, t, r⟩ := h m args ins a b c d e; ⟨v, m', by cases t; exact ev, r⟩⟩

end PQ.Port
