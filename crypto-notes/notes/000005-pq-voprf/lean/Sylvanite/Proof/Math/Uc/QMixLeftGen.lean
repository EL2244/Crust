import Sylvanite.Proof.Math.Uc.QMixGlue
import Sylvanite.Proof.Math.Uc.QMixBooks
/-! From the wrapper with dummy sessions to world 1, for any engine that does what the outside world does. -/
namespace Sylvanite.Final.Uc.Left
open Quantum Model Swap Mix Wrap
variable {Q O Leak α β Q' C N σ : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {S : Scheme Q R Leak} {M : Reg Q} {R' : Q' → Type} {RC : C → Type} [DecidableEq Q'] [∀ q, Fintype (R' q)]
  [∀ q, Nonempty (R' q)] [∀ c, Nonempty (RC c)] [Fintype O] [Nonempty O] (K : Kit S O) (v : Bool)
  (one : ∀ x : ((Q ⊕ Q') ⊕ C) ⊕ N, σ → Comp (Q ⊕ Q') (RT R R') (ROut (RE R R' RC) N O x × σ))

attribute [local instance] sumFin sumNe in
theorem left_of {Y₀} {Y : (∀ q, R' q) → Simulator (qrom R M) (W₁ K) Leak} (hY : Bakes K v Y₀ Y)
    {D : Dummy S} {fgn M'} {V : Engine M (WE (R' := R') (RC := RC) (N := N) K M') Leak} {out} (s₀ : σ)
    (hB : ∀ F H ω, ∃ Φ Ok Valid, Backend D fgn V v out (outside K v (Y H) ω) F (worldAt K one M' F H ω) Φ Ok Valid ∧
      Φ none [] ((Y H).init, {}) (V.init, {}) (M'.init, s₀))
    (u lim) (Z : Env (qrom R M) (No Q) Leak α) (j : List (Ask S) → Comp Q R β) (E : α → Prop) (B : β → Prop) :
    Pr (ideal S Y₀ v ⊤ (judged lim (D.inside fgn) u Z j)) (fun o => (E o.1.1 ∧ o.1.2 = false) ∨ B o.2) ≤
      Pr (wOneP one s₀ (toProg (M' := M') (bytes := K.bytes) (blank := Classical.arbitrary O) (midJ D V v out u lim Z j)))
        fun o => (E o.1.1 ∧ ¬ o.1.2.flags.early) ∨ B o.2 ∨ o.1.2.flags.bind := by
    refine le_of_le_of_eq (glue K v one hY (D.inside fgn) u lim Z j (midJ D V v out u lim Z j) s₀ (E := fun o => (E o.1.1 ∧ o.1.2 = false) ∨ B o.2)
      (E' := fun o => (E o.1.1 ∧ ¬ o.1.2.flags.early) ∨ B o.2 ∨ o.1.2.flags.bind) fun F H ω => ?_) (by congr!)
    obtain ⟨Φ, Ok, Valid, b, h₀⟩ := hB F H ω
    refine ((books b u lim Z j h₀).pr_le ?_).trans_eq (add_zero _)
    rintro a b (h | ⟨h₁, h₂, h₃⟩) e
    · exact .inr (.inr h)
    · exact e.imp (fun e => ⟨h₁ ▸ e.1, fun n => by simpa [e.2] using h₃.2 n⟩) fun e => .inl (h₂ ▸ e)

end Sylvanite.Final.Uc.Left
