import Sylvanite.Spec.Math.Quantum.PrfOuter
/-! A simulator on strings from one for slim adversaries that also answers typed queries. -/
namespace Sylvanite.Final
open Quantum Bridge
open Sylvanite.Comp hiding pure

section
variable {Q Q₁ : Type} (R : Q → Type) (R₁ : Q₁ → Type)

/-- Strings are the left part of a sum; there is no side table. -/
def strLocal : Local R (SumR R R₁) (fun _ : Empty => Unit) where
  Φ H _ b := H (.inl b)
  link b := ask (Q := (Q ⊕ Q₁) ⊕ Empty) (R := SumR (SumR R R₁) fun _ => Unit) (.inl (.inl b))
  link_eval _ _ _ := eval_ask ..
  link_cost _ := Cost.ask _
  src b := some (.inl b)
  side _ := ∅
  dep _ _ _ _ _ h _ := h _ rfl

variable {R R₁} [DecidableEq (Q ⊕ Q₁)] [∀ q, Nonempty (R₁ q)] {M : Reg Q}

/-- A query over the sum, on a register that holds strings only, as a query on strings. -/
noncomputable def _root_.Sylvanite.Quantum.Query.down
    (q : Query (SumR R R₁) ((strLocal R R₁).reg M)) : Query R M where
  at' w := (q.at' w).bind Sum.getLeft?
  σ O := q.σ (joinH O fun _ => Classical.arbitrary _)
  dom w b h := by
    obtain ⟨c, e, e'⟩ := Option.bind_eq_some_iff.1 h
    obtain rfl := Sum.getLeft?_eq_some_iff.1 e'
    simpa [strLocal] using q.dom w _ e
  reads O O' w h := q.reads _ _ w fun c e => by
    rcases c with b | _
    exacts [h b (by simp [e]), rfl]
  keeps O w := by rw [q.keeps]

omit [∀ q, Nonempty (R₁ q)] in
/-- The simulator, asked for strings only. -/
def QSim.onStr {Q' Leak : Type} {R' : Q' → Type}
    (X : QSim (SumR R R₁) R' ((strLocal R R₁).reg M) Leak) : QSim R R' M Leak :=
  { X with
    query := fun q => X.query ((strLocal R R₁).query q fun _ => ())
    call := fun
      | .inl b => X.call (.inl (.inl b))
      | .inr q => X.call (.inr q)
    query_local := fun _ _ K h => X.query_local _ _ K
      ⟨fun _ => h.1 _, fun v w e => congrArg (Option.bind · _) (h.2 v w e)⟩
    call_local := fun
      | .inl _, _, K => X.call_local _ _ K
      | .inr _, _, K => X.call_local _ _ K }
end

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (T : Setting C N) {M : Reg Bytes}

variable (C N) in
/-- The register, over strings and typed queries. -/
noncomputable abbrev regS (M : Reg Bytes) : Reg (TQ C N) :=
  (strLocal (RB Bytes Block) (C.seeding N).R).reg M

/-- The simulator for all adversaries with at most `u` keys. -/
noncomputable def Setting.thinOuter {Q' : Type} {R' : Q' → Type} (u : ℕ)
    (X₀ : QSim (TR C N) R' (regS C N M) ℕ) : QSim (RB Bytes Block) R' M ℕ :=
  (T.sch.extend T.lst T.sim (echo T.W T.Good) u X₀).onStr

end Sylvanite.Final
