import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Moulin.Counted.Comp
import Moulin.Proof.Circuit.Base1
import Moulin.Proof.Oracle.Lifted.Base
import Moulin.Proof.Shell.Base
import Moulin.Proof.Shell.Base.Via
noncomputable section
set_option linter.unusedVariables false
namespace Cost
open Classical Shared.Games Shared.GamesMoulin Common Cost.Val
open Cost.Data (code)
open scoped ENNReal
variable {I Q α β I' Q' α' Z : Type} {R : Q → Type} {R' : Q' → Type} {δ : ℝ≥0∞} {E : Library} {M : Reduction}
  {o o' : Q → Bool} {L : Layer I R α I' R' α'} {U : Port Q R} {J : Port (Q' ⊕ L.Z) (Two R' L.V)} {S : ℕ → Rep L.σ}
  {rI : Rep I} {rα : Rep α} {rI' : Rep I'} {rα' : Rep α'} {start : ℕ} {out : α → ℕ} {next : α' → ℕ} {m : ℕ}

theorem Cert'.more (C : Cert' E δ M o L U J S rI rα rI' rα' start out next) {fee : Q → ℕ} {start' : ℕ} {out' : α → ℕ}
    (h : ∀ x, U.fee x ≤ fee x) (h' : start ≤ start') (h'' : ∀ a, out a ≤ out' a) :
    Cert' E δ M o L { U with fee := fee } J S rI rα rI' rα' start' out' next where
  first i w hw := (C.first i w hw).mono fun y z g ⟨a, k, b, c⟩ => ⟨a, k, b, by omega⟩
  ans x v s t k hx hc hS := (C.ans x v s t k hx hc hS).mono fun y z g ⟨a, b, c⟩ => ⟨a, b, c.trans (h x)⟩
  host x v s t k hx hc hS := (C.host x v s t k hx hc hS).mono fun y z g ⟨a, k', b, c⟩ =>
    ⟨a, k', b, by have := h x; simp only; omega⟩
  last a w s t k hw hS := (C.last a w s t k hw hS).mono fun b z g ⟨c, d⟩ => ⟨c, by have := h'' a; omega⟩
theorem Cert'.«at» {J' : Port (Q' ⊕ L.Z) (Two R' L.V)} (C : Cert' E δ M o L U J S rI rα rI' rα' start out next) (h : J = J') :
    Cert' E δ M o L U J' S rI rα rI' rα' start out next := h ▸ C
theorem Sim.at' {γ : Type} {U' : Port Q R} {P : α → γ → ℕ → Prop} {q m} (h : U = U') (H : Sim δ U P q m) : Sim δ U' P q m := h ▸ H

end Cost
