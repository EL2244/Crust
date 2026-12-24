import Common.Regularity.Proof.Ring
import Common.Tools.GaussMeasure
import Common.Tools.Prog
import Common.Tools.RingSlots
import Rime.Counted.Proof.Library.Comp
import Rime.Proof.Oracle.Lifted.Base
import Shared.Circuit.Base1
import Shared.Shell.Base
import Shared.Shell.Base.Via
noncomputable section
set_option linter.unusedVariables false
namespace Cost
open Classical Shared.Games Shared.GamesRime Common Cost.Val
open Cost.Data (code)
open scoped ENNReal
variable {I Q α β I' Q' α' Z : Type} {R : Q → Type} {R' : Q' → Type} {δ : ℝ≥0∞} {E : Library} {M : Reduction}
  {o o' : Q → Bool} {L : Layer I R α I' R' α'} {U : Port Q R} {J : Port (Q' ⊕ L.Z) (Two R' L.V)} {S : ℕ → Rep L.σ}
  {rI : Rep I} {rα : Rep α} {rI' : Rep I'} {rα' : Rep α'} {start : ℕ} {out : α → ℕ} {next : α' → ℕ} {mark : Code} {m : ℕ}

theorem Cert.fewer (C : Cert E δ M o L U J S rI rα rI' rα' start out next) (sub : ∀ x, o' x → o x)
    (hm : ∀ x v, U.call x (.inl v) → ∃ j ≤ m, run E mark v = pure (code (o x), j)) :
    Cert E δ { M with host := handler M mark } o' L { U with fee := fun x => U.fee x + m + 6 } J S rI rα rI' rα' start out next where
  first := C.first
  ans x v s t k hx hc hS := (C.ans x v s t k (sub x hx) hc hS).mono fun y z g h => ⟨h.1, h.2.1, by have := h.2.2; simp only; omega⟩
  host x v s t k _ hc hS := by
    obtain ⟨j, hj, h4⟩ := hm x v hc
    simp only [handler, run]
    change Sim _ _ _ _ (Prog.bind (Prog.bind (run E mark v) _) _)
    rw [h4]
    change Sim _ _ _ _ (Prog.bind (if code (o x) = num 0 then _ else _) _)
    cases hx : o x
    · rw [if_pos (show code false = num 0 from rfl)]
      refine (C.host x v s t k (by simp [hx]) hc hS).right _ ?_
      rintro y z g ⟨h5, k', h6, h7⟩
      exact ⟨h5, k', h6, by simp only; omega⟩
    · rw [if_neg (by simp [code])]
      refine ((Sim.port (J₂ := J) zero_le (fun _ _ h => ⟨h, rfl, fun _ _ => id⟩) (C.ans x v s t k hx hc hS)).right' _).right _ ?_
      rintro y _ g ⟨z, ⟨h5, h6, h7⟩, rfl⟩
      exact ⟨h5, k, h6 ▸ hS, by simp only; omega⟩
  last := C.last
theorem Cert.more (C : Cert E δ M o L U J S rI rα rI' rα' start out next) {fee : Q → ℕ} {start' : ℕ} {out' : α → ℕ}
    (h : ∀ x, U.fee x ≤ fee x) (h' : start ≤ start') (h'' : ∀ a, out a ≤ out' a) :
    Cert E δ M o L { U with fee := fee } J S rI rα rI' rα' start' out' next where
  first i w hw := (C.first i w hw).mono fun y z g ⟨a, k, b, c⟩ => ⟨a, k, b, by omega⟩
  ans x v s t k hx hc hS := (C.ans x v s t k hx hc hS).mono fun y z g ⟨a, b, c⟩ => ⟨a, b, c.trans (h x)⟩
  host x v s t k hx hc hS := (C.host x v s t k hx hc hS).mono fun y z g ⟨a, k', b, c⟩ =>
    ⟨a, k', b, by have := h x; simp only; omega⟩
  last a w s t k hw hS := (C.last a w s t k hw hS).mono fun b z g ⟨c, d⟩ => ⟨c, by have := h'' a; omega⟩
theorem Cert.at {J' : Port (Q' ⊕ L.Z) (Two R' L.V)} (C : Cert E δ M o L U J S rI rα rI' rα' start out next) (h : J = J') :
    Cert E δ M o L U J' S rI rα rI' rα' start out next := h ▸ C
theorem Sim.at {γ : Type} {U' : Port Q R} {P : α → γ → ℕ → Prop} {q m} (h : U = U') (H : Sim δ U P q m) : Sim δ U' P q m := h ▸ H

end Cost
