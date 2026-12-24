import Glaze.Game.Quantum.Proof.Sessions.TiedFrame
import Glaze.Game.Quantum.Proof.Sessions.TiedStays
import Glaze.Game.Quantum.Proof.Sessions.TiedSide
/-! # Two programs of one party, under the two hosts -/
noncomputable section
namespace Glaze.Game.Quantum.Sessions.Pairing
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open Sess (ruling tabled watched Runs)
variable {Γ : Setting}
variable {F : Ctx Γ} {α β α' β' : Type} {i : Party Γ.ρ} {u : LSt Γ} {v : RSt Γ}

/-- The two runs are coupled so that `P` holds unless a side stops. -/
def Ties (F : Ctx Γ) (i : Party Γ.ρ) (P : α × LSt Γ → β × RSt Γ → Prop) (p : Code Γ α) (u : LSt Γ) (p' : Code Γ β) (v : RSt Γ) : Prop :=
  Coupled (fun r r' => Stop r.2 r'.2 ∨ P r r') 1 0 (lawWith (leftOp F i) p u) (lawWith (rightOp F i) p' v)
namespace Ties
variable {P P₂ : α × LSt Γ → β × RSt Γ → Prop} {Q : α' × LSt Γ → β' × RSt Γ → Prop} {p : Code Γ α} {p' : Code Γ β}
theorem stopped (h : Stop u v) : Ties F i P p u p' v :=
  (Sess.coupled_stopped (Stop := Stop) (fun x s _ h r hr => h.imp_left fun b => bad_leftIn F (.act i x) s b r hr)
    (fun x _ t h r hr => h.imp_right fun b => stop_rightIn F (.act i x) t b r hr) p p' h).mono (fun _ _ => .inl) le_rfl le_rfl
theorem pure {a b} (h : Stop u v ∨ P (a, u) (b, v)) : Ties F i P (Pure.pure a) u (Pure.pure b) v := Coupled.pure h
theorem mono (h : Ties F i P p u p' v) (k : ∀ r r', ¬ Stop r.2 r'.2 → P r r' → P₂ r r') : Ties F i P₂ p u p' v :=
  Coupled.mono h (fun r r' e => or_iff_not_imp_left.2 fun n => k r r' n (e.resolve_left n)) le_rfl le_rfl
theorem seq {f : α → Code Γ α'} {f' : β → Code Γ β'} (h : Ties F i P p u p' v)
    (next : ∀ r r', ¬ Stop r.2 r'.2 → P r r' → Ties F i Q (f r.1) r.2 (f' r'.1) r'.2) : Ties F i Q (p >>= f) u (p' >>= f') v := by
  unfold Ties; rw [lawWith_seq, lawWith_seq]
  exact Sess.coupled_bind h fun r r' e => (Classical.em (Stop r.2 r'.2)).elim stopped fun n => next r r' n (e.resolve_left n)
/-- A part that runs on one side alone. -/
theorem left {f : α → Code Γ α'} {q' : Code Γ β'} (next : ∀ r ∈ (lawWith (leftOp F i) p u).support, ¬ r.2.2.bad → Ties F i Q (f r.1) r.2 q' v) :
    Ties F i Q (p >>= f) u q' v := by
  unfold Ties; rw [lawWith_seq]
  exact Sess.coupled_draw_left _ fun r hr => (Classical.em r.2.2.bad).elim (fun b => stopped (.inl b)) (next r hr)
theorem right {f' : β → Code Γ β'} {q : Code Γ α'}
    (next : ∀ r ∈ (lawWith (rightOp F i) p' v).support, r.2.1.2.stop = none → Ties F i Q q u (f' r.1) r.2) : Ties F i Q q u (p' >>= f') v := by
  unfold Ties; rw [lawWith_seq]
  exact Sess.coupled_draw_right _ fun r hr => (Classical.em (r.2.1.2.stop = none)).elim (next r hr) fun b => stopped (.inr b)
/-- One operation on each side. -/
theorem op {x x' : Op Γ} {P : x.Ans × LSt Γ → x'.Ans × RSt Γ → Prop}
    (h : Coupled (fun r r' => Stop r.2 r'.2 ∨ P r r') 1 0 (leftOp F i x u) (rightOp F i x' v)) : Ties F i P (op x) u (op x') v := by
  unfold Ties Game.op; rwa [lawWith_call, lawWith_call]
/-- Two loops over one range. The invariant reads the values of the passes that are done. -/
theorem each {n : ℕ} (f : Fin n → Code Γ α) (f' : Fin n → Code Γ β) (I : (Fin n → Option (α × β)) → LSt Γ → RSt Γ → Prop)
    (step : ∀ m D u v, D m = none → I D u v → Ties F i (fun r r' => I (update D m (some (r.1, r'.1))) r.2 r'.2) (f m) u (f' m) v)
    (hs : I (fun _ => none) u v) :
    Ties F i (fun (r : (Fin n → α) × _) (r' : (Fin n → β) × _) => I (fun m => some (r.1 m, r'.1 m)) r.2 r'.2) (Common.each n f) u (Common.each n f') v :=
  Sess.coupled_each f f' (fun D u v => Stop u v ∨ I D u v) (fun m D u v e h => h.elim stopped (step m D u v e)) (.inr hs)
end Ties

end Glaze.Game.Quantum.Sessions.Pairing
