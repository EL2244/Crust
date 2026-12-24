import Graupel.Proof.Tamper.Late
import Graupel.Proof.SignTableRun
open Common.Hop
/-! # Runs up to the first call of a second kind

A draw that no answer before this call reads may be made at the call. -/
noncomputable section
namespace Graupel.IdealKeygen
open Classical Function Common
open Graupel.Tamper (bm)
open Graupel.Proof.Sign.Table (avg_comm)
open scoped ENNReal
variable {Q D Z Z' α β σ : Type} {R : Q → Type} {W : D → Type} {V : Z → Type} {V' : Z' → Type}

/-- The run of a program whose calls in Q get the answers ora, up to its first call in D, where Φ takes over. -/
def early (ora : (x : Q) → Prog Z V (R x)) (Φ : (d : D) → (W d → Prog (Q ⊕ D) (Two R W) α) → Prog Z V Bool) :
    Prog (Q ⊕ D) (Two R W) α → Prog Z V Bool
  | .ret _ => pure false
  | .draw p f => .draw p fun b => early ora Φ (f b)
  | .ask (.inl x) f => ora x >>= fun r => early ora Φ (f r)
  | .ask (.inr d) f => Φ d f
/-- The program in which each call in D gets the reply e. -/
def drop (e : (d : D) → W d) (p : Prog (Q ⊕ D) (Two R W) α) : Prog Q R α := p.via fun | .inl x => call x | .inr d => pure (e d)
variable {ora : (x : Q) → Prog Z V (R x)} {h : (x : Q ⊕ D) → σ → Prog Z V (Two R W x × σ)} {l : α → σ → Prog Z V Bool}
theorem serve_first {s : σ} (pre : ∀ x, h (.inl x) s = (·, s) <$> ora x) (last : ∀ a, l a s = pure false) (p) :
    (Prog.serve h p s >>= fun r => l r.1 r.2) =
      early ora (fun d f => h (.inr d) s >>= fun r => (f r.1).serve h r.2 >>= fun y => l y.1 y.2) p := by
  induction p with
  | ret a => exact last a
  | draw q f ih => exact congrArg _ (funext ih)
  | ask y f ih =>
    refine (Law.bind_assoc ..).trans ?_
    rcases y with x | d
    · exact (congrArg (· >>= _) (pre x)).trans ((bm ..).trans (bind_congr ih))
    · rfl
theorem early_via (r : (z : Z) → Prog Z' V' (V z)) (Φ) (p : Prog (Q ⊕ D) (Two R W) α) :
    (early ora Φ p).via r = early (fun x => (ora x).via r) (fun d f => (Φ d f).via r) p := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg _ (funext ih)
  | ask y f ih => rcases y with x | d; exacts [(Hop.via_bind ..).trans (bind_congr ih), rfl]
theorem early_avg (ν : (z : Z) → PMF (V z)) (μ : PMF β) {Φ : β → (d : D) → (W d → Prog (Q ⊕ D) (Two R W) α) → Prog Z V Bool} {Ψ}
    (e : ∀ d f T, avg μ (fun b => lazy ν (Φ b d f) T true) = lazy ν (Ψ d f) T true) (p : Prog (Q ⊕ D) (Two R W) α) (T) :
    avg μ (fun b => lazy ν (early ora (Φ b) p) T true) = lazy ν (early ora Ψ p) T true := by
  induction p generalizing T with
  | ret a => exact avg_const ..
  | draw q f ih =>
    refine (congrArg _ (funext fun b => bind_true ..)).trans ((avg_comm ..).trans (Eq.trans ?_ (bind_true ..).symm))
    exact congrArg _ (funext fun b => ih b T)
  | ask y f ih =>
    rcases y with x | d
    swap; · exact e ..
    have cut (Φ) : lazy ν (early ora Φ (.ask (.inl x) f)) T true =
        avg (lazyT ν (ora x) T) fun r => lazy ν (early ora Φ (f r.1)) r.2 true :=
      (congrArg (· true) (lazy_bind ..)).trans (bind_true ..)
    simp only [cut]
    exact (avg_comm ..).trans (congrArg _ (funext fun r => ih ..))
theorem early_congr (ν : (z : Z) → PMF (V z)) {Φ Ψ} (e : ∀ d f T, lazy ν (Φ d f) T true = lazy ν (Ψ d f) T true)
    (p : Prog (Q ⊕ D) (Two R W) α) (T) : lazy ν (early ora Φ p) T true = lazy ν (early ora Ψ p) T true :=
  (avg_const (.pure ()) _).symm.trans (early_avg (Φ := fun _ => Φ) ν _ (fun d f T => (avg_const ..).trans (e d f T)) p T)
end Graupel.IdealKeygen
