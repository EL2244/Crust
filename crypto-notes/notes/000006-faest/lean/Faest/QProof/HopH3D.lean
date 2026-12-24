import Faest.QProof.HopH3C
import Faest.QProof.RunK
/-! The wrappers `memo`, `pick` and `punct` in the direct semantics. -/
namespace Faest.H3
open Ctx
variable {C : Ctx} {d : Nat} {α σ X : Type} [Enum X] {rho : Prog C.WSig C.Key} {ρf : X → C.Key}

def RhoOK (rho : Prog C.WSig C.Key) (ρf : X → C.Key) : Prop :=
  ∀ {d : Nat} {α : Type} (Φ : QProg C.WSig C.P.M d α → Rat), (∀ n k, Φ (.unif n k) = avg fun i => Φ (k i)) →
    ∀ f, Φ ((QProg.ofProg rho).bind f) = avg fun x => Φ (f (ρf x))
theorem rho_bits : RhoOK (C := C) (Prog.bits C.P.lam) fun y : C.Key => y := fun Φ h f => by
  rw [← Prog.expect_bits, Prog.bits, Prog.bits, Prog.expect_unif]; exact h _ _
theorem rho_zero : RhoOK (C := C) (.pure 0) fun _ : Unit => 0 := fun _ _ _ => (avg_const _).symm

def memoS (rho : Prog C.WSig C.Key) (B : QProg C.WSig C.P.M d α) (m : Mem C) : QProg C.WSig C.P.M d α :=
  (B.simulate (C.memoOracles rho) (fun _ _ => none) m).bind fun r => .pure r.1

theorem memoS_sign (msg) (k : C.WSig.R (.sign msg) → QProg C.WSig C.P.M d α) (m) :
    memoS rho (.query (.sign msg) k) m = (QProg.ofProg rho).bind fun ρ => match m.lookup (msg, ρ) with
      | some o => memoS rho (k o) m
      | none => .query (.sign msg) fun o => memoS rho (k o) (((msg, ρ), o) :: m) := by
  simp only [memoS, QProg.simulate, memoOracles, QProg.ofProg_bind, QProg.bind_assoc]
  congr 1; funext ρ
  cases m.lookup (msg, ρ) <;> rfl

variable {H : Fn C.P.M} {sg : Sg σ}

theorem V_memoS (hr : RhoOK rho ρf) (K : α → σ → QState d → Rat) (B : QProg C.WSig C.P.M d α) (m s ψ) :
    V H sg (memoS rho B m) s ψ K = V H (sgM ρf sg) B (s, m) ψ fun a s => K a s.1 := by
  induction B generalizing m s ψ with
  | pure a => rfl
  | unif n k ih => exact avg_congr fun i => ih i m s ψ
  | query q k ih =>
    cases q with
    | ro x => exact ih _ m s ψ
    | sign msg =>
      rw [memoS_sign, hr (fun p => V H sg p s ψ K) fun _ _ => rfl]
      refine avg_congr fun x => ?_
      dsimp only
      cases m.lookup (msg, ρf x) with
      | some o => exact ih o m s ψ
      | none => simp only [V, ans, ih]
  | gate U _ k ih => exact ih m s _
  | measure b k ih => simp only [V, ← ih]; rfl
  | qquery x put hk k ih => exact ih m s _

theorem V_punctS (hr : RhoOK rho ρf) (sel) (K : Option α → σ → QState d → Rat) (B : QProg C.WSig C.P.M d α) (m s ψ) :
    V H sg (C.punct sel (memoS rho B m)) s ψ K = V H (sgM ρf sg) (C.punct sel B) (s, m) ψ fun a s => K a s.1 := by
  induction B generalizing m s ψ with
  | pure a => rfl
  | unif n k ih => exact avg_congr fun i => ih i m s ψ
  | query q k ih =>
    cases q with
    | ro x =>
      show V H sg (C.punct sel (.query (.ro x) fun r => memoS rho (k r) m)) s ψ K = _
      simp only [punct]; split
      · rfl
      · exact ih _ m s ψ
    | sign msg =>
      rw [memoS_sign, hr (fun p => V H sg (C.punct sel p) s ψ K) fun _ _ => rfl]
      refine avg_congr fun x => ?_
      dsimp only
      cases m.lookup (msg, ρf x) with
      | some o => exact ih o m s ψ
      | none => simp only [punct, V, ans, ih]
  | gate U _ k ih => exact ih m s _
  | measure b k ih => simp only [punct, V, ← ih]; rfl
  | qquery x put hk k ih =>
    show V H sg (C.punct sel (.qquery x put hk (memoS rho k m))) s ψ K = _
    simp only [punct, V, ite_true, Bool.false_eq_true, ite_false, ih]

theorem V_pickS (hr : RhoOK rho ρf) (sel) (K : Bool → σ → QState d → Rat) (B : QProg C.WSig C.P.M d α) (i m s ψ) :
    V H sg (C.pick sel (memoS rho B m) i) s ψ K = V H (sgM ρf sg) (C.pick sel B i) (s, m) ψ fun a s => K a s.1 := by
  induction B generalizing i m s ψ with
  | pure a => rfl
  | unif n k ih => exact avg_congr fun j => ih j i m s ψ
  | query q k ih =>
    cases q with
    | ro x =>
      show V H sg (C.pick sel (.query (.ro x) fun r => memoS rho (k r) m) i) s ψ K = _
      simp only [pick]; split
      · split
        · rfl
        · exact ih _ _ m s ψ
      · exact ih _ _ m s ψ
    | sign msg =>
      rw [memoS_sign, hr (fun p => V H sg (C.pick sel p i) s ψ K) fun _ _ => rfl]
      refine avg_congr fun x => ?_
      dsimp only
      cases m.lookup (msg, ρf x) with
      | some o => exact ih o i m s ψ
      | none => simp only [pick, V, ans, ih]
  | gate U _ k ih => exact ih i m s _
  | measure b k ih => simp only [pick, V, ← ih]; rfl
  | qquery x put hk k ih =>
    show V H sg (C.pick sel (.qquery x put hk (memoS rho k m)) i) s ψ K = _
    simp only [pick]; split
    · split
      · rfl
      · exact ih _ m s _
    · exact ih _ m s _

theorem V_memo (hr : RhoOK rho ρf) (K : α → σ → QState d → Rat) (B : QProg C.WSig C.P.M d α) (s ψ) :
    V H sg (C.memo rho B) s ψ K = V H (sgM ρf sg) B (s, []) ψ fun a s => K a s.1 := V_memoS hr K B [] s ψ
theorem V_memo_punct (hr : RhoOK rho ρf) (sel) (K : Option α → σ → QState d → Rat) (B : QProg C.WSig C.P.M d α) (s ψ) :
    V H sg (C.punct sel (C.memo rho B)) s ψ K = V H (sgM ρf sg) (C.punct sel B) (s, []) ψ fun a s => K a s.1 :=
  V_punctS hr sel K B [] s ψ
theorem V_memo_pick (hr : RhoOK rho ρf) (sel) (K : Bool → σ → QState d → Rat) (B : QProg C.WSig C.P.M d α) (i s ψ) :
    V H sg (C.pick sel (C.memo rho B) i) s ψ K = V H (sgM ρf sg) (C.pick sel B i) (s, []) ψ fun a s => K a s.1 :=
  V_pickS hr sel K B i [] s ψ

end Faest.H3
