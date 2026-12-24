import Common.KeyOnly.ReadsOn.Statement
import Fips204.ReadsOn.Proof.More
noncomputable section
namespace Common.KeyOnly.ReadsOn
open Classical Common.Hop _root_.ReadsOn

section
variable {Q Z α β σ κ : Type} {R : Q → Type} {V : Z → Type}
/-- A host may carry a constant in its state. -/
theorem serve_const (h : κ → (x : Q) → σ → Prog Z V (R x × σ)) (c : κ) (p : Prog Q R α) (s : σ) :
    p.serve (fun x (u : κ × σ) => (fun r => (r.1, u.1, r.2)) <$> h u.1 x u.2) (c, s) = (fun r => (r.1, c, r.2)) <$> p.serve (h c) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun x => ih x s)
  | ask x k ih =>
    refine (Law.map_bind ..).trans (Eq.trans ?_ (Law.bind_assoc ..).symm)
    exact congrArg _ (funext fun r => ih r.1 r.2)
theorem lazy_decide (ν : (z : Z) → PMF (V z)) (p : Prog Z V Prop) (T) : lazy ν ((fun a : Prop => decide a) <$> p) T true = lazy ν p T True := by
  rw [lazy_map, PMF.map_apply, tsum_eq_single True fun a h => by simp [show ¬ a from fun x => h (eq_true x)]]
  simp
/-- A loop of single calls. -/
theorem calls_list {c : Z → Bool} {f : α → Prog Z V β} (h : ∀ a, Law.Calls c (f a) 1) (l : List α) : Law.Calls c (l.mapM f) l.length := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    rw [List.mapM_cons]
    exact calls_le (h a) (fun _ => calls_add (m := 0) ih fun _ => trivial) (by simp; omega)
end

theorem calls_answer (C : Caps) {S : Type} (pk) (y : Ask S) (l) : Law.Calls (fun _ => true) (answer C pk y l) (C.m + 2) := by
  rcases y with ct | ⟨msg, p⟩
  · exact ⟨Nat.le_add_left .., fun _ => trivial⟩
  · rw [answer]
    split
    · rename_i h
      refine calls_le (Prog.Calls.digest (k := 1) .call_one pk msg).law (m := C.m) (fun mu z hz => Law.calls_map.2 ?_) (by omega)
      exact Law.calls_mono (calls_list (fun _ => Law.calls_map.2 (calls_one _)) _) (h.2.1 z hz).2
    · trivial
theorem step : Step := by
  intro F C A v N w light sends b
  have e : (parts F C).chance (fun _ => A) = Pr (game F C A) := by
    rw [parts, chance_on, Pr, Ladder.law_eq_lazy, ← lazy_decide]
    congr 3
    simp only [Hop.play, game, _root_.map_bind, bind_map_left, serve_const (host F C), bind_pure_comp, Functor.map_map]
    congr!
  refine ⟨e, e ▸ within_on alone (fun x hx => ?_) (fun _ _ => trivial) (fun x s hx => ?_)
    (fun o s => Law.calls_map.2 ((Prog.Calls.accepts (k := 1) .call_one 55 _ _ _).mono (by omega)).law) b sends⟩
  · cases x with
    | inl y => exact ⟨y, id, fun _ => rfl⟩
    | inr c => cases hx
  · cases x with
    | inl y => exact absurd rfl hx
    | inr c =>
      have := calls_serve' (o := fun _ => true) (k := C.m + 2) (w := 0) (fun y l => calls_answer C s.1.pub.pk y l) (light.step s.1 c s.2.1).law
        (Prog.Calls.none _ 0).law s.2.2 (t := 0) (f := .ret) fun _ => trivial
      exact Law.calls_map.2 (Law.calls_map.2 (Law.calls_mono (Law.calls_map.1 this) (by omega)))
theorem lead_of (h : ToLattices) : Lead := fun F C χ good stages κ y e A v N w a₁ a₂ a₃ a₄ a₅ light sends b a₆ a₇ a₈ =>
  (step F C A v N w light sends b).2.mono (add_le_add ((Real.sq_sqrt ENNReal.toReal_nonneg).ge.trans
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) (h F C χ good stages κ y e A v N w a₁ a₂ a₃ a₄ a₅ light sends b a₆ a₇ a₈) 2)) le_rfl)
end Common.KeyOnly.ReadsOn
