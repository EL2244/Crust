import Shamir.Spec.QuantumComposition
import Rep3.EndToEnd.QuantumActs
/-! A search that stops at its first success loses no weight to a later abort. -/
namespace Faest.Shamir.E2E.QStop
open Prog hiding pure bind
open Faest.Quantum Faest.Quantum.Lift
variable {S S' : Sig} {m d : Nat} {α β γ δ σ τ : Type} (H : Fn m) (h : Handler S' (RO m) σ) (found : σ → Option β)

def Le (ψ : QState d) (x : QProg S' m d γ) (X : Prog S' δ) : Prop := ∀ s, found s = none →
  qnorm ψ * (X.simulate h s).ev H (fun r => ind ((found r.2).isSome = true)) ≤
    (untilFound h found x s).runK H ψ fun o χ => ind (o.isSome = true) * qnorm χ

variable {H h found} {ψ : QState d}

theorem rhs_nonneg (x : QProg S' m d γ) (s ψ) : 0 ≤ (untilFound h found x s).runK H ψ fun o χ => ind (o.isSome = true) * qnorm χ :=
  runK_nonneg H _ (fun _ _ => Rat.mul_nonneg (ind_nonneg _) (qnorm_nonneg _)) _

theorem le_pure (x : QProg S' m d γ) (a : δ) : Le H h found ψ x (.pure a) := fun s e => by
  rw [simulate_pure, Prog.ev_pure, ind_false (by simp [e]), Rat.mul_zero]; exact rhs_nonneg ..

theorem le_after (Y : Prog S' α) {k : α → QProg S' m d γ} {K : α → Prog S' δ} (a : ∀ c, Le H h found ψ (k c) (K c)) :
    Le H h found ψ ((QProg.ofProg Y).bind k) (Y.bind K) := by
  induction Y with
  | pure c => exact a c
  | unif n Y ih =>
    intro s e
    exact Rat.le_trans (Std.le_of_eq (avg_mul_left _ _).symm) (avg_mono fun i => ih i s e)
  | query q Y ih =>
    intro s e
    simp only [QProg.ofProg, QProg.bind, Prog.bind, untilFound, simulate_query]
    rw [runK_ofProg_bind, Prog.ev_bind, ← Prog.ev_mul_left]
    refine Prog.ev_mono H _ fun r => ?_
    split
    next f =>
      show _ ≤ ind ((found r.2).isSome = true) * qnorm ψ
      rw [ind_true f, Rat.one_mul]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (Prog.ev_le H _ fun _ => ind_le_one _) (qnorm_nonneg _)) (Std.le_of_eq (Rat.mul_one _))
    next f => exact ih r.1 r.2 (by simpa using f)

theorem until_map (x : QProg S' m d γ) (f : γ → δ) {S'' : Sig} (h : Handler S' S'' σ) (s) :
    untilFound h found (x.bind fun a => .pure (f a)) s = untilFound h found x s := by
  induction x generalizing s <;> simp only [QProg.bind, untilFound, *]

theorem Le.map {x : QProg S' m d γ} {X : Prog S' δ} (a : Le H h found ψ x X) {γ' δ'} (f : γ → γ') (g : δ → δ') :
    Le H h found ψ (x.bind fun c => .pure (f c)) (X.bind fun c => .pure (g c)) := fun s e => by
  rw [until_map, simulate_bind, Prog.ev_bind]; exact a s e

theorem lift_ofProg {S'' : Sig} (g : (q : S'.Q) → Prog S'' (S'.R q)) (P : Prog S' α) :
    (QProg.ofProg P : QProg S' m d α).lift g = .ofProg (P.lift g) := by
  induction P <;> simp only [QProg.ofProg, QProg.lift, Prog.lift, ext_ofProg_bind, *]

theorem lift_bind' {S'' : Sig} (g : (q : S'.Q) → Prog S'' (S'.R q)) (p : QProg S' m d α) (f : α → QProg S' m d γ) :
    (p.bind f).lift g = (p.lift g).bind fun a => (f a).lift g := by
  induction p <;> simp only [QProg.bind, QProg.lift, QProg.bind_assoc, *]

theorem until_lift {S₁ S₂ : Sig} (h : Handler S' S₁ σ) (g : (q : S₁.Q) → Prog S₂ (S₁.R q)) (x : QProg S' m d γ) (s) :
    (untilFound h found x s).lift g = untilFound (fun q s => (h q s).lift g) found x s := by
  induction x generalizing s with
  | query q k ih =>
    simp only [untilFound, lift_bind', lift_ofProg]
    congr 1; funext r; split
    · rfl
    · exact ih _ _
  | _ => simp only [untilFound, QProg.lift, *]

variable (H h found) (τ) in
/-- As dequantise. The classical program also finds no more than the search that stops. -/
theorem dequantise' {dead : α → Prop} {z : α} (hz : dead z) (p : QProg S m d α) (ψ : QState d) :
    ∃ P : Prog S α, Lift.Acts H dead ψ p P ∧ ∀ (g : Handler S S' τ) t, Le H h found ψ (p.against g t) (P.simulate g t) := by
  have br : ∀ {σ} (h : Handler S (RO m) σ) s F n j (P P' : Prog S α),
      ((Prog.unif n fun i => if i.val < j then P else P').simulate h s).ev H F =
        avg fun i : Fin (n + 1) => if i.val < j then (P.simulate h s).ev H F else (P'.simulate h s).ev H F :=
    fun h s F n j P P' => avg_congr fun i => by dsimp only; split <;> rfl
  have br' : ∀ (g : Handler S S' τ) t s F n j (P P' : Prog S α),
      (((Prog.unif n fun i => if i.val < j then P else P').simulate g t).simulate h s).ev H F =
        avg fun i : Fin (n + 1) => if i.val < j then ((P.simulate g t).simulate h s).ev H F else ((P'.simulate g t).simulate h s).ev H F :=
    fun g t s F n j P P' => avg_congr fun i => by dsimp only; split <;> rfl
  induction p generalizing ψ with
  | pure a => exact ⟨.pure a, fun _ _ _ _ _ => Rat.mul_comm _ _, fun _ _ => le_pure _ _⟩
  | unif n k ih =>
    obtain ⟨P, hP⟩ := Classical.axiomOfChoice fun i => ih i ψ
    refine ⟨.unif n P, fun σ h s F hF => ?_, fun g t s e => ?_⟩
    · exact (avg_congr fun i => (hP i).1 σ h s F hF).trans (avg_mul_left _ _)
    · exact Rat.le_trans (Std.le_of_eq (avg_mul_left _ _).symm) (avg_mono fun i => (hP i).2 g t s e)
  | query q k ih =>
    obtain ⟨P, hP⟩ := Classical.axiomOfChoice fun r => ih r ψ
    refine ⟨.query q P, fun σ h s F hF => ?_, fun g t => le_after (g q t) fun r => (hP r.1).2 g r.2⟩
    rw [runK_sim_query, simulate_query, Prog.ev_bind, ← Prog.ev_mul_left]
    exact congrArg _ (funext fun r => (hP r.1).1 σ h r.2 F hF)
  | gate U hU k ih =>
    obtain ⟨P, h1, h2⟩ := ih (applyGate U ψ)
    obtain ⟨n, j, e⟩ := die (qnorm_nonneg _) (hU ψ)
    refine ⟨.unif n fun i => if i.val < j then P else .pure z, fun σ h s F hF => ?_, fun g t s f => ?_⟩
    · rw [br, e, runK_sim_gate, h1 σ h s F hF, simulate_pure, Prog.ev_pure, hF _ hz, Rat.mul_zero, Rat.add_zero]
    · rw [br', e, simulate_pure, simulate_pure, Prog.ev_pure, ind_false (by simp [f]), Rat.mul_zero, Rat.add_zero]
      exact h2 g t s f
  | measure b k ih =>
    obtain ⟨P, hP⟩ := Classical.axiomOfChoice fun r => ih r (Faest.cut b r ψ)
    have w : qnorm (Faest.cut b true ψ) ≤ qnorm ψ ∧ qnorm ψ - qnorm (Faest.cut b true ψ) = qnorm (Faest.cut b false ψ) := by
      have := qnorm_cut b ψ; have := qnorm_nonneg (Faest.cut b false ψ); clear ih hP br br'; grind
    obtain ⟨n, j, e⟩ := die (qnorm_nonneg _) w.1
    refine ⟨.unif n fun i => if i.val < j then P true else P false, fun σ h s F hF => ?_, fun g t s f => ?_⟩
    · rw [br, e, w.2, runK_sim_measure, (hP _).1 σ h s F hF, (hP _).1 σ h s F hF]
    · rw [br', e, w.2]
      simp only [QProg.simulate, untilFound, QProg.runK_measure]
      exact Rat.le_trans (Rat.add_le_add_left.2 ((hP false).2 g t s f)) (Rat.add_le_add_right.2 ((hP true).2 g t s f))
  | qquery x put hk k ih =>
    obtain ⟨P, h1, h2⟩ := ih fun w => ψ (put (H (x w)) w)
    refine ⟨P, fun σ h s F hF => ?_, fun g t s f => ?_⟩
    · rw [← qnorm_put hk H ψ]; exact h1 σ h s F hF
    · rw [← qnorm_put hk H ψ]; exact h2 g t s f

end Faest.Shamir.E2E.QStop
