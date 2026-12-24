import Faest.QProof.TreeMuQCl
import Faest.QProof.QAtMost
/-! For a fixed hash function, a quantum program with a classical interface acts as an unbounded classical one. -/
namespace Faest.Quantum.Lift
open Prog hiding pure bind
variable {S S' : Sig} {m d : Nat} {α β τ : Type}

theorem sum_step (j N : Nat) (x y : Rat) :
    sumFin N (fun i => if i.val < j then x else y) = (min j N : Nat) * (x - y) + N * y := by
  induction N with
  | zero => simp [sumFin]
  | succ N ih =>
    simp only [sumFin, Fin.val_castSucc, Fin.val_last, ih]
    clear ih
    split
    · rw [show min j (N + 1) = min j N + 1 by omega, Rat.natCast_add, Rat.natCast_add]
      generalize ((min j N : Nat) : Rat) = u; grind
    · rw [show min j (N + 1) = min j N by omega, Rat.natCast_add]
      generalize ((min j N : Nat) : Rat) = u; grind

/-- A die splits the weight `b` into `a` and the rest. -/
theorem die {a b : Rat} (h0 : 0 ≤ a) (h1 : a ≤ b) : ∃ n j : Nat, ∀ x y : Rat,
    b * avg (fun i : Fin (n + 1) => if i.val < j then x else y) = a * x + (b - a) * y := by
  by_cases hb : b = 0
  · exact ⟨0, 0, fun x y => by rw [show a = 0 by grind, hb]; grind⟩
  have pos : 0 < b := by grind
  obtain ⟨r, rfl⟩ : ∃ r, a = r * b := ⟨a / b, (Rat.div_mul_cancel hb).symm⟩
  have r0 : 0 ≤ r := Rat.le_of_mul_le_mul_right (by rwa [Rat.zero_mul]) pos
  have r1 : r ≤ 1 := Rat.le_of_mul_le_mul_right (by rwa [Rat.one_mul]) pos
  obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.2 r0)
  obtain ⟨n, hn⟩ : ∃ n, r.den = n + 1 := ⟨r.den - 1, by have := r.den_pos; omega⟩
  have np : (0 : Rat) < (n + 1 : Nat) := Rat.natCast_pos.2 (by omega)
  have e : r * (n + 1 : Nat) = j := by
    have := Rat.mkRat_self r
    rw [Rat.mkRat_eq_div, hj, hn] at this
    rw [← this]; exact Rat.div_mul_cancel (Rat.ne_of_gt np)
  have le : j ≤ n + 1 := Rat.natCast_le_natCast.1 (by
    have := Rat.mul_le_mul_of_nonneg_right r1 (Rat.le_of_lt np); rwa [e, Rat.one_mul] at this)
  refine ⟨n, j, fun x y => ?_⟩
  have := expect_unif n (fun i => Prog.pure (if i.val < j then x else y)) id
  simp only [Prog.expect, id] at this
  rw [← this, sum_step, Nat.min_eq_left le, ← e]
  generalize ((n + 1 : Nat) : Rat) = N at np
  rw [show r * N * (x - y) + N * y = (r * (x - y) + y) * N by clear this; grind, Rat.mul_div_cancel (Rat.ne_of_gt np)]
  clear this; grind

/-- From the state `ψ`, `p` acts as `P` against every handler, for payoffs that vanish on the `dead` outputs. -/
def Acts (H : Fn m) (dead : α → Prop) (ψ : QState d) (p : QProg S m d α) (P : Prog S α) : Prop :=
  ∀ (σ : Type) (h : Handler S (RO m) σ) (s : σ) (F : α × σ → Rat), (∀ r, dead r.1 → F r = 0) →
    (p.simulate h (fun _ _ => none) s).runK H ψ (fun r χ => F r * qnorm χ) = qnorm ψ * (P.simulate h s).ev H F

/-- Measurements become dice, and lost weight becomes the output `z`. -/
theorem dequantise (H : Fn m) {dead : α → Prop} {z : α} (hz : dead z) (p : QProg S m d α) (ψ : QState d) :
    ∃ P : Prog S α, Acts H dead ψ p P ∧ ∀ c c' n, p.AtMost c c' n → P.AtMost c n := by
  have br : ∀ {σ} (h : Handler S (RO m) σ) s F n j (P P' : Prog S α),
      ((Prog.unif n fun i => if i.val < j then P else P').simulate h s).ev H F =
        avg fun i : Fin (n + 1) => if i.val < j then (P.simulate h s).ev H F else (P'.simulate h s).ev H F :=
    fun h s F n j P P' => avg_congr fun i => by dsimp only; split <;> rfl
  induction p generalizing ψ with
  | pure a => exact ⟨.pure a, fun _ _ _ _ _ => Rat.mul_comm _ _, fun _ _ _ _ => trivial⟩
  | unif n k ih =>
    obtain ⟨P, hP⟩ := Classical.axiomOfChoice fun i => ih i ψ
    refine ⟨.unif n P, fun σ h s F hF => ?_, fun c c' n h i => (hP i).2 c c' n (h i)⟩
    exact (avg_congr fun i => (hP i).1 σ h s F hF).trans (avg_mul_left _ _)
  | query q k ih =>
    obtain ⟨P, hP⟩ := Classical.axiomOfChoice fun r => ih r ψ
    refine ⟨.query q P, fun σ h s F hF => ?_, fun c c' n h => ?_⟩
    · rw [runK_sim_query, simulate_query, ev_bind, ← ev_mul_left]
      exact congrArg _ (funext fun r => (hP r.1).1 σ h r.2 F hF)
    · obtain ⟨a, b⟩ := QProg.atMost_query.1 h
      exact Prog.atMost_query.2 ⟨a, fun r => (hP r).2 c c' _ (b r)⟩
  | gate U hU k ih =>
    obtain ⟨P, h1, h2⟩ := ih (applyGate U ψ)
    obtain ⟨n, j, e⟩ := die (qnorm_nonneg _) (hU ψ)
    refine ⟨.unif n fun i => if i.val < j then P else .pure z, fun σ h s F hF => ?_, fun c c' n h i => ?_⟩
    · rw [br, e, runK_sim_gate, h1 σ h s F hF, simulate_pure, ev_pure, hF _ hz, Rat.mul_zero, Rat.add_zero]
    · dsimp only; split
      · exact h2 c c' n h
      · trivial
  | measure b k ih =>
    obtain ⟨P, hP⟩ := Classical.axiomOfChoice fun r => ih r (cut b r ψ)
    have w : qnorm (cut b true ψ) ≤ qnorm ψ ∧ qnorm ψ - qnorm (cut b true ψ) = qnorm (cut b false ψ) := by
      have := qnorm_cut b ψ; have := qnorm_nonneg (cut b false ψ); clear ih hP br; grind
    obtain ⟨n, j, e⟩ := die (qnorm_nonneg _) w.1
    refine ⟨.unif n fun i => if i.val < j then P true else P false, fun σ h s F hF => ?_, fun c c' n h i => ?_⟩
    · rw [br, e, w.2, runK_sim_measure, (hP _).1 σ h s F hF, (hP _).1 σ h s F hF]
    · dsimp only; split <;> exact (hP _).2 c c' n (h _)
  | qquery x put hk k ih =>
    obtain ⟨P, h1, h2⟩ := ih fun w => ψ (put (H (x w)) w)
    refine ⟨P, fun σ h s F hF => ?_, fun c c' n h => (h2 c c' _ (QProg.atMost_qquery.1 h).2).mono (by split <;> omega)⟩
    rw [← qnorm_put hk H ψ]; exact h1 σ h s F hF

variable {H : Fn m} {dead : α → Prop} {ψ : QState d} {p : QProg S m d α} {P : Prog S α}

theorem Acts.simulate (a : Acts H dead ψ p P) (g : Handler S S' τ) (t : τ) :
    Acts H (dead ·.1) ψ (p.simulate g (fun _ _ => none) t) (P.simulate g t) := fun σ h s F hF => by
  rw [qsim_sim, simulate_simulate, runK_bind, ev_bind]
  exact a _ (comp g h) (t, s) (fun r => F ((r.1, r.2.1), r.2.2)) fun r e => hF _ e

theorem Acts.map (a : Acts H dead ψ p P) (f : α → β) {dead' : β → Prop} (hf : ∀ x, dead x → dead' (f x)) :
    Acts H dead' ψ (p.bind fun x => .pure (f x)) (P.bind fun x => .pure (f x)) := fun σ h s F hF => by
  rw [QProg.simulate_bind, simulate_bind, runK_bind, ev_bind]
  exact a σ h s (fun r => F (f r.1, r.2)) fun r e => hF _ (hf _ e)

theorem Acts.after (X : Prog S β) {p : β → QProg S m d α} {P : β → Prog S α} (a : ∀ x, Acts H dead ψ (p x) (P x)) :
    Acts H dead ψ ((QProg.ofProg X).bind p) (X.bind P) := fun σ h s F hF => by
  rw [QProg.simulate_bind, QProg.simulate_ofProg, simulate_bind, runK_ofProg_bind, ev_bind, ← ev_mul_left]
  exact congrArg _ (funext fun r => a r.1 σ h r.2 F hF)

/-! ### Counting -/

/-- A bound that a handler keeps for classical programs, it keeps for quantum ones. -/
theorem count_sim {c : S.Q → Bool} {c₂ : S'.Q → Bool} {c'} {g : Handler S S' τ}
    (hg : ∀ {γ : Type} {n} {P : Prog S γ}, P.AtMost c n → ∀ t, (P.simulate g t).AtMost c₂ n) {n}
    (h : p.AtMost c c' n) (t) : (p.simulate g (fun _ _ => none) t).AtMost c₂ c' n :=
  QProg.atMost_simulate (c := 0) (n₂ := 0) (fun q t => by
    have := hg (atMost_ask (p := c) q) t; rwa [simulate_ask] at this) h (QProg.atMost_false p 0) t

theorem count_union {c₁ c₂ c : S.Q → Bool} {c'} {n₁ n₂} (h₁ : p.AtMost c₁ c' n₁) (h₂ : p.AtMost c₂ (fun _ => false) n₂)
    (hc : ∀ q, c q = true → c₁ q = true ∨ c₂ q = true) : p.AtMost c c' (n₁ + n₂) := by
  induction p generalizing n₁ n₂ with
  | pure a => trivial
  | unif j k ih => exact fun i => ih i (h₁ i) (h₂ i)
  | gate U h k ih => exact ih h₁ h₂
  | measure b k ih => exact fun r => ih r (h₁ r) (h₂ r)
  | query q k ih =>
    obtain ⟨a₁, b₁⟩ := QProg.atMost_query.1 h₁
    obtain ⟨a₂, b₂⟩ := QProg.atMost_query.1 h₂
    have := hc q
    exact QProg.atMost_query.2 ⟨by clear ih b₁ b₂; grind, fun r => (ih r (b₁ r) (b₂ r)).mono (by clear ih b₁ b₂; grind)⟩
  | qquery x put hk k ih =>
    obtain ⟨a₁, b₁⟩ := QProg.atMost_qquery.1 h₁
    obtain ⟨-, b₂⟩ := QProg.atMost_qquery.1 h₂
    exact QProg.atMost_qquery.2 ⟨by clear ih b₁ b₂; grind, (ih b₁ b₂).mono (by clear ih b₁ b₂; grind)⟩

theorem count_mono {c₁ c : S.Q → Bool} {c' n} (h : p.AtMost c₁ c' n) (hc : ∀ q, c q = true → c₁ q = true) : p.AtMost c c' n :=
  count_union h (QProg.atMost_false p 0) fun q e => .inl (hc q e)

end Faest.Quantum.Lift
