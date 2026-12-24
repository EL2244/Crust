import Graupel.LockHides.Witness.Runs
import Graupel.LockHides.Proof.Steps
/-! # The cap, and a quantum adversary -/
noncomputable section
namespace Graupel.Lock.Witness
open Classical Function Common Common.Hop
open scoped ENNReal

variable {σ E : Type}
section
open Quantum
variable {S : Regs} {I Q α : Type} {R : Q → Type}
theorem after_shadow (p : Prog Q R α) (ψ : S.Basis → ℂ) : (after p .ret : Tree S Q R α).shadow ψ = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem after_caps (o : Q → Bool) (ok) {p : Prog Q R α} {n : ℕ} (h : Law.Calls o p n) :
    (after p .ret : Tree S Q R α).Caps o ok 0 0 n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
abbrev oneRegister : Regs := { X := Unit, V := Unit, W := Unit, K := 1 }
theorem mass_one : Quantum.mass (S := oneRegister) (fun _ => 1) = 1 := by
  simp only [Quantum.mass, norm_one, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast (by decide)
/-- One call in a layer, and then the program p. -/
def oneLayer (x : Q) (p : Prog Q R α) : Quantum.Attacker I Q R α :=
  ⟨oneRegister, fun _ => 1, fun _ => .layer {0} (fun _ => .ask x fun _ => .ret ()) (after p .ret)⟩
theorem oneLayer_shadow (x : Q) (p : Prog Q R α) (i : I) : (oneLayer x p).shadow i = .ask x fun _ => p :=
  congrArg (Prog.ask x) (funext fun _ => after_shadow p _)
end
theorem sure {S : Setting} (fits : S.Fits) {c : ℝ} {f : Table S → ℝ≥0∞} (h : Has c f) (e : ∀ G, f G = 1) : c = 1 :=
  h.unique fits (f' := fun _ => 1) ⟨pure true, by simp [lazy_pure], fun _ => by simp [fixed_pure]⟩ e
theorem past_cap {S : Setting} (cap : S.cap = 1) (C : Rules S PMF σ E) (τ τ' : S.Attempt) (x x' : S.Data) (s : σ) :
    Hop.val C.serve (fun b _ => indB b)
      (.ask (.challenge τ x) fun w₁ => .ask (.challenge τ' x') fun w₂ => pure (w₁.isSome && w₂.isNone)) (.start, s) = 1 := by
  have full (y : Stage E) : ¬ ((Attempts.start : Attempts S E).mark τ y).Opens τ' := fun h => by
    have := h.2; rw [cap] at this; exact lt_irrefl 1 this
  refine (val_opens ⟨rfl, cap ▸ Nat.one_pos⟩ ..).trans (avg_same fun w => avg_same fun b => ?_)
  cases b with
  | none => exact (avg_pure ..).trans ((val_late (full _) ..).trans (val_ret ..))
  | some a => exact (avg_push ..).trans (avg_same fun _ => (val_late (full _) ..).trans (val_ret ..))


theorem capped : Capped := by
  unfold Capped
  intro S B
  have fits : S.Fits := ⟨met.1.countable, met.1.fresh, met.1.grid⟩
  exact ⟨fits, sure fits (has_real Moment.tables _ _) fun G => (avg_push ..).trans (avg_same fun _ => past_cap rfl ..),
    sure fits (has_ideal Moment.tables _) fun G => (avg_push ..).trans (avg_same fun _ => past_cap rfl ..)⟩
theorem layered : Layered := fun k D => by
  let c : Cell base := ⟨(first, 0), none⟩
  have s : (oneLayer (.oracle (.inr c)) (probe k D (fun _ => true) ()) :
      Quantum.Attacker Unit (Call base) (Call.Reply base) Bool).shadow =
      fun _ => .ask (.oracle (.inr c)) fun _ => probe k D (fun _ => true) () := funext (oneLayer_shadow _ _)
  have one (G : Table base) (n) : worth (secrets.map fun s => (.start, s)) (bare G (outcome base n)).serve
      (fun _ => .ask (.oracle (.inr c)) fun _ => probe k D (fun _ => true) ()) = 1 :=
    (avg_push ..).trans (avg_same fun _ => (val_ask ..).trans ((avg_push ..).trans ((avg_pure ..).trans
      ((probe_val G (bare G _) (fun _ _ => rfl) rfl ..).trans (avg_same fun _ => avg_same fun _ => avg_same fun _ => rfl)))))
  refine ⟨oneLayer (.oracle (.inr c)) (probe k D (fun _ => true) ()), c, ⟨mass_one, fun _ =>
    ⟨fun _ => ⟨rfl, one_pos, fun _ => trivial⟩, le_rfl, le_rfl, after_caps _ _ (reaches k D).2.1⟩⟩, congrFun s (), ?_, ?_⟩
  · rw [s]; exact has_one (has_real Moment.tables _ _) fun G => one G 0
  · rw [s]; exact has_one (has_ideal Moment.tables _) fun G => one G 5
theorem all : All := ⟨met, reaches, refuses, capped, layered, tells, unnamed, coarse, ternaryLaw⟩
end Graupel.Lock.Witness
namespace Graupel.Lock
theorem held : Steps ∧ Claims ∧ Witness.All :=
  ⟨steps, ⟨bound, counted, quantum, host, cost, support⟩, Witness.all⟩
end Graupel.Lock
