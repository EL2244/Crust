import Common.Hops.Game
import Quantum.Statement.Model
/-! # Quantum attackers exist at each interface -/
noncomputable section
namespace Common.Hop.Witness
open Finset Quantum

/-- Each classical adversary with h calls of oracles is the shadow of a quantum attacker with h classical calls and no layer. -/
def Embeds : Prop := ∀ (I Q α : Type) (R : Q → Type) (o : Q → Bool) (A : I → Prog Q R α) h, (∀ i, Law.Calls o (A i) h) →
  ∃ B : Attacker I Q R α, B.Caps o 1 0 0 h ∧ B.shadow = A
/-- With one more call at a point x of an oracle, some attacker needs one slot in one layer. Its shadow calls x and then runs the adversary. -/
def Slot : Prop := ∀ (I Q α : Type) (R : Q → Type) (o : Q → Bool) (A : I → Prog Q R α) h x, o x → (∀ i, Law.Calls o (A i) h) →
  ∃ B : Attacker I Q R α, B.Caps o 1 1 1 h ∧ (∀ i, B.shadow i = .ask x fun _ => A i) ∧ (Nonempty I → ∀ d h', ¬ B.Caps o 1 0 d h') ∧
    ∀ M, Sends o A M → Sends o B.shadow M

variable {Q α : Type} {R : Q → Type} {S : Regs}
theorem shadow_after (p : Prog Q R α) (ψ : S.Basis → ℂ) : (after p .ret : Quantum.Tree S Q R α).shadow ψ = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask x k ih => exact congrArg _ (funext ih)
theorem caps_after (o : Q → Bool) (ok) {p : Prog Q R α} {n : ℕ} (h : Law.Calls o p n) : (after p .ret : Quantum.Tree S Q R α).Caps o ok 0 0 n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
abbrev cell : Regs := { X := Unit, V := Unit, W := Unit, K := 1 }
theorem mass_cell : mass (S := cell) (fun _ => 1) = 1 := by
  simp only [mass, norm_one, one_pow, sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast (by decide)
theorem embeds : Embeds := fun _ _ _ _ o A _ c =>
  ⟨⟨cell, fun _ => 1, fun i => after (A i) .ret⟩, ⟨mass_cell, fun i => caps_after o _ (c i)⟩, funext fun i => shadow_after (A i) _⟩
theorem slot : Slot := fun I Q α R o A h x hx c => by
  let B : Attacker I Q R α := ⟨cell, fun _ => 1, fun i => .layer {0} (fun _ => .ask x fun _ => .ret ()) (after (A i) .ret)⟩
  have e (i) : B.shadow i = .ask x fun _ => A i := congrArg (Prog.ask x) (funext fun _ => shadow_after (A i) _)
  refine ⟨B, ⟨mass_cell, fun i => ⟨fun _ => ⟨hx, one_pos, fun _ => trivial⟩, (card_singleton _).le, le_rfl, caps_after o _ (c i)⟩⟩, e,
    fun ⟨i⟩ d h' u => Nat.not_succ_le_zero 0 ((card_singleton _).ge.trans (u.2 i).2.1), fun M s i => ?_⟩
  rw [e]
  exact ⟨by simp [hx], fun _ => by simpa [hx] using s i⟩
end Common.Hop.Witness
