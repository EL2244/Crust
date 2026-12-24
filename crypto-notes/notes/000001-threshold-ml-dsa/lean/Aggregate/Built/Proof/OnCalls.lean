import Aggregate.Built.Statement.OnCalls
import Aggregate.Built.Main
import Aggregate.Descent.Proof.Players
/-! The inner game as an event among calls: fidelity, binding, the events and the roots, joined. -/
noncomputable section
namespace Aggregate.Built
open Aggregate.Iop.KeyLists (Addr)

theorem onCalls : OnCalls := by
  intro F₀ file P sol b S hp
  have low (Z) : Form.inner Z ≤ Z.wins (Struck F₀ file P sol b S) := by
    refine wins_mono Z fun h y ⟨T₀, hz, hT⟩ hw => ⟨hw.1, chained F₀ file P sol b S hp h y hw.1, ?_⟩
    have hf := fidelity F₀ file P sol b S hp
    exact events F₀ file P sol b S hp h.public y ((hf h y hw.1).2.2.2.imp_left
      fun a => ⟨a, Aggregate.Proof.false_of_won hf (moduleBinds Addr) hz hT trivial hw⟩)
  exact ⟨low, fun U n B hs hh => (onDemand.2 _ sol hs b S U n B hh).trans
    (add_le_add le_rfl (Finset.sum_le_sum fun _ _ => add_le_add le_rfl (low _)))⟩

open Common in
theorem listed_le {Γ : Scheme} {Place : Type} {D : DigestScheme Place} {F : Form Γ D} {Out : Type} (Z : F.Player (Option Out))
    (win : F.Held → Out → Prop) (X : Finset F.Salt) (q : ℕ) (key : ∀ h y, win h y → ∃ x ∈ h.lists, x.2 ∈ X)
    (hq : ∀ z K T s, (Z.plays z K T s).Calls (fun _ => true) q) : Z.wins win ≤ q * (X.card / Fintype.card F.Salt) := by
  rw [wins_eq]
  refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_div_of_pos (by exact_mod_cast Fintype.card_pos)]
  simp only [ENNReal.ofReal_natCast, atEnd]
  refine (wp_mono _ fun a => mean_le _ fun z _ => mean_le (unif _) fun s _ => ?_).trans (wp_const _ _).le
  exact le_trans (wp_mono _ fun r => ind_mono fun ⟨y, _, h⟩ => key _ y h)
    ((Descent.Proof.salts_le X _ q [] (hq _ _ _ _)).trans (by simp [ind]))

theorem printed : Printed := by
  intro F b X q Z hq
  have c : Nat.card (form F b onRequest).Salt = 256 ^ 56 :=
    (Nat.card_fun (α := Fin 56) (β := Fin 256)).trans (by rw [Nat.card_fin, Nat.card_fin])
  have := listed_le Z (fun h (y : (form F b onRequest).Candidate) => y.Passes h ∧ y.sub.salt ∈ X) X q
    (fun h y w => w.1.1.1.elim (⟨_, ·, w.2⟩) (⟨_, ·, w.2⟩)) hq
  rwa [Fintype.card_eq_nat_card, c, Nat.cast_pow, show ((256 : ℕ) : ℝ) = 2 ^ 8 by norm_num, ← pow_mul] at this
end Aggregate.Built
