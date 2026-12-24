import Ml87.Nilas.Statement.Rows
import Ml87.ShortLived.Witness.Sure
-- A copy of `Nilas.Witness.Vouches` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # A control for Nilas's game: the vouches carry the claim

With an identity scheme whose verifier takes every signature, an adversary that sends no request to any party wins for
sure: it certifies the key vector 0, under which anyone signs. So the game can be won, and the term for the identity keys
cannot be left out of the bound. -/
noncomputable section
namespace Nilas.Witness
open Common ShortLived ShortLived.Witness Classical Function

/-- An identity scheme that binds nothing. -/
abbrev lax : SigScheme Bytes fun _ => Out := ⟨Unit, Unit, Unit, pure ((), ()), fun _ _ => pure (some ()), fun _ _ _ => pure True⟩
/-- A committee of `T` places that all hold the key of party 0, a certificate for the key vector 0, and one signature. -/
def claim (T : ℕ) (a : Rho × Mat) (σ : Sig) : Output lax :=
  ⟨⟨T, T, 0, List.replicate T ()⟩, ⟨List.range' 1 T, a.1, a.2, high 0, ⟨0, 0, []⟩, List.replicate T ()⟩, 0, [], [], [σ]⟩
def forger (P : Params) : Adversary P lax := fun i => do
  pure (claim P.T i.1 (← zeroSig (fun x => call (R := Move.Reply) (Move.point (.h x))) i.1 (formatted [] [])))
/-- The forger makes three calls of `H` and no other move, and wins for sure, with the whole verifier (so also in `chance`, by `Covers`). -/
def VouchesAreNeeded : Prop := ∀ P : Params, 2 ≤ P.T → P.T ≤ 128 → Counted P lax (forger P) 3 0 0 1 ∧ Verified.chance P lax 1 (forger P) = 1

instance {IK : Type} {b : ℕ} (z : Point IK b) : Countable z.Ans := by cases z <;> infer_instance
theorem fixed_all {Q α : Type} {R : Q → Type} (g : (x : Q) → R x) {f : α → Prog Q R Prop} :
    ∀ {l : List α}, (∀ x ∈ l, fixed g (f x) = .pure True) → fixed g (l.mapM f) = .pure (l.map fun _ => True)
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.mapM_cons, fixed_bind, h x (by simp), fixed_all g fun y hy => h y (List.mem_cons_of_mem x hy),
      PMF.pure_bind, fixed_pure, List.map_cons]

theorem vouchesAreNeeded : VouchesAreNeeded := fun P h2 h128 => by
  refine ⟨fun i => ⟨
    ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => ⟨Nat.le_of_ble_eq_true rfl, fun _ => trivial⟩⟩⟩,
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩,
    ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, fun _ _ _ => le_rfl⟩, sure _ fun g => ?_⟩
  have e : ∀ x, fixed g (hashH x : Code Unit P.b Out) = .pure (g (.h x)) := fun _ => rfl
  have win : ∀ a : Rho × Mat, fixed g (Verified.wins P lax a (claim P.T a (zeroAt (fun x => g (.h x)) a (formatted [] [])))
      ⟨[((), ())], [], fun _ => none, 0, []⟩) = .pure True := fun a => by
    have pk : ∀ σ, (claim P.T a σ).c.pk a = PK.of a 0 := fun _ => by simp [claim, Certificate.pk, PK.of]
    have key : ∀ σ j, 1 ≤ j → j ≤ P.T → (claim P.T a σ).L.key j = some () := fun _ j _ _ => by
      simp only [claim, Committee.key]; rw [if_neg (by omega), List.getElem?_replicate, if_pos (by omega)]
    simp only [Verified.wins, verifier, pk]
    rw [if_neg (by simp [claim])]
    simp only [fixed_bind, G, fixed_call, PMF.pure_bind, fixed_pure]
    rw [fixed_all g (fun x hx => by
      have := List.mem_range'_1.1 (List.of_mem_zip hx).1
      rw [key _ x.1 this.1 (by omega)]; rfl), PMF.pure_bind,
      fixed_all g (fun x hx => by rw [List.mem_singleton.1 hx]; exact accepts_zero e a _), PMF.pure_bind, PMF.pure_bind]
    congr 1
    refine eq_true ⟨⟨⟨⟨h2, le_rfl, h128, by simp [claim], by simp [claim]⟩, rfl, by simp [claim], List.pairwise_lt_range' .., fun j hj => ?_,
      by simp [claim], by simp⟩, by simp [claim], by simp [claim], by simp⟩, by simp [claim], 1, ?_, 0, ((), ()), rfl, by simp,
      key _ 1 le_rfl (by omega), by simp [State.approvals, claim]⟩
    · have := List.mem_range'_1.1 hj; exact ⟨this.1, by simp only [claim]; omega⟩
    · exact List.mem_range'_1.2 ⟨le_rfl, by omega⟩
  exact (congrArg (PMF.bind (unif (Rho × Mat))) (funext win)).trans (PMF.bind_const ..)
end Nilas.Witness
