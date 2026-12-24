import Seed.OwnKeys.Proof.Read
import Seed.OwnKeys.Statement.Game
/-! # The premises hold at the protocol's parameters, and the game can be won against a broken KEM -/
noncomputable section
namespace Seed.OwnKeys.Witness
open Classical Common Finset

instance : Fact (Nat.Prime 3329) := ⟨by norm_num⟩
/-- Party j, counted from 0, has the point j + 1 of Z_3329. -/
def point (N : ℕ) (j : Fin N) : ZMod 3329 := ((j.val + 1 : ℕ) : ZMod 3329)
theorem fit {N : ℕ} {W EK : Type} (hN : N ≤ 128) (tb : Table N W EK) (ht : 0 < tb.t) : Fit (point N) tb := by
  refine ⟨fun i j h => ?_, fun j h => ?_, ht⟩
  · have := (ZMod.natCast_eq_natCast_iff' _ _ _).1 h
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    exact Fin.ext (by omega)
  · have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 h)
    omega

abbrev B := ZMod 3329
/-- A KEM whose ciphertext is its key. It never fails to decapsulate. -/
def clear : Kem Unit B Unit Unit B B := ⟨fun _ => ((), ()), fun _ m => (m, m), fun _ c => c⟩
/-- One party, threshold 1, nobody opened: read the key off the ciphertext, unwrap the share and unmask. -/
def thief : Adversary 1 B B (B × B) Unit Unit Unit B :=
  .ask (.keys 0) fun _ => .ask (.fix (fun _ => .own) 1) fun _ => .ask (.challenge () 0 1) fun b =>
    match b.bind fun b => (b.1 0).map fun s => (b.2, s) with
    | none => .ret false
    | some (h, s) => .ask (.wrap (((), h), 0, s.1, s.1)) fun p => .ask (.mask ((), s.2.1 - p.1)) fun m =>
        .ret (decide (h.1 - m.1 = 1))
theorem thief_guess (β : Bool) : guess (fun _ => (1 : B)) clear thief β = if β then 1 else 0 := by
  have : ∀ d : (Fin 1 → B) × B × Hashes 1 B B (B × B) Unit Unit B,
      (lawWith (fun u s => .pure (answer (fun _ => (1 : B)) clear β d.1 d.2.1 d.2.2 (u.step s) u, u.step s)) thief {}).map
        (fun r => r.1 = true) = .pure (β = true) := fun d => by
    cases β <;> simp [thief, lawWith, answer, Call.step, Few, State.view, sealWith, clear, poly, PMF.pure_map]
  unfold guess chance
  simp only [this, PMF.bind_const]
  cases β <;> simp
theorem thief_calls :
    thief.Calls (· matches .announce _ | .seed _ | .expand _ | .mask _ | .wrap _ | .verdict ..) 2 := by
  refine ⟨by simp, fun _ => ⟨by simp, fun _ => ⟨by simp, fun b => ?_⟩⟩⟩
  beta_reduce
  split <;> simp [Prog.Calls]
/-- Control: with two calls the advantage against this KEM is 1, above all terms of the bound but that of IND-CCA. -/
theorem broken : (1 : ℕ) * clear.fails + 3 * (1 : ℕ) * (2 : ℕ) / Fintype.card B + (2 : ℕ) / Fintype.card B +
    ((2 : ℕ) + Fintype.card B) / Fintype.card (B × B) <
      |guess (fun _ => (1 : B)) clear thief true - guess (fun _ => (1 : B)) clear thief false| := by
  have : clear.fails = 0 := by simp [Kem.fails, share, clear]
  simp only [thief_guess, this, Fintype.card_prod, ZMod.card]
  norm_num
end Seed.OwnKeys.Witness
