import Sponge.SignerJoin
import OnBinary.End
/-! The end theorem on the machine code of the signer, with Keccak-f[1600] as a random permutation. -/
namespace MlDsa.OnBinary
open Lang Processor Sponge
open OnProgram (entry fine)

theorem light : Signer.Join.Light 30000 entry := fun O e M sk r h => by
  have k : ∀ e, (spent ((OnProgram.entry e).head.sizes [some 0, none, some 2560, some 32]) (OnProgram.entry e).body).any
      (fun v => v.1 ≤ 30000 ∧ v.2 ≤ 1) = true := fun e => by
    rcases e with _ | ⟨_ | _, _ | _⟩ <;> decide +kernel
  obtain ⟨⟨x, y⟩, e1, e2⟩ := (Option.any_eq_true ..).1 (k e)
  have e2 : x ≤ 30000 ∧ y ≤ 1 := of_decide_eq_true e2
  have l : sk.length ≤ 2560 ∧ r.length ≤ 32 := by
    cases e with
    | keygen => obtain ⟨_, h, a, -⟩ := h; cases h; exact ⟨Nat.zero_le _, Nat.le_of_eq a⟩
    | sign => obtain ⟨_, _, _, h, -, a, -, b, -⟩ := h; cases h; exact ⟨Nat.le_of_eq a, Nat.le_of_eq b⟩
  have hΓ : ∀ j b, [[], M, sk, r][j]? = some b →
      b.length ≤ (([some 0, none, some 2560, some 32] : Sizes).getD j none).getD M.length := fun j b hj => by
    match j, hj with
    | 0, hj | 1, hj => cases hj; exact Nat.le_refl _
    | 2, hj => cases hj; exact l.1
    | 3, hj => cases hj; exact l.2
    | _ + 4, hj => cases hj
  exact ⟨Nat.le_trans (price_trace O _ _ e1 rfl hΓ)
    (Nat.add_le_add e2.1 (Nat.le_trans (Nat.mul_le_mul_right _ e2.2) (Nat.le_of_eq (Nat.one_mul _)))), brief_trace O _ _ e1 rfl hΓ⟩
/-- A binary and a shell for the queries of the simulator, which read neither. -/
def idle : Bool × Shell Signer.Entry := (false, ⟨fun _ _ => ⟨0, 0, 0, [], [], 0, fun _ => 0⟩, fun _ _ => ⟨fun _ => 0, fun _ => 0, 0⟩, fun _ _ s => s⟩)

/-- **Unforgeability**, weak and strong, for many keys, against classical adversaries, in the model of the random permutation. -/
theorem secureP : Signer.SecureP (resultsOn (signer entry) entry place) (Signer.unfit (signer entry) entry) 30000
    (Signer.reduceP binSponge idle entry (binShows entry)) :=
  Signer.machineP_of fine (fun i => (carried i).1) sponged light (by decide) idle
end MlDsa.OnBinary
