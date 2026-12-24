import MoulinMajority.Witness.Runs.HandNfZ
import MoulinMajority.Witness.Runs.HandsLate2
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup} (t : Task G)

def handKept : PrepResult G := ⟨fun _ => none, fun i o => fun
  | .checkCoin => cut (16, 32) (t.plan.points t i o false) | .blind => skip (16, 32) (t.plan.points t i o false)
  | .keyMask => t.plan.points t i o true
  | .part => if i ∈ t.parties then t.plan.outputs t true [i] fun _ => o.curve t i true 0 else 0 | _ => 0⟩

theorem after_three_hand (hne : t.receivers ≠ ∅) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G) (j : Party G) :
    after t j (L t T δ r 3) = .done (handKept t) := by
  simp only [after, L, replies, List.map_nil, List.map_cons, List.nil_append, List.cons_append]
  simp only [Plan.party, if_neg hne, if_neg (not_not.2 (Task.plain_of_new hne))]
  rfl

theorem cut_zero' (n : ℕ × ℕ) : cut n (0 : Vals) = 0 := by funext i; simp [cut]
theorem skip_zero' (n : ℕ × ℕ) : skip n (0 : Vals) = 0 := by funext i; simp [skip]

theorem handOwn_zero (hC : G.corrupt = ∅) (Sh : Finset (Party G)) (key : KeyInfo) (ρ : ℕ)
    (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G) (P : List (SessionId G × (Party G → OutputShares))) (κ : Party G → PrepResult G)
    (hκ : ∀ j, κ j = handKept (.reshare Sh key ρ))
    (hv : ((passedAfter P (rid₀ (.reshare Sh key ρ) (fun _ _ => 0) δ r)).lookup (rid₀ (.reshare Sh key ρ) (fun _ _ => 0) δ r)).getD 0 = 0)
    (s : State G) (j : Party G) (x : Output) :
    handOwn (fun _ _ => 0) δ r Sh key ρ P 2 κ s j x =
      if j ∈ Sh ∧ x = .key then (s.share (.reshare Sh key ρ) j).getD 0 else 0 := by
  have ho : ownT (fun _ _ => 0) (runAt (.reshare Sh key ρ) (fun _ _ => 0) δ r (2 + 1) j) = own' (.reshare Sh key ρ) (fun _ _ => 0) δ j :=
    own_ge_two (.reshare Sh key ρ) (fun _ _ => 0) δ r hC (by norm_num) j
  have hk := own'_keys_zero (.reshare Sh key ρ) δ j
  have hh := own'_handed_zero (.reshare Sh key ρ) δ j
  have hp : ∀ b, (Task.reshare Sh key ρ : Task G).plan.points (.reshare Sh key ρ) j (own' (.reshare Sh key ρ) (fun _ _ => 0) δ j) b = 0 :=
    points_zeroK _ _ j _ hk hh
  have hc : (own' (Task.reshare Sh key ρ) (fun _ _ => 0) δ j).curve (.reshare Sh key ρ) j true 0 = 0 := curve_zeroK _ j _ hk true 0
  simp only [handOwn, handKeep, entryAt, hκ, ho, hv, hk, padOver_zeroK, handKept, hp, hc, outputs_zero]
  by_cases hj : j ∈ Sh
  · cases x <;> simp [hj, cut_zero', skip_zero']
  · cases x <;> simp [hj, cut_zero', skip_zero']
end MoulinMajority.Witness
