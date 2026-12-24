import MoulinMajority.Proof.ByteJoin
import MoulinMajority.Proof.LinkCountAll
open Common.Hop
noncomputable section
namespace MoulinMajority.Byte
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Linking MoulinMajority.Linking.Count
open Common (Layer Gains Sends onBelow)
open Common.Hop (Weigh)
open Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α : Type}

theorem ask_weigh (s : HiddenStore G) (f : Fun) (n : ℕ) :
    Weigh Move.isOra n ((s.ask f).via fun y => (.ask (.inr y) .ret : Prog (Move G ⊕ Cell) (Two Move.Reply Cell.Ans) (Cell.Ans y)))
      (max n 1) := by
  cases f with
  | g w y =>
    unfold HiddenStore.ask; dsimp only
    split
    · unfold HiddenStore.own
      split
      · exact ⟨le_max_right _ _, fun _ => trivial⟩
      · exact ⟨le_max_right _ _, fun _ => trivial⟩
      · exact ⟨le_max_right _ _, fun _ => trivial⟩
    · exact ⟨le_max_right _ _, fun _ => trivial⟩
  | hash y => exact ⟨le_max_right _ _, fun _ => trivial⟩
  | prf key label y => exact ⟨le_max_right _ _, fun _ => trivial⟩

theorem relay_profile (k : Kit G) (α : Type) : (relay k α).Profile Low.isOra Move.isOra (max · 1) := by
  intro x s hx
  rcases x with (b | y)
  · rcases b with (m | _ | _)
    · cases m with
      | online a =>
        cases a with
        | ora z => exact ⟨.ask (.inl (.online (.ora z))) .ret, rfl, fun n => ⟨rfl, le_max_left _ _, fun _ => trivial⟩⟩
        | _ => exact absurd hx (by simp [Low.isOra])
      | _ => exact absurd hx (by simp [Low.isOra])
    · exact absurd hx (by simp [Low.isOra])
    · exact absurd hx (by simp [Low.isOra])
  · cases y with
    | ask f =>
      refine ⟨(s.ask f).via fun y => .ask (.inr y) .ret, ?_, fun n => ?_⟩
      · show ((fun a => (a, s)) <$> s.ask f).via _ = _
        rw [Common.via_map]; rfl
      · exact ask_weigh s f n
    | _ => exact absurd hx (by simp [Low.isOra])
def moveOf : StepCall G → Move G
  | .move x => x | .reply c r p .. => .reply c r p | .next c r p => .online (.next c r p)

theorem relay_steps_of (k : Kit G) (α : Type) (c : Move G → Bool) (w : ℕ)
    (hc : ∀ b : StepCall G, ¬ Low.isOra (.inl b) → (c (moveOf b)).toNat ≤ w) :
    (relay k α).Steps Low.isOra (onBelow c) (fun _ => True) w := by
  refine ⟨fun i => fun _ _ => trivial, fun x s hx _ => ?_, fun a s _ => trivial⟩
  rcases x with (b | y)
  · rcases b with (m | ⟨cn, r, p, d, wv⟩ | ⟨cn, r, p⟩)
    · exact ⟨hc _ hx, fun _ => trivial⟩
    · exact ⟨hc _ hx, fun _ => trivial⟩
    · exact ⟨hc _ hx, fun _ => trivial⟩
  · exact Law.calls_iff.1 (Law.calls_mono (Linking.Count.calls_side c _) (Nat.zero_le _))

theorem relay_steps0 (k : Kit G) (α : Type) : (relay k α).Steps Low.isOra (onBelow Move.isOra) (fun _ => True) 0 :=
  relay_steps_of k α _ 0 fun b hb => by
    rcases b with (m | _ | _)
    · cases m with
      | online a => cases a <;> simp_all [Low.isOra, moveOf, Move.isOra]
      | _ => simp [moveOf, Move.isOra]
    · simp [moveOf, Move.isOra]
    · simp [moveOf, Move.isOra]

theorem relay_steps1 (k : Kit G) (α : Type) : (relay k α).Steps Low.isOra (onBelow (!Move.isOra ·)) (fun _ => True) 1 :=
  relay_steps_of k α _ 1 fun _ _ => Bool.toNat_le _

theorem reduced_counts : ReducedCounts := by
  intro G k α hk A v M hv hM
  have P1 := tools.passes _ _ _ _ _ _ _ _ (wire k α) ByteMove.isOra Vault.isOra (2 * ·) (wire_profile k α)
  have B1 := P1.1 ⟨{ pk := fun _ => [] }⟩ A v _ (Linking.Count.wire_own_ora k hk A M hM) hv
  have P2 := tools.passes _ _ _ _ _ _ _ _ (vault (G := G) true (Party G → Bytes) α) (Vault.isOra (G := G))
    (Low.isOra (G := G)) id (vault_profile (G := G) true _ α)
  have B2 := P2.1 ⟨()⟩ ((wire k α).run A) _ 0
    (Linking.Count.own_zero (Linking.Count.vault_steps (G := G) true _ α) _) B1
  have P3 := tools.passes _ _ _ _ _ _ _ _ (relay k α) Low.isOra Move.isOra (max · 1) (relay_profile k α)
  have B3 := P3.1 ⟨{ seeds := fun _ => 0 }⟩ ((vault (G := G) true _ α).run ((wire k α).run A)) _ 0
    (Linking.Count.own_zero (relay_steps0 k α) _) B2
  have e : reduced (k := k) A = (relay k α).run ((vault (G := G) true _ α).run ((wire k α).run A)) := by
    unfold reduced
    rw [tools.composes, tools.composes]
  have S3 := P3.2.1 ((vault (G := G) true _ α).run ((wire k α).run A)) _
    ((tools.owns _ _ _ _ _ _ _ _ (relay k α) Low.isOra _ _ _ (Linking.Count.low_sends true k hk A M hM)).1 _ _
      (relay_steps1 k α))
  refine ⟨e ▸ B3, e ▸ fun i => Law.calls_mono (S3 i) ?_⟩
  omega
end MoulinMajority.Byte
