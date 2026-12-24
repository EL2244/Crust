import MoulinMajority.Proof.RealYCount
import MoulinMajority.WithoutKeyFile.Model.Bytes.Names
open Common.Hop MoulinMajority.Byte MoulinMajority.Linking MoulinMajority.Linking.Count MoulinMajority.WithoutKeyFile.ByteMove
noncomputable section
namespace MoulinMajority.ByteMove.Tie
open Classical Shared.Games Moulin.Proof MoulinMajority.WithoutKeyFile Common
open Common (Layer Game Gains Sends onBelow)
variable {G : Setup} {α : Type} (k : Kit G)

theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.tied_host : ((wireTied k α).comp (vault false (Party G → Bytes) Bool)).host = ((wire k α).comp (vault false _ α)).host :=
  congrArg (Law.nest _) (funext fun y => by cases y <;> rfl)
variable (hk : k.Ok)
include hk
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.tied_steps (c : Vault G → Bool) (x y z w : ℕ) (h1 : ∀ v, Vault.isOra v → (c v).toNat ≤ x)
    (h2 : ∀ v, ¬ Vault.isOra v → Count.named v = none → (c v).toNat ≤ y) (h3 : ∀ v l, Count.named v = some l → Count.Small l → (c v).toNat ≤ z)
    (l : 1 * x + 6000 * y + 6 * z ≤ w) (one : 1 ≤ w) : (wireTied k α).Steps isOra (onBelow c) Count.Inv w :=
  have S := wire_steps (α := α) k hk c x y z w h1 h2 h3 l
  ⟨S.first, S.host, fun _ _ _ => ⟨(Bool.toNat_le _).trans one, fun _ => trivial⟩⟩
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.tied_low : ((wireTied k α).comp (vault false (Party G → Bytes) Bool)).Steps isOra
    (onBelow (!Low.isOra ·)) (fun s => Count.Inv s.1) (2 ^ 29) :=
  have S := low_steps (α := α) false k hk
  ⟨S.first, by rw [Tie.tied_host]; exact S.host, fun _ _ _ => ⟨(Bool.toNat_le _).trans (by norm_num), fun _ => trivial⟩⟩
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.tied_counts (A : ByteAdversary G α) (v : Gains) (M : ℕ) (hv : v.Bounds isOra A) (hM : Sends isOra A M) :
    (v.under (2 * ·) (2 ^ 3 * (M + 2))).Bounds Vault.isOra ((wireTied k α).run A) ∧
    Sends Vault.isOra ((wireTied k α).run A) (2 ^ 13 * (M + 2)) ∧
    (((v.under (2 * ·) (2 ^ 3 * (M + 2))).under id 0).under (max · 1) 0).Bounds Sec.isOra ((aboveTied k α).run A) ∧
    Sends Sec.isOra ((aboveTied k α).run A) (2 ^ 30 * (M + 2)) := by
  have P : (wireTied k α).Profile isOra Vault.isOra (2 * ·) := wire_profile k α
  have own (c) := (tools.owns _ _ _ _ _ _ _ _ (wireTied k α) isOra c A M hM).1
  have P1 := tools.passes _ _ _ _ _ _ _ _ _ _ _ _ P
  have B1 := P1.1 ⟨{ pk := fun _ => [] }⟩ A v _ (own _ _ _ (Tie.tied_steps k hk Vault.isOra 1 0 0 (2 ^ 3) (fun _ _ => Bool.toNat_le _)
    (fun v o _ => by simp [o]) (fun v l e _ => by cases v <;> first | rfl | cases e) (by norm_num) (by norm_num))) hv
  have S1 := P1.2.1 A _ (own _ _ _ (Tie.tied_steps k hk (!Vault.isOra ·) 1 1 1 (2 ^ 13) (fun _ _ => Bool.toNat_le _)
    (fun _ _ _ => Bool.toNat_le _) (fun _ _ _ _ => Bool.toNat_le _) (by norm_num) (by norm_num)))
  have V := vault_profile (G := G) false (Party G → Bytes) Bool
  have B2 := (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ V).1 ⟨()⟩ ((wireTied k α).run A) _ 0
    (own_zero (vault_steps (G := G) false _ Bool) _) B1
  have S2 := (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (P1.2.2 _ _ _ _ _ _ _ V)).2.1 A _
    ((tools.owns _ _ _ _ _ _ _ _ _ _ _ A M hM).1 _ _ (Tie.tied_low k hk))
  rw [tools.composes] at S2
  have P3 := tools.passes _ _ _ _ _ _ _ _ (core (lastB (G := G))) Low.isOra Sec.isOra (max · 1) (core_profile (lastB (G := G)))
  have B3 := P3.1 ⟨GameState.init⟩ _ _ 0 (own_zero (core_steps (lastB (G := G))) _) B2
  have S3 := P3.2.1 _ _ ((tools.owns _ _ _ _ _ _ _ _ (core (lastB (G := G))) Low.isOra _ _ _ S2).1 _ _
    (core_steps_msgs (lastB (G := G))))
  have e : (aboveTied k α).run A = (core (lastB (G := G))).run ((vault (G := G) false _ Bool).run ((wireTied k α).run A)) := by
    rw [aboveTied, tools.composes, tools.composes]
  refine ⟨B1, S1, e ▸ B3, e ▸ fun i => Law.calls_mono (S3 i) ?_⟩
  omega
end MoulinMajority.ByteMove.Tie
