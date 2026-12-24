import Common.Hops.Proof.ToolsHold
import MoulinMajority.Proof.LinkWatch
open Common.Hop
noncomputable section
namespace MoulinMajority.Byte
open Classical Finset Shared.Games Moulin.Proof MoulinMajority MoulinMajority.Linking
open Common (Layer)
open Common.Hop (Weigh)
open Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α : Type}

theorem weigh_call_fun (f : Fun) (n : ℕ) :
    Weigh (Z := Empty) (V := Nothing) Vault.isOra n ((callFun (G := G) f).via fun y => .ask (.inl y) .ret) (2 * n) := by
  cases f with
  | g s y =>
    refine ⟨rfl, by omega, fun z => ?_⟩
    dsimp only
    split_ifs with h
    · exact ⟨rfl, by omega, fun _ => trivial⟩
    · trivial
  | hash y => exact ⟨rfl, by omega, fun _ => trivial⟩
  | prf key label y => exact ⟨rfl, by omega, fun _ => trivial⟩

theorem wire_profile (k : Kit G) (α : Type) : (wire k α).Profile ByteMove.isOra Vault.isOra (2 * ·) := by
  intro x s hx
  cases x with
  | ora z => exact ⟨.ask (.inl (.ora z)) .ret, rfl, fun n => ⟨rfl, by dsimp only; omega, fun _ => trivial⟩⟩
  | fn f =>
    refine ⟨(callFun f).via fun y => .ask (.inl y) .ret, ?_, weigh_call_fun f⟩
    show ((fun a => (a, s)) <$> callFun f).via _ = _
    rw [Common.via_map]
    rfl
  | _ => exact absurd hx (by simp [ByteMove.isOra])
def Low.isOra : StepCall G ⊕ SecretCall G → Bool | .inl (.move (.online (.ora _))) | .inr (.ask _) => true | _ => false

theorem vault_profile (ideal : Bool) (I α : Type) : (vault (G := G) ideal I α).Profile Vault.isOra Low.isOra id := by
  intro x s hx
  cases x with
  | ora z => exact ⟨.ask (.inl (.inl (.move (.online (.ora z))))) .ret, rfl, fun n => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
  | sec y free =>
    cases y with
    | ask f => exact ⟨.ask (.inl (.inr (.ask f))) .ret, rfl, fun n => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
    | _ => exact absurd hx (by simp [Vault.isOra])
  | _ => exact absurd hx (by simp [Vault.isOra])

theorem core_profile (last : α → State G → X Bool) : (core last).Profile Low.isOra Sec.isOra (max · 1) := by
  intro x s hx
  rcases x with (b | y)
  · rcases b with (m | _ | _)
    · cases m with
      | online a =>
        cases a with
        | ora z => exact ⟨.ask (.inr z) .ret, rfl, fun n => ⟨le_max_right _ _, fun _ => trivial⟩⟩
        | _ => exact absurd hx (by simp [Low.isOra])
      | _ => exact absurd hx (by simp [Low.isOra])
    · exact absurd hx (by simp [Low.isOra])
    · exact absurd hx (by simp [Low.isOra])
  · cases y with
    | ask f => exact ⟨.ask (.inl (.ask f)) .ret, rfl, fun n => ⟨rfl, le_max_left _ _, fun _ => trivial⟩⟩
    | _ => exact absurd hx (by simp [Low.isOra])
theorem above_profile (k : Kit G) (last : α → State G → X Bool) :
    (above k last).Profile ByteMove.isOra Sec.isOra (fun n => 2 * max n 1) := by
  have h1 := (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (vault_profile (G := G) false (Party G → Bytes) α)).2.2 _ _ _ _ _ _ _
    (core_profile last)
  exact (tools.passes _ _ _ _ _ _ _ _ _ _ _ _ (wire_profile k α)).2.2 _ _ _ _ _ _ _ h1
end MoulinMajority.Byte
