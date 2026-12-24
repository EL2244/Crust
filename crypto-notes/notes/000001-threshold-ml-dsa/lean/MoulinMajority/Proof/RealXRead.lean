import MoulinMajority.Model.Bytes.Further
import MoulinMajority.Proof.ByteCount
open Common.Hop
noncomputable section
namespace MoulinMajority.ByteMove
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Linking MoulinMajority.Byte
open Common (Layer Game Nothing)
open Common.Hop (Weigh)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

variable (k : Kit G)
def ansW (_ : Unit) : (x : ByteMove G) → Prog (Vault G ⊕ Empty) (Two Vault.Reply Nothing) x.Reply
  | .ora z => .ask (.inl (.ora z)) .ret
  | .fn f => (callFun f).via fun y => .ask (.inl y) .ret
  | x => Prod.fst <$> (wire k Win).host x { pk := fun _ => [] }
theorem reads_wire : (wire k Win).Reads isOra Vault.isOra (fun _ => ()) (ansW k) (2 * ·) := by
  refine ⟨fun s x hx => ?_, fun t x n hx => ?_⟩
  · cases x with
    | ora z => rfl
    | fn f =>
      show ((fun a => (a, s)) <$> callFun f).via _ = _
      rw [Common.via_map]
      rfl
    | _ => exact absurd hx (by simp [isOra])
  · cases x with
    | ora z => exact ⟨rfl, by omega, fun _ => trivial⟩
    | fn f => exact weigh_call_fun f n
    | _ => exact absurd hx (by simp [isOra])

def ansV (_ : Unit) : (x : Vault G) → Prog ((StepCall G ⊕ SecretCall G) ⊕ Empty) (Two (Beneath G) Nothing) x.Reply
  | .ora z => .ask (.inl (.inl (.move (.online (.ora z))))) .ret
  | .sec (.ask f) _ => .ask (.inl (.inr (.ask f))) .ret
  | x => Prod.fst <$> (vault (G := G) true (Party G → Bytes) Win).host x ()
theorem reads_vault : (vault (G := G) true (Party G → Bytes) Win).Reads Vault.isOra Low.isOra (fun _ => ()) ansV id := by
  refine ⟨fun s x hx => ?_, fun t x n hx => ?_⟩
  · cases x with
    | ora z => rfl
    | sec y free =>
      cases y with
      | ask f => rfl
      | _ => exact absurd hx (by simp [Vault.isOra])
    | _ => exact absurd hx (by simp [Vault.isOra])
  · cases x with
    | ora z => exact ⟨rfl, le_rfl, fun _ => trivial⟩
    | sec y free =>
      cases y with
      | ask f => exact ⟨rfl, le_rfl, fun _ => trivial⟩
      | _ => exact absurd hx (by simp [Vault.isOra])
    | _ => exact absurd hx (by simp [Vault.isOra])

def shutOf (t : List (ℕ × Bytes) × List (Place × Stated × ℕ)) : HiddenStore G := { seeds := fun _ _ => 0, disclosed := t.1, fixed := t.2 }
def ansR (t : List (ℕ × Bytes) × List (Place × Stated × ℕ)) : (x : StepCall G ⊕ SecretCall G) → Prog (Move G ⊕ Cell) (Two Move.Reply Cell.Ans) (Beneath G x)
  | .inl (.move x) => .ask (.inl x) .ret
  | .inr (.ask f) => ((shutOf (G := G) t).ask f).via fun c => .ask (.inr c) .ret
  | x => Prod.fst <$> (relay k Win).host x (shutOf t)
theorem reads_relay : (relay k Win).Reads Low.isOra Move.isOra storeData (ansR k) (max · 1) := by
  refine ⟨fun s x hx => ?_, fun t x n hx => ?_⟩
  · rcases x with (b | y)
    · rcases b with (m | _ | _)
      · rfl
      · exact absurd hx (by simp [Low.isOra])
      · exact absurd hx (by simp [Low.isOra])
    · cases y with
      | ask f =>
        show ((fun a => (a, s)) <$> s.ask f).via _ = _
        rw [Common.via_map]
        rfl
      | _ => exact absurd hx (by simp [Low.isOra])
  · rcases x with (b | y)
    · rcases b with (m | _ | _)
      · cases m with
        | online a =>
          cases a with
          | ora z => exact ⟨rfl, le_max_left _ _, fun _ => trivial⟩
          | _ => exact absurd hx (by simp [Low.isOra])
        | _ => exact absurd hx (by simp [Low.isOra])
      · exact absurd hx (by simp [Low.isOra])
      · exact absurd hx (by simp [Low.isOra])
    · cases y with
      | ask f =>
        cases f with
        | g w y =>
          show Weigh _ _ (Prog.via _ (HiddenStore.ask _ (.g w y))) _
          dsimp only [HiddenStore.ask]
          split
          · dsimp only [HiddenStore.own]
            split <;> exact ⟨le_max_right _ _, fun _ => trivial⟩
          · exact ⟨le_max_right _ _, fun _ => trivial⟩
        | hash y => exact ⟨le_max_right _ _, fun _ => trivial⟩
        | prf a b y => exact ⟨le_max_right _ _, fun _ => trivial⟩
      | _ => exact absurd hx (by simp [Low.isOra])

theorem reads_reducer : ∃ ans, (reducer k Win).Reads isOra Move.isOra (fun s => storeData s.2.2) ans (fun n => 2 * max n 1) := by
  have h := (tools.solves _ _ _ _ _ _ _ _ _ (wire k Win) isOra Vault.isOra _ _ _ (reads_wire k)).2.1 _ _ _ _ _ _ Move.isOra
    _ _ _ ((tools.solves _ _ _ _ _ _ _ _ _ _ Vault.isOra Low.isOra _ _ _ reads_vault).2.1 _ _ _ _ _ _ Move.isOra _ _ _
      (reads_relay k))
  exact ⟨_, fun s x hx => h.host s x hx, fun t x n hx => h.weigh ((), (), t) x n hx⟩
end MoulinMajority.ByteMove
