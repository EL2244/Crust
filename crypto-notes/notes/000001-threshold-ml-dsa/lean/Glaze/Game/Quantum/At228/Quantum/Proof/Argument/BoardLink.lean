import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Plan
import Glaze.Game.Quantum.Databases.Proof.Follows
import Glaze.Game.Quantum.Proof.Argument.BoardLink
/-! # Rules for linked code, and what all worlds share -/
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (short)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Argument.Board
export Glaze.Game.Quantum.Argument.Board (leaves_serve)
end Glaze.Game.At228.Quantum.Argument.Board
namespace Glaze.Game.At228.Quantum.Databases
export Glaze.Game.Quantum.Databases (Linked Surely)
end Glaze.Game.At228.Quantum.Databases
namespace Glaze.Game.At228.Quantum.Databases.Proof
export Glaze.Game.Quantum.Databases.Proof (played)
end Glaze.Game.At228.Quantum.Databases.Proof
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Board
open Common hiding Vec
open Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call Slot)
open Databases (Linked Surely)

variable {Γ : Setting} {α β σ : Type}
theorem slot_pure (a : α) : Slot (fun _ => true) 1 (pure a : Deep Γ α) := .inr ⟨pure a, trivial, rfl⟩
theorem slot_apart (z : Apart Γ) : Slot (fun _ => true) 1 (apart z) := .inr ⟨call z, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
theorem slot_stored (c : Cell Γ) : Slot (fun _ => true) 1 (stored c) := .inl ⟨c, id, rfl⟩
theorem slot_narrow (c : Cell Γ) : Slot (fun _ => true) 1 (narrow <$> stored c) := .inl ⟨c, narrow, rfl⟩
theorem slot_elim (o : Option β) {p : Deep Γ α} {f : β → Deep Γ α} (h : Slot (fun _ => true) 1 p) (h' : ∀ b, Slot (fun _ => true) 1 (f b)) :
    Slot (fun _ => true) 1 (o.elim p f) := by cases o; exacts [h, h' _]
theorem slot_salted {X : Type} (o x salt) (cell : Option B32 → Cell Γ) : Slot (fun _ => true) 1 (salted (X := X) o x salt cell) := by
  unfold salted
  cases o.filter _
  · exact slot_narrow _
  · dsimp only [Option.elim]; split_ifs; exacts [slot_pure _, slot_narrow _]
/-- A read is one query, one call of a private oracle, or a listed value. -/
theorem slot_read (g : Bench Γ) (z : Ora₃ Γ) : Slot (fun _ => true) 1 (g.read z) := by
  cases z with
  | leaf b p x salt => unfold Bench.read; dsimp only; exact slot_elim _ (slot_apart (.inl _)) fun _ => slot_salted ..
  | entries b k x salt =>
    unfold Bench.read; dsimp only; split_ifs
    · exact slot_elim _ (slot_apart (.inl _)) fun _ => slot_salted ..
    · exact slot_apart _
  | node l r => exact slot_narrow _
  | block b root t => unfold Bench.read; dsimp only; cases short b; exacts [slot_apart _, slot_narrow _]
  | tree l r => unfold Bench.read; dsimp only; cases List.findSome? _ _; exacts [slot_stored _, slot_pure _]
  | finish t q v n => unfold Bench.read; dsimp only; cases Option.filter _ _; exacts [slot_apart (.inl (.finish t q v n)), slot_apart (.inr _)]
  | degree b root => exact slot_apart _
  | mix t => exact slot_apart _
  | points t q => exact slot_apart _
variable (C : Finset (Party Γ.ρ)) (cap : ℕ)
theorem host_read (run : Uses' Γ σ) (s₀ : σ) (last : Prop → Bench Γ × σ → β) (z : Ora₃ Γ) (s) :
    (world₄ C cap run s₀ last).host (.inl z) s = (·, s) <$> s.2.1.read z := Functor.map_map ..
theorem answers (run : Uses' Γ σ) (s₀ : σ) (last : Prop → Bench Γ × σ → β) :
    (world₄ C cap run s₀ last).Answers Sum.isLeft (fun _ => true) 1 := by
  rintro (z | x) s hx
  · exact ⟨_, slot_read _ z, host_read ..⟩
  · cases hx
theorem deeply_eq (F : Extract.Front (Uses Γ) Prop (Cell Γ) (Tag Γ) Dig (Apart.Ans (Γ := Γ)) β) (𝒟 : User Γ) (E : β → Prop) :
    deeply F 𝒟 E = (Common.mean (Databases.Proof.played mark (Env.random Apart.law).answer (F.player 𝒟 ())
      (Extract.empty 𝒟.start, ∅, fun _ => none)) fun r => ind (E r.1)).toReal := by
  rw [deeply, Env.pr_eq_mean]
  exact congrArg _ ((mean_pure ..).trans (mean_lawWith_map ..))
/-- A program with writes keeps the honest pools. -/
theorem pen_faked (toils : Bool) (p : Pen Γ α) (g : Bench Γ) : Leaves (·.2.faked = g.faked) (g.pen toils p) := by
  refine leaves_serve (I := fun g' : Bench Γ => g'.faked = g.faked) ?_ p rfl
  rintro (z | ⟨z, d⟩) g' e <;> cases z <;> first | exact e | exact Hop.leaves_map _ fun _ => e | skip
  exact Hop.leaves_map _ fun _ => by dsimp only; split_ifs <;> exact e
end Glaze.Game.At228.Quantum.Argument.Board
