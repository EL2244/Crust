import Glaze.Game.Quantum.At228.Quantum.Proof.Argument.Agreed.Tools
import Quantum.Extract.Proof.ExactFront
/-! # The board rarely differs: one oracle call makes one call below -/
namespace Glaze.Game.At228.Argument
export Glaze.Game.Argument (Able Single Takes binds notes upTo)
end Glaze.Game.At228.Argument
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (own short)
end Glaze.Game.At228.Quantum
noncomputable section
namespace Glaze.Game.At228.Quantum.Argument.Agree
open Common hiding Vec
open Common.Threshold Polynomial Function Classical _root_.Quantum
open _root_.Quantum.Extract (Call DB first Slot beside lift)
open Finset hiding image
open At228.Argument (Able binds upTo Takes notes IsChallenge tested HidesRow gaps agreeing colsOf Leads Single Runs)
open scoped ENNReal
variable {Γ : Setting} {α : Type}

/-- The code makes one query of the database, no call, or one call of a private oracle, which is a challenge only if `ch` holds. -/
inductive OneRead (ch : Prop) : Deep Γ α → Prop
  | stored (c) (f : Dig → α) : OneRead ch (f <$> stored c)
  | known (a : α) : OneRead ch (pure a)
  | apart (y : Apart Γ) (f : y.Ans → α) : (∀ z, y = .inl z → IsChallenge z → ch) → OneRead ch (f <$> apart y)
theorem oneRead_salted {X : Type} {ch : Prop} (o : Option (B32 × X × Dig)) (x salt) (cell : Option B32 → Cell Γ) :
    OneRead ch (salted o x salt cell) := by
  unfold salted
  generalize Option.filter _ o = o'
  rcases o' with _ | y
  · exact .stored _ _
  · simp only [Option.elim_some]; split; exacts [.known _, .stored _ _]
theorem oneRead_read (g : Bench Γ) (z : Ora₃ Γ) : OneRead (IsChallenge z) (g.read z) := by
  have own (z : Ora₃ Γ) : OneRead (α := z.Ans) (IsChallenge z) (apart (.inl z)) :=
    .apart (.inl z) id fun _ e h => Sum.inl.inj e ▸ h
  cases z with
  | leaf b p x salt => simp only [Bench.read]; cases short b; exacts [own (.leaf ..), by rw [Option.elim_some]; exact oneRead_salted ..]
  | entries b k x salt =>
    simp only [Bench.read]; split
    · cases short b; exacts [own (.entries ..), by rw [Option.elim_some]; exact oneRead_salted ..]
    · exact own (.entries ..)
  | node l r => exact .stored _ _
  | block b root t => simp only [Bench.read]; cases short b; exacts [own (.block ..), .stored _ _]
  | tree l r => simp only [Bench.read]; cases (List.range 18).findSome? (g.path · (l, r)); exacts [.stored _ id, .known _]
  | finish t q v n =>
    simp only [Bench.read]
    generalize Option.filter _ (g.toil t.1) = o
    cases o; exacts [own (.finish ..), .apart (.inr _) id fun _ e => nomatch e]
  | degree b root => exact own (.degree ..)
  | mix t => exact own (.mix ..)
  | points t q => exact own (.points ..)
theorem OneRead.slot {ch : Prop} {p : Deep Γ α} (h : OneRead ch p) : Slot Want.isApart 1 (up p) := by
  cases h with
  | stored c f => exact .inl ⟨c, f, rfl⟩
  | known a => exact .inr ⟨.ret a, trivial, rfl⟩
  | apart y f _ => exact .inr ⟨.ask (.apart y) fun w => .ret (f w.1), ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩
theorem ahead_answers (C : Finset (Party Γ.ρ)) (cap : ℕ) : (ahead C cap).Answers Sum.isLeft Want.isApart 1 := by
  rintro (z | x) s h
  · exact ⟨_, (oneRead_read s.2.1 z).slot, Functor.map_map ..⟩
  · cases h

end Glaze.Game.At228.Quantum.Argument.Agree
