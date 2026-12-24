import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CountsGains
import Common.Hops.Proof.Reduction
/-! # The answer of the reduction to a call of an oracle is a value or one cell -/
noncomputable section
open Classical Finset Function Common Common.Threshold Common.Hop
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Routine
variable {G : Setup} {α : Type}
abbrev Kept (G : Setup) := (Dig → ℕ → Option (Party G)) × List ((Label × Mark × Dig × Party G) × Stream) × List (Dig × Party G × Party G × Mark) × Shelf G
def source (t : Kept G) : (x : Spot G) → Cells G x.Ans
  | .cover l y v n => ((t.1 v n).bind fun i => t.2.1.lookup (l, y, v, i)).elim (read (.base (.cover l y v n))) pure
  | .markHash v m n y => match t.1 v m, t.1 v n with
    | some j, some i => if (v, j, i, y) ∈ t.2.2.1 then read (.markHash v j i) else read (.base (.markHash v m n y))
    | _, _ => read (.base (.markHash v m n y))
  | x => t.2.2.2.ask x
/-- A value, or the answer of one cell. -/
def Single (p : Cells G α) : Prop := (∃ r, p = .ret r) ∨ ∃ (c : Cell G) (e : c.Ans = α), p = .ask c fun r => .ret (cast e r)
theorem single_read (c : Cell G) : Single (read c) := .inr ⟨c, rfl, rfl⟩
theorem single_source (t : Kept G) (x : Spot G) : Single (source t x) := by
  cases x with
  | cover l y v i => rw [source]; cases (t.1 v i).bind fun i => t.2.1.lookup (l, y, v, i); exacts [single_read _, .inl ⟨_, rfl⟩]
  | markHash v j i y => rw [source]; split <;> (try split_ifs) <;> exact single_read _
  | streams rk n =>
    show Single (t.2.2.2.ask _)
    rw [Shelf.ask]; cases List.find? _ t.2.2.2.keys with
    | none => exact single_read _
    | some z => dsimp only [Option.elim]; cases t.2.2.2.streams.lookup _; exacts [single_read _, .inl ⟨_, rfl⟩]
  | bindKey => show Single (t.2.2.2.ask _); rw [Shelf.ask]; cases List.find? _ t.2.2.2.keys <;> exact single_read _
  | bindSeed y n i c => show Single (t.2.2.2.ask _); rw [Shelf.ask]; cases t.2.2.2.seed y i c <;> exact single_read _
  | dither y rid salt i c =>
    show Single (t.2.2.2.ask _)
    rw [Shelf.ask]; cases t.2.2.2.seed y i c with
    | none => exact single_read _
    | some z =>
      dsimp only [Option.elim]; split_ifs
      · rw [Shelf.dither]; cases t.2.2.2.dithers.lookup (z, salt, c); exacts [single_read _, .inl ⟨_, rfl⟩]
      · exact single_read _
  | _ => exact single_read _
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Routine
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves
variable {G : Setup} {α : Type}
def Shape.lifted (p : Cells G α) : Under G α := p.via fun c => .ask (.inr (.inl c)) .ret
def Shape.asked {β : Type} (c : {c : Extra G // c.Ans = β}) : Under G β := .ask (Sum.inr (Sum.inr c.1)) fun r => .ret (cast c.2 r)
end MoulinMajority.Sealed.OnBytes.ChosenMoves
