import MoulinTables.Statement.Two.Engine.Layered

/-! # The counts of the game on keys -/
noncomputable section
namespace MoulinTables.Two.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire _root_.MoulinTables.Two.Run.Frame
open Opened (Build Tally ToLate Tallied)

/-- The game on keys keeps the counts that the step to the late world asks. -/
def Tallies : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (V : Build (F.setting C C')) (L : Layers V) (N : ℕ)
  (P : KeyShown → L.Player (Bytes × Sig)) (c : Tally) (q : ℕ), (∀ w, L.Calls (P w) c q) → let A := L.play N P; let m := c.steps + p.N ^ 2
  Tallied A ⟨0, m, m, m, m⟩ c.raw m ∧ A.Calls Sum.isRight c.fn ∧
    ∀ o, A.Calls (fun | .inl (.inl (.inl y)) => V.O.mark o y | _ => false) (if o then c.e else c.d)

end MoulinTables.Two.Run
