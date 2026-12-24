import RobustTables.Statement.Run.Game

/-! # The run for `u`: the replies of an honest coordinator, and true entries

The coordinator forms each reply from the messages of all preparers. A view is *served* if each of its replies was formed so, from the messages that the code of the
parties gives. The digests and the coins of a served view are free. -/
noncomputable section
namespace RobustTables.Witness.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Firm.Course
open RobustTools (Wording Tallying Committing holding)
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁]

/-- The reply after `n` earlier ones, from the messages `m`: the decoded `e_u` with the set `K`, and then the sums at levels and at Open. -/
def collect (Y : X.Course) (b : Name) (n : ℕ) (K : Finset Name) (m : p.Party → Y.Msg) : Y.Reply :=
  if n = 0 then .first (fun a c => X.R.pr₁ (Y.slots₁.decode (X.crew b) (fun j => m j (.inl (Y.group a, c))) (Y.slotOf a))) K
  else if n ≤ ((Y.blocks b).getD []).length then .level fun i => ∑ j ∈ X.crew b, m j (.inr (.inl i))
  else .opened fun s => ∑ j ∈ X.crew b, m j (.inr (.inr s))
variable (C : Finset p.Party) (U : Sets p.Party p.f) (G : Y.Ground) (b : Name)
/-- The message of `j` on the view `u`, with the hidden streams `w` of words. -/
def message (w : (Y.words C).Table) (u : Y.Sight) (j : p.Party) : Y.Msg := Wording.real w (u.sending C U.1 G b j)
/-- The entry of `j` in the tally on the view `u`, with the hidden streams and pieces `t`. -/
def entered (t : (Y.tallying C).Table) (u : Y.Sight) (j : p.Party) : (Y.tallying C).Entry :=
  Tallying.real t (.enter u.last j ⟨X.crew b, univ, u.name⟩ (u.entering C G b j U))
/-- The views whose replies were formed from the true messages. -/
inductive Served (w : (Y.words C).Table) : Y.Sight → Prop
  | start (g g' : Y.Dg) : Served w ⟨g, g', []⟩
  | reply {u : Y.Sight} (K : Finset Name) (g : Y.Dg) (z : Y.Coins) : Served w u → u.said.length < Sight.rounds Y b → K ⊆ (X.attempts b).toFinset →
      Served w { u with last := g, said := u.said ++ [(collect Y b u.said.length K (message C U G b w u), z)] }
/-- The true `e_u = u - r` of an attempt. -/
def trueReply (v : Under) (a : Name) : Fin 256 → Short := (fun c => (product (v.x a) v.s c : Short)) - v.r a

end RobustTables.Witness.Run
