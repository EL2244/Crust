import SeedEngine.Statement.Honest

/-! # The engine on seeds: own lists that are not sent back

The coordinator need not send a party's own lists back. The party puts them into the string itself, before it reads and hashes it.
A public rule `fill` does this. All that it reads is public, so a *layer* between the environment and either world can apply it. The
layer is part of the simulator of this form. It hands private values, entries, stores and results on and reads none of them.
The bound holds for each rule, also for one that makes all parties stop. The last claim says when an honest batch passes. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common

namespace Setting
variable (G : Setting) [G.Chosen]

/-- A rule that completes a string, from the program, the party, the round and the message that the party sent. -/
abbrev Fill := G.Program → G.H → ℕ → G.Msg → G.Str → G.Str

/-- The state of the layer: the number of salts of each party, and for each run its program, next round and last message. -/
structure Desk where
  count : G.H → ℕ
  runs : G.H → ℕ → Option (G.Program × ℕ × G.Msg)

variable {G} (X : G.Profile) (fill : G.Fill)

/-- The lists of the party stand in each completed string that it can read. -/
def Fill.Puts : Prop := ∀ P j r sent e m, X.read P (r + 1) (fill P j (r + 1) sent e) = some m →
  ∀ x, P.when x = r + 1 → P.owner x = some j → P.keep (r + 1) m x = sent x

/-- The honest parties, who complete each string before they take it. -/
def filling : (c : G.Call) → G.Real → Prog G.Hash (Hash.Ans G) (Call.Ans G c × G.Real)
  | .reply i n e entry, s =>
    match s.runs i n with
    | .live L => engine X (.reply i n (fill L.req.prog i (L.view.len + 1) L.sent e) entry) s
    | _ => engine X (.reply i n e entry) s
  | c, s => engine X c s

/-- The real world with these parties. -/
def realFilled : Env G.Call (Call.Ans G) := ⟨(real X).σ, (real X).start, under G.oracle.answer (filling X fill)⟩

/-- The layer notes what a run has sent. -/
def Desk.sent (d : G.Desk) (i : G.H) (n : ℕ) : G.Sent → G.Desk
  | .stop => d
  | .round m => { d with runs := put d.runs i n ((d.runs i n).map fun y => (y.1, y.2.1 + 1, m)) }
  | .verdict _ => { d with runs := put d.runs i n ((d.runs i n).map fun y => (y.1, y.2.1 + 1, y.2.2)) }

/-- The layer. It makes one call for each call, and changes the string of a reply only. -/
def desk : (c : G.Call) → G.Desk → Prog G.Call (Call.Ans G) (Call.Ans G c × G.Desk)
  | .draw i, d => (fun a => (a, if a.isSome then { d with count := update d.count i (d.count i + 1) } else d)) <$> call (Call.draw i)
  | .start i x priv, d =>
    (fun a => (a, if a.isSome then { d with runs := put d.runs i (d.count i) ((X.parse x).map fun y => (y.prog, 0, 0)) } else d)) <$>
      call (Call.start i x priv)
  | .join i n y entry, d => (fun a => (a, d.sent i n a)) <$> call (Call.join i n y entry)
  | .reply i n e entry, d =>
    (fun a => (a, d.sent i n a)) <$> call (Call.reply i n (((d.runs i n).map fun y => fill y.1 i y.2.1 y.2.2 e).getD e) entry)
  | c, d => (·, d) <$> call c

/-- The ideal world behind the layer. -/
def idealFilled (M : G.Program → G.Matching) : Env G.Call (Call.Ans G) :=
  (ideal X M).served (desk X fill) ⟨0, fun _ _ => none⟩

/-- The real world with parties that complete strings, behind a coordinator that cuts each string by the rule `strip`. -/
def realStripped (strip : G.Fill) : Env G.Call (Call.Ans G) := (realFilled X fill).served (desk X strip) ⟨0, fun _ _ => none⟩

/-- Each party gets the whole string back, for each reply that honest code can give and in which its lists stand. -/
def Plan.Restores (p : G.Plan) (fill strip : G.Fill) : Prop := ∀ j r m sent, 1 ≤ r → r ≤ p.prog.last → p.Writes r m →
  (∀ x, p.prog.when x = r → p.prog.owner x = some j → m x = sent x) →
    fill p.prog j r sent (strip p.prog j r sent (p.write r m)) = p.write r m

end Setting
open Setting

/-- **The test of the own lists is void.** If the rule puts the lists in place, a party takes a completed string as it would if it
compared the reply with the reply itself. -/
def FillVoids : Prop := ∀ (G : Setting) (X : G.Profile) (fill : G.Fill), fill.Puts X →
  ∀ (Q : Type) (R : Q → Type) (ask : (z : G.Hash) → Prog Q R (Hash.Ans G z)) (P : G.Program) (j : G.H) (v : G.View) (sent : G.Msg)
    (e : G.Str) (m : G.Msg),
    let e' := fill P j (v.len + 1) sent e
    X.read P (v.len + 1) e' = some m → advance ask X P j v sent e' = advance ask X P j v (P.keep (v.len + 1) m) e'

/-- **Theorem 1 with own lists that are not sent back.** The bound of `Realizes` holds for each rule `fill`. -/
def RealizesFilled : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (M : G.Program → G.Matching), X.Ok M →
  ∀ (k link : ℕ), 1 ≤ k → (∀ c ∈ X.used, k ≤ residues (G.ring c).Λ) →
  (link = 1 ∨ ∀ x y, X.parse x = some y → ¬ y.prog.Linked) →
  ∀ (fill : G.Fill) (α : Type) (A : Prog G.Call (Call.Ans G) α) (N : Counts), N.Bound A →
    statDist ((realFilled X fill).law A) ((idealFilled X fill M).law A) ≤ bound X N k link

/-- **An honest batch passes with own lists that are not sent back.** Let a preparer keep the view, so that the batch ends at a coin
that meets a node. If each party gets the whole string back, the batch of
`Statement.Honest` has the distribution that it has in the real world, for all hidden streams. So all honest targets get a result
but for the chances of a node and of a refusal. -/
def PassesFilled : Prop := ∀ (G : Setting) [G.Chosen], G.Ok → ∀ (X : G.Profile) (N : G.Matching) (p : G.Plan), p.prog.Good N X → p.Fits X →
  ∀ fill strip : G.Fill, p.lead ∈ p.prog.preparers → p.Restores fill strip →
    (∀ hid, (lawWith (realStripped X fill strip).answer (p.run X) (⟨0, fun _ _ => none⟩, Real.first hid, fun _ => none)).map Prod.fst =
      (lawWith (real X).answer (p.run X) (Real.first hid, fun _ => none)).map Prod.fst) ∧
    mean ((realStripped X fill strip).law (p.run X)) (fun r => ind (¬ ∀ j, p.Honest j → (r.2.2 j).isSome)) ≤
      p.prog.nodeChance + p.refusal X

end SeedEngine
