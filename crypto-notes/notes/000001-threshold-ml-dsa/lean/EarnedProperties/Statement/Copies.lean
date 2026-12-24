import RimeEarned.Statement.Any
/-! # Copies of processes and states: Lemma C1

The larger game adds three moves to the games of RimeEarned. A caller is a pair of a process and an account. The claims hold on all values of all draws and all answers
of the oracles, so they cover chosen and repeated bytes (M1). A copy of a process (M2) is fork, which takes its credits along, with one plant for each of its states. A copy
of a state into a process (M3) is plant. The process that receives a copy may be any, new or old. -/
noncomputable section
namespace EarnedProperties
open Classical Finset Function Common RimeCapped Row RimeEarned
variable {Proc Acct : Type}

/-- What the game counts at one party beside attempts and responses: the credits above zero that forks took along with each single copy of a credit, the copied states, and the
pairs of a token and an attempt that got a response. -/
structure Tale (K : ℕ) where (credits states : ℕ) (pairs : Finset (Dig × Fin K))
/-- **The count,** for att passes of Open, repeats among them, and res responses. The first clause is Lemma C1 of proofs/rime-earned-properties.md. It counts
pairs, so two responses on one attempt under one
token count once. The other clauses count responses, with a credit and in the form with no credit. -/
def Tale.Within {K : ℕ} (t : Tale K) (pr : Price) (att res : ℕ) : Prop :=
  (∀ Qa Qcp, 1 ≤ pr.D → att ≤ Qa → t.credits ≤ Qcp → #t.pairs ≤ min Qa ((Qa + Qcp * pr.C) / pr.D)) ∧
    #t.pairs ≤ res ∧ pr.D * res ≤ att + t.credits * pr.C ∧ res ≤ pr.cap * (att / K + t.states)
section
variable {K : ℕ} {U : Type} (p : Purse K U)
/-- The state h gets a copy under a new number, with the caller u and the marks of its answered attempts. -/
def planted (h : ℕ) (u : U) : Purse K U := { p with owner := p.owner ++ [u], sent := update p.sent p.owner.length (p.sent h) }
end

/-! ## One signer set -/
namespace CopiesFixed
variable {ρ : Row} (pr : Price) (D : Draws ρ) (i : Fin ρ.T) (a : Rho × Mat) (x : Pair)
inductive Move (ρ : Row) (Proc Acct : Type) | ask (m : Request ρ (Proc × Acct)) | fork (p p' : Proc) | plant (h : ℕ) (p' : Proc)
abbrev Move.Reply : Move ρ Proc Acct → Type | ask m => m.Reply D | _ => Unit
/-- The party's state and purse, the token of each state, and the counts. -/
structure World (ρ : Row) (U : Type) where (state : State ρ) (purse : Purse ρ.K U) (tokens : List Dig) (tale : Tale ρ.K)
def token : Session ρ → Dig | .committed u => u.tk | _ => 0
/-- A copy of one credit, which the games of RimeEarned allow, counts too. -/
def told {U : Type} (tokens : List Dig) (t : Tale ρ.K) : (m : Request ρ U) → m.Reply D → Tale ρ.K
  | .respond _ h js, .sent _ => { t with pairs := t.pairs ∪ (js.map (tokens.getD h 0, ·)).toFinset }
  | .copy .., _ => { t with credits := t.credits + 1 }
  | _, _ => t
def answer : (m : Move ρ Proc Acct) → World ρ (Proc × Acct) → Code D (m.Reply D × World ρ (Proc × Acct))
  | .ask m, w => (fun r => (r.1, ⟨r.2.1, r.2.2, w.tokens ++ (r.2.1.sessions.drop w.tokens.length).map token, told D w.tokens w.tale m r.1⟩)) <$>
    party pr D i a x m (w.state, w.purse)
  | .fork p p', w => pure ((), { w with
      purse.credit := fun u => if u.1 = p' then w.purse.credit (p, u.2) else w.purse.credit u
      tale.credits := w.tale.credits + {c | 0 < w.purse.credit (p, c)}.ncard })
  | .plant h p', w => pure ((), (w.purse.owner[h]?).elim w fun u =>
      ⟨{ w.state with sessions := w.state.sessions ++ [w.state.sessions.getD h .gone] }, planted w.purse h (p', u.2), w.tokens ++ [w.tokens.getD h 0],
        { w.tale with states := w.tale.states + 1 }⟩)
end CopiesFixed
/-- **Lemma C1 for one signer set,** against any caller. -/
def CountFixed : Prop := ∀ (ρ : Row) (pr : Price) (D : Draws ρ) (Proc Acct α : Type) i a x (B : Prog (CopiesFixed.Move ρ Proc Acct) (CopiesFixed.Move.Reply D) α),
  Leaves (fun r => r.2.tale.Within pr r.2.state.books.att r.2.state.books.res) (B.serve (CopiesFixed.answer pr D i a x) ⟨(start (U := Proc × Acct)).1, start.2, [], ⟨0, 0, ∅⟩⟩)

/-! ## Any signer set -/
namespace CopiesAny
open RimeCapped.Any (Party Key Checks)
open RimeEarned.AnySet (Request Purses party)
variable {G : Sharing} (pr : Price) (D : Any.Draws G) (late : Bool) (a : Rho × Mat) (key : Key G) (checks : Checks G)
inductive Move (G : Sharing) (Proc Acct : Type) | ask (m : Request G (Proc × Acct)) | fork (i : Party G) (p p' : Proc) | plant (h : ℕ) (p' : Proc)
abbrev Move.Reply : Move G Proc Acct → Type | ask m => m.Reply D | _ => Unit
structure World (G : Sharing) (U : Type) where (state : Any.State G) (purse : Purses G U) (tale : Party G → Tale G.ρ.K)
/-- The token of a state with flags. -/
def token : Any.Session G → Dig | .flagged u _ => u.tk | _ => 0
def told {U : Type} (s : Any.State G) (t : Party G → Tale G.ρ.K) : (m : Request G U) → m.Reply D → Party G → Tale G.ρ.K
  | .respond u h js, .sent _ => update t u.1 { t u.1 with pairs := (t u.1).pairs ∪ (js.map (s.sessions[h]?.elim 0 (token ·.2), ·)).toFinset }
  | .copy u _, _ => update t u.1 { t u.1 with credits := (t u.1).credits + 1 }
  | _, _ => t
def answer : (m : Move G Proc Acct) → World G (Proc × Acct) → Any.Code D (m.Reply D × World G (Proc × Acct))
  | .ask m, w => (fun r => (r.1, ⟨r.2.1, r.2.2, told D w.state w.tale m r.1⟩)) <$> party pr D late a key checks m (w.state, w.purse)
  | .fork i p p', w => pure ((), { w with
      purse.credit := fun u => if u.1 = i ∧ u.2.1 = p' then w.purse.credit (i, p, u.2.2) else w.purse.credit u
      tale := update w.tale i { w.tale i with credits := (w.tale i).credits + {c | 0 < w.purse.credit (i, p, c)}.ncard } })
  | .plant h p', w => pure ((), (do pure (← w.purse.owner[h]?, ← w.state.sessions[h]?) : Option _).elim w fun (u, v) =>
      ⟨{ w.state with sessions := w.state.sessions ++ [v] }, planted w.purse h (u.1, p', u.2.2),
        update w.tale u.1 { w.tale u.1 with states := (w.tale u.1).states + 1 }⟩)
end CopiesAny
/-- **Lemma C1 for any signer set,** at each holder, with the copies of this holder alone. -/
def CountAny : Prop := ∀ (G : Sharing) (pr : Price) (D : Any.Draws G) (Proc Acct α : Type) late a key checks
  (B : Prog (CopiesAny.Move G Proc Acct) (CopiesAny.Move.Reply D) α), Leaves (fun r => ∀ i, (r.2.tale i).Within pr (r.2.state.books i).att (r.2.state.books i).res)
    (B.serve (CopiesAny.answer pr D late a key checks) ⟨(AnySet.start (U := Proc × Acct)).1, AnySet.start.2, fun _ => ⟨0, 0, ∅⟩⟩)
end EarnedProperties
