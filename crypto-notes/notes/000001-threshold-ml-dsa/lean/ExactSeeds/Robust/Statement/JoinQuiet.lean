import ExactSeeds.Robust.Statement.JoinGame
/-! # The robust signer with batches in rounds, once accounts and answers are simulated

This is the game of `Robust/Statement/JoinGame` with accounts and answers both simulated. A message of an account is drawn from the shape
of its statement, and an answer on a summary follows from the values on `C`, which read known streams only. No act reads the streams of
batches outside the batches. The proof of Theorem 3 in `proofs/exact-robust.md` simulates answers first, and it draws the messages of accounts only after their masks are uniform, inside
Theorem 1. So this game is no hop of that proof, and no claim leads from real seeds to it. -/
noncomputable section
namespace ExactSeeds.Robust.Join
open Classical Finset Function Common Setup
open RobustTools (Extra Checks Accounting veil)
open Engine (cells)

section Quiet
variable {Γ : Profile} {G : Engine Γ} (J : Setup Γ G)
/-- The parties, the known streams of batches, and the answers on summaries so far. -/
structure Quiet where (st : J.State) (known : Option J.Tables) (said : G.accounts.veils.Said)
def Quiet.start : Quiet J := ⟨Setup.State.start J, none, fun _ _ _ => none⟩
/-- Code that does not read the streams of batches. -/
abbrev Blind := Prog (J.extra.Call ⊕ G.Hash ⊕ J.Hash) (Two (Extra.Call.Ans J.extra) (Two Engine.Hash.Ans Setup.Hash.Ans))
variable {J}
/-- A read of the streams of batches gives a fixed value. -/
def blind : (x : J.Inner) → Blind J (J.Told x)
  | .inl (.inl c) => call (R := Two (Extra.Call.Ans J.extra) (Two Engine.Hash.Ans Setup.Hash.Ans)) (.inl c)
  | .inl (.inr _) => pure (fun _ => Classical.arbitrary _, Classical.arbitrary _)
  | .inr z => call (R := Two (Extra.Call.Ans J.extra) (Two Engine.Hash.Ans Setup.Hash.Ans)) (.inr z)
variable (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (streams : J.State → G.H → G.Streams)
/-- The parties, where messages of accounts are drawn, and answers follow from the values on `C`. All other asks read no hidden stream beside
`streams`, so the argument for these is a fixed value. -/
def quiet : (x : J.Calls) → Quiet J → Blind J (J.Answers x × Quiet J)
  | .inr (.account j l), q =>
    let p := q.st.party j
    ((fun y => (y.1.elim .refused .proved, { q with st := q.st.put j { p with notes := y.2 } })) <$>
      account oracle' (a, image a.2 s) p.books p.notes j l fun g S =>
        Checks.talk S (fun r g e => oracle' (.fold r g e)) (fun t => sample (Accounting.drawn S t)) (Checks.depth S + 2) g []).via blind
  | .inr (.answer l y), q => match q.st.known, q.known with
    | some k, some z => if l ∉ G.corrupt ∧ y.Admitted then do
        let sm : G.Dg ← (oracle' (.summary y)).via blind
        if y.j ∈ G.corrupt ∨ (q.st.party y.j).notes.signed sm then do
          let v := q.said.next y.j sm l (fun l' c => y.Δ c (hold (fun c x => if Shares.Wire.batch c x = none then k.2 l' c x else 0)
            (z.1, z.2, k.1) l', cells k.1 l' c) + veil (G.ptsK c) ((G.slotsK c).a 0) y.j (k.1.veil y.j sm c) l') (← sample (unif _))
          pure (.value v, { q with said := q.said.note y.j sm l v })
        else pure (.refused, q)
      else pure (.refused, q)
    | _, _ => pure (.refused, q)
  | .inr (.fix table marks known key), q => (fun y => (y.1, { q with st := y.2, known := some (q.known.getD (table, marks)) })) <$>
      (Setup.host H a s (Classical.arbitrary _) streams (.inr (.fix table marks known key)) q.st).via blind
  | x, q => (fun y => (y.1, { q with st := y.2 })) <$> (Setup.host H a s (Classical.arbitrary _) streams x q.st).via blind
/-- A program against these parties, for any rule on the streams that they read. -/
def plays {α : Type} (B : J.Caller α) : Prog J.extra.Call (Extra.Call.Ans J.extra) (α × J.State) :=
  aside J.laws ((fun r => (r.1, r.2.st)) <$> B.serve (quiet H a s streams) (Quiet.start J))
end Quiet

/-- The game of `JoinGame` against these parties. -/
def quietGame {Γ : Profile} {G : Engine Γ} (J : Mat → Setup Γ G) (H : Bytes → Out) (expandA : Rho → Mat) (cap : ℕ) (strong : Bool)
    (B : Forger J) : (World.plain H expandA).Prog Prop := do
  let a ← (World.plain H expandA).matrix; let s ← sample Stock.key
  let hid ← sample (unif G.Streams)
  let ((m, σ), st) ← sample ((J a.2).extra.real (J a.2).X (plays H a s (reads hid) (B (a, image a.2 s))))
  pure ((← accepts (World.plain H expandA).hash 55 (.of a (image a.2 s)) m σ) ∧ st.attempts ≤ cap ∧
    if strong then ¬ st.Given H a s m σ else ¬ st.Signed m)
end ExactSeeds.Robust.Join
