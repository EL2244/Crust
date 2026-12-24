import ExactSeeds.Robust.Statement.JoinParties
/-! # The robust signer with batches in rounds: what the game reads at the end, and the game

Signed messages and given pairs are read on the last state. The count of attempts also holds batches whose Join fails. No party
tests the cap on attempts, and a forger that passes it loses. -/
noncomputable section
namespace ExactSeeds.Robust.Join
open Classical Finset Function Common
open RobustTools (Extra)
open Engine (Seen)
open Protocol (topsIn)
open scoped BigOperators

namespace Setup
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (st : J.State)
/-- Party `j` has started a run on the request `r`, which is `x` in its own numbers, with any layouts. -/
def State.Ran (j : G.H) (r : G.Named) (x : Request Γ) : Prop :=
  (∃ u ∈ (st.party j).mind.runs, u.req = x) ∧ (mem (ρ := noRule) (st.party j).books Notes.start).naming x r.lays = r
/-- `2f + 1` members of an online set are corrupt or have started one request for `m`, and one of them is honest. -/
def State.Signed (m : Bytes) : Prop := ∃ r : G.Named, r.msg = m ∧ 2 * Γ.f + 1 ≤ #{j ∈ r.O | j ∈ G.corrupt ∨ ∃ x, st.Ran j r x} ∧
  ∃ j ∉ G.corrupt, ∃ x, st.Ran j r x
/-- The point of a party on `y + c s₁`, from its points `w`, for the attempt at position `b` of its request `x`. -/
def response (books : List J.Book) (A : Mat) (w : G.Wires) (x : Request Γ) (b : ℕ) (c : Chal) (k : Fin (5 * 256)) : Fq :=
  Seen.line A { ((mem (ρ := noRule) books Notes.start).first x [] (Classical.arbitrary _)).seen b with c := c }
    ⟨(w · · (x.slot b)), 0⟩ .long (.release k)
/-- An honest party has entered Release for the pair. The response is the value that the points of the honest online parties fix, so all of
these must have started the request. -/
def State.Given (m : Bytes) (σ : Sig) : Prop :=
  ∃ i ∉ G.corrupt, ∃ u ∈ (st.party i).mind.runs, ∃ (c : ℕ → Bytes × Chal) (b : ℕ) (x : G.H → Request Γ) (l : List G.Lay),
    let t := image a.2 s
    let P := u.req.O \ G.corrupt
    u.req.msg = m ∧ challenges (LowerBounds.Exact.fixedHash H) (a, t) u.req u.view = pure c ∧
    u.req.step (fun b => scale (c b).2 (low t)) u.view = .release b ∧
    (∀ j ∈ P, st.Ran j ((mem (ρ := noRule) (st.party i).books Notes.start).naming u.req l) (x j)) ∧
    σ = assemble a.2 t (topsIn u.view b) (c b).1 (c b).2 fun k => G.slotsQ.decode P
      (fun j => response (st.party j).books a.2 (points (st.party j).books (st.key a s j)) (x j) b (c b).2 k) (u.req.slot b)
/-- The number of attempts of batches that went on, which are those that all honest preparers have joined. -/
def State.attempts : ℕ :=
  ∑ x ∈ univ.biUnion fun j => ((st.party j).books.map (·.x)).toFinset, (J.order x).elim 0 fun y =>
    if ∀ j ∈ J.preparers y \ G.corrupt, ∃ B ∈ (st.party j).books, B.x = x then y.r.attempts.length else 0

variable (J) in
/-- A program that calls the oracles, or acts as the coordinator, the network and the corrupt parties. -/
abbrev Caller := Prog J.Calls J.Answers
/-- The streams that party `i` reads in runs: hidden ones from `hid`, and the known ones. -/
def reads (hid : G.Streams) (st : J.State) (i : G.H) : G.Streams := labelled (st.party i).books (hid.mix (st.known.elim hid (·.1)))
variable (J) in
/-- The laws of the oracles of runs and of accounts. -/
def laws : (z : G.Hash ⊕ J.Hash) → PMF (Two Engine.Hash.Ans Hash.Ans z) | .inl z => G.uniform z | .inr z => J.uniform z
variable (J) in
/-- The parties of batches on uniform hidden streams, as in `Extra.real`, with one more call that gives the streams. -/
def batches {α : Type} (p : Prog (J.extra.Call ⊕ Unit) (Two (Extra.Call.Ans J.extra) fun _ => J.Tables) α) : PMF α :=
  let hash (z : J.E.Hash) := call (R := Two (SeedEngine.Setting.Hash.Ans J.E) fun _ : J.extra.Hash => J.E.Dg) (.inl z)
  (unif (J.E.Table × J.extra.Marks)).bind fun t => (J.extra.beside J.E.oracle).law <| Prod.fst <$> p.serve (fun
    | .inl c, x => Extra.front J.X hash (fun z => call (R := Two (SeedEngine.Setting.Hash.Ans J.E) fun _ => J.E.Dg) (.inr z))
        (Extra.parties J.X hash) False c x
    | .inr _, x => pure ((x.2.table, x.2.marks), x))
    (.start, ⟨t, none, 0, fun _ => none, fun _ _ => none, fun _ _ => none, fun _ _ _ _ => none⟩)
/-- A program against the parties. It gives the result and the last state. -/
def play {α : Type} (B : J.Caller α) : PMF (α × J.State) :=
  (unif G.Streams).bind fun hid => J.batches (aside J.laws (B.serve (host H a s hid (reads hid)) (State.start J)))
end Setup

section Game
variable {Γ : Profile} {G : Engine Γ} (J : Mat → Setup Γ G) (H : Bytes → Out) (expandA : Rho → Mat)
/-- A forger gets the seed, the matrix and all of `t`. The programs of batches depend on the matrix. -/
abbrev Forger := (pk : Online.Key) → (J pk.1.2).Caller (Bytes × Sig)
/-- The forger wins if at most `cap` attempts went on, with a signature that the stock verifier accepts, on a message that is not signed
(ordinary game), or with a pair that was not given (strong game). -/
def game (cap : ℕ) (strong : Bool) (B : Forger J) : (World.plain H expandA).Prog Prop := do
  let a ← (World.plain H expandA).matrix; let s ← sample Stock.key
  let ((m, σ), st) ← sample (Setup.play H a s (B (a, image a.2 s)))
  pure ((← accepts (World.plain H expandA).hash 55 (.of a (image a.2 s)) m σ) ∧ st.attempts ≤ cap ∧
    if strong then ¬ st.Given H a s m σ else ¬ st.Signed m)
end Game
end ExactSeeds.Robust.Join
