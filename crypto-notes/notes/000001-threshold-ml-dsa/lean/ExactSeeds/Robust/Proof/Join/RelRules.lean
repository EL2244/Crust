import ExactSeeds.Robust.Proof.Join.Rel
/-! # The rules on items and runs do not read the numbers of batches -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Classical Finset Function Common Setup
open Engine (memory)
open Protocol (topsIn)

/-- The ask is for party `i`, and names batches below `n` only. -/
def Below {Γ : Profile} {ρ : Rule} (i : Fin Γ.N) (n : ℕ) : Robust.Ask Γ ρ → Prop
  | .verdict j b _ => j = i ∧ b < n
  | .start j r => j = i ∧ ∀ x ∈ r.attempts ++ r.gates, x.1 < n
  | .audit j l => j = i ∧ ∀ y ∈ l, ∀ x ∈ y.req.attempts ++ y.req.gates, x.1 < n
  | .closeAttempt j x | .drop j _ x => j = i ∧ x.1 < n
  | .approve j _ | .reply j .. | .closeRun j _ | .restart j => j = i
  | _ => False
/-- The ideal game holds the requests `reqs` under the numbers `φ`. -/
def Stands {Γ : Profile} {τ : Type} (φ : ℕ → ℕ) (reqs : List (BatchReq Γ.N)) (st : Robust.State Γ τ) : Prop :=
  ∀ (b : ℕ) r, reqs[b]? = some r → (∃ T ∈ st.batches[φ b]?, T.req = onBatch φ r) ∧ ∀ y ∈ r.attempts, y.1.1 ≤ b ∧ y.2.1 ≤ b
/-- The memory `p'` keeps the requests of the runs of `p`, and its closed runs. -/
def KeepsRuns {Γ : Profile} (p p' : Local Γ) : Prop := ∀ u ∈ p.runs, ∃ u' ∈ p'.runs, u'.req = u.req ∧ (u.live = false → u' = u)

/-- An ask other than a join gives one answer on both sides, and the memories stay side by side. New signed messages and given pairs have the
reasons that the rules test. -/
def RulesRenamed : Prop := ∀ (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (ρ : Rule) (H : Bytes → Out) (cap : ℕ)
    (a : Rho × Mat) (s : Pair) (Q : Type) (R : Q → Type) (φ : ℕ → ℕ) (reqs : List (BatchReq Γ.N)) (i : G.H)
    (x : Robust.Ask Γ noRule) (p : Local Γ) (st : Robust.State Γ (Held ρ)),
  Γ.Valid → Below i reqs.length x → Minds φ reqs.length p (st.party i) → Stands φ reqs st →
  (∀ b, x = .verdict i b true → ∀ T ∈ st.batches[φ b]?, T.going = true ∧ T.spoiled = false) →
  ∃ o p' o' st', rules (J := J) H a s i reqs x p = pure (o, p') ∧
    memory (G := G) (Q := Q) (R := R) ρ cap (fun z => pure (H z)) a s (onAsk φ x) st = pure (o', st') ∧
    ((o = .done ∧ o' = .done) ∨ (o = .refused ∧ o' = .refused ∧ p' = p ∧ st' = st)) ∧
    Minds φ reqs.length p' (st'.party i) ∧ KeepsRuns p p' ∧ (∀ j, j ≠ i → st'.party j = st.party j) ∧
    st'.values = st.values ∧ st'.count = st.count ∧
    (st'.batches = st.batches ∨ ∃ b pass T, x = .verdict i b pass ∧ o = .done ∧ st.batches[φ b]? = some T ∧
      st'.batches = st.batches.set (φ b) { T with passed := T.passed || pass }) ∧
    (∀ m ∈ st'.signed, m ∈ st.signed ∨ ∃ u ∈ p'.runs, u.req.msg = m ∧ i ∉ G.corrupt ∧ Quorum G.corrupt st' (onRun φ u.req)) ∧
    ∀ y ∈ st'.given, y ∈ st.given ∨ ∃ u ∈ p'.runs, ∃ c b,
      challenges (LowerBounds.Exact.fixedHash H) (a, image a.2 s) u.req u.view = pure c ∧
      u.req.step (fun b => scale (c b).2 (low (image a.2 s))) u.view = .release b ∧
      Sent G.corrupt st' (onRun φ u.req) [] ∧ y = (u.req.msg, assemble a.2 (image a.2 s) (topsIn u.view b) (c b).1 (c b).2
        (modq (st.values.nonce ((onRun φ u.req).name b)) + scale (c b).2 (modq s.1)))
/-- The same for a join of a new batch with the request `r`, which gets the number `φ reqs.length`. -/
def JoinRenamed : Prop := ∀ (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (ρ : Rule) (H : Bytes → Out) (cap : ℕ)
    (a : Rho × Mat) (s : Pair) (Q : Type) (R : Q → Type) (φ : ℕ → ℕ) (reqs : List (BatchReq Γ.N)) (i : G.H) (r : BatchReq Γ.N)
    (p : Local Γ) (st : Robust.State Γ (Held ρ)),
  Minds φ reqs.length p (st.party i) → Stands φ (reqs ++ [r]) st → (∀ b < reqs.length, φ b ≠ φ reqs.length) →
  ∃ o p' o' st', rules (J := J) H a s i (reqs ++ [r]) (.join i reqs.length) p = pure (o, p') ∧
    memory (G := G) (Q := Q) (R := R) ρ cap (fun z => pure (H z)) a s (.join i (φ reqs.length)) st = pure (o', st') ∧
    ((o = .done ∧ o' = .done ∧ Minds φ (reqs.length + 1) p' (st'.party i) ∧ p'.runs = p.runs ∧
      st' = { st with party := update st.party i (st'.party i) }) ∨ (o = .refused ∧ o' = .refused ∧ st' = st))
/-- The acts keep a memory usable. -/
def UsableStays : Prop := ∀ (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (hid : G.Streams)
    (streams : J.State → G.H → G.Streams) (A : Mat) (c : J.Calls) (st : J.State), J.Fits A → G.Fits →
  (∀ i, Usable (st.party i) ∧ ∃ φ p', Minds φ (st.party i).books.length (st.party i).mind p') →
  (∀ i ∈ G.corrupt, (st.party i).books = []) →
  Leaves (fun r : J.Answers c × J.State => ∀ i, Usable (r.2.party i)) (Setup.host H a s hid streams c st)
end ExactSeeds.Robust.Join.Proof
