import ExactSeeds.SlotBatch.Proof.Joined.Rel
/-! # The rules on items and runs do not read the numbers of batches -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SlotRuns.Engine (memory)
open Protocol (Local Started challenges topsIn)

/-- The ask is for party `i`, and names batches below `n` only. -/
def Below {N : ℕ} {ρ : Rule} (i : Fin N) (n : ℕ) : Protocol.Ask N ρ → Prop
  | .verdict j b _ => j = i ∧ b < n
  | .start j r => j = i ∧ ∀ x ∈ r.attempts ++ r.gates, x.1 < n
  | .closeAttempt j x | .drop j _ x => j = i ∧ x.1 < n
  | .approve j _ | .approved j _ | .reply j .. | .closeRun j _ | .restart j => j = i
  | _ => False
/-- The ideal game holds the requests `reqs` under the numbers `φ`. -/
def Holds {N : ℕ} {τ : Type} (φ : ℕ → ℕ) (reqs : List (BatchReq N)) (st : Protocol.State N τ) : Prop :=
  ∀ (b : ℕ) r, reqs[b]? = some r → (∃ T ∈ st.batches[φ b]?, T.req = onBatch φ r) ∧ ∀ y ∈ r.attempts, y.1.1 ≤ b ∧ y.2.1 ≤ b
/-- The memory `p'` keeps the requests of the runs of `p`, and its closed runs. -/
def KeepsRuns {N : ℕ} (p p' : Local N) : Prop :=
  ∀ u ∈ p.runs, ∃ u' ∈ p'.runs, u'.req = u.req ∧ (u.live = false → u' = u) ∧ (u.sent = true → u'.sent = true)
/-- A run of `p` on the message and sets of `r` has passed the round of approval, if there is one. -/
def Tested (Γ : Profile) (p : Local Γ.N) (r : RunReq Γ.N) : Prop :=
  Γ.approval → ∃ u ∈ p.runs, u.sent = true ∧ (u.req.msg, u.req.O, u.req.S) = (r.msg, r.O, r.S)

/-- An ask other than a join gives one answer on both sides, and the memories stay side by side. New signed messages and given
pairs have the reasons that the rules test. -/
def RulesRenamed : Prop := ∀ (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (ρ : Rule) (H : Bytes → Out) (C : Finset G.H) (cap : ℕ)
    (a : Rho × Mat) (s : Pair) (Q : Type) (R : Q → Type) (φ : ℕ → ℕ) (reqs : List (BatchReq Γ.N)) (i : G.H)
    (x : Protocol.Ask Γ.N noRule) (p : Local Γ.N) (st : Protocol.State Γ.N (Held ρ)),
  Γ.Valid → Below i reqs.length x → Minds φ reqs.length p (st.party i) → Holds φ reqs st →
  (∀ u ∈ p.runs, u.req.S ⊆ u.req.O ∧ #u.req.S = Γ.approvers ∧ (u.sent = false → Γ.approval = true)) →
  (∀ b, x = .verdict i b true → ∀ T ∈ st.batches[φ b]?, T.going = true ∧ T.spoiled = false) →
  ∃ o p' o' st', rules (J := J) H C a s i reqs x p = pure (o, p') ∧
    memory (G := G) (Q := Q) (R := R) ρ C cap (fun z => pure (H z)) a s (onAsk φ x) st = pure (o', st') ∧
    ((o = .done ∧ o' = .done) ∨ (o = .refused ∧ o' = .refused ∧ p' = p ∧ st' = st)) ∧
    Minds φ reqs.length p' (st'.party i) ∧ KeepsRuns p p' ∧ (∀ j, j ≠ i → st'.party j = st.party j) ∧
    st'.values = st.values ∧ st'.count = st.count ∧
    (st'.batches = st.batches ∨ ∃ b pass T, x = .verdict i b pass ∧ o = .done ∧ st.batches[φ b]? = some T ∧
      st'.batches = st.batches.set (φ b) { T with passed := T.passed || pass }) ∧
    (∀ m ∈ st'.signed, m ∈ st.signed ∨ ∃ r : RunReq Γ.N, r.msg = m ∧ r.S ⊆ r.O ∧ #r.S = Γ.approvers ∧
      Started Γ C st' (if Γ.fixed then r.S else r.O) r ∧ Tested Γ p' r) ∧
    ∀ y ∈ st'.given, y ∈ st.given ∨ ∃ u ∈ p'.runs, ∃ c b,
      challenges Γ (LowerBounds.Exact.fixedHash H) (a, image a.2 s) u.req u.view = pure c ∧
      step Γ u.req (fun b => scale (c b).2 (low (image a.2 s))) u.view = .release b ∧
      Started Γ C st' u.req.O (onRun φ u.req) ∧ y = (u.req.msg, assemble a.2 (image a.2 s) (topsIn u.view b) (c b).1 (c b).2
        (modq (st.values.nonce ((onRun φ u.req).attempts.getD b default)) + scale (c b).2 (modq s.1)))
/-- The same for a join of a new batch with the request `r`, which gets the number `φ reqs.length`. -/
def JoinRenamed : Prop := ∀ (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (ρ : Rule) (H : Bytes → Out) (C : Finset G.H) (cap : ℕ)
    (a : Rho × Mat) (s : Pair) (Q : Type) (R : Q → Type) (φ : ℕ → ℕ) (reqs : List (BatchReq Γ.N)) (i : G.H) (r : BatchReq Γ.N)
    (p : Local Γ.N) (st : Protocol.State Γ.N (Held ρ)),
  Minds φ reqs.length p (st.party i) → Holds φ (reqs ++ [r]) st → (∀ b < reqs.length, φ b ≠ φ reqs.length) →
  ∃ o p' o' st', rules (J := J) H C a s i (reqs ++ [r]) (.join i reqs.length) p = pure (o, p') ∧
    memory (G := G) (Q := Q) (R := R) ρ C cap (fun z => pure (H z)) a s (.join i (φ reqs.length)) st = pure (o', st') ∧
    ((o = .done ∧ o' = .done ∧ Minds φ (reqs.length + 1) p' (st'.party i) ∧ p'.runs = p.runs ∧
      st' = { st with party := update st.party i (st'.party i) }) ∨ (o = .refused ∧ o' = .refused ∧ st' = st))
/-- The rules keep a memory usable: single asks on items and runs, a join, and the end of a batch with the asks that follow it. -/
def UsableStays : Prop := ∀ (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (H : Bytes → Out) (C : Finset G.H) (a : Rho × Mat)
    (s : Pair) (streams : J.State → G.H → G.Streams) (A : Mat) (k : ℕ) (c : J.Calls) (st : J.State), J.Fits A C k →
  (∀ i, Usable (st.party i) ∧ ∃ φ p', Minds φ (st.party i).books.length (st.party i).mind p') →
  (∀ i ∈ C, (st.party i).books = []) →
  Leaves (fun r : J.Answers c × J.State => ∀ i, Usable (r.2.party i)) (host H C a s streams c st)
end ExactSeeds.SlotBatch.Joined.Proof
