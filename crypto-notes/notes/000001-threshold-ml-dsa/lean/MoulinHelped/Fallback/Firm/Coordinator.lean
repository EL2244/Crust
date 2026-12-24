import MoulinHelped.Fallback.Coordinator
/-! # An honest coordinator with a firm limit

This is the coordinator of Fallback/Coordinator with one change: it takes all helpers as reachable at each request, whatever the
cheaters say. So from the limit on it runs six rounds, and a helper that has left is silent there. -/
open Common Moulin
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback.Firm
open Classical Finset Shared.Games Moulin.Proof Common Correct
variable {G : Setup} (t : Task G) (b : BatchSeen G)

/-- At most n online phases on a ready batch. -/
def phases (i : Party G) (S : Finset (Party G)) (c : Party G → ℕ) : ℕ → ReadyBatch → Bool → Memory G →
    Coordinator G ((Option (Finding G) × Bool) × Memory G)
  | 0, _, signed, M => pure ((none, signed), M)
  | n + 1, p, signed, M => do
    let a ← askCorrupt {}
    let some (ts, m) := a.request.filter fun y => y.1 ≠ [] ∧ y.1.Pairwise (· < ·) ∧ ∀ τ ∈ y.1, p.image τ ≠ none | pure ((none, signed), M)
    let k := allows M.limit M.log m ts.length true
    let ts := if k = 0 then ts else ts.take k
    let (y, v) : Option (Finding G) × (ℕ → Phase G) ← if k = 0 then
        (fun r => (r.getLeft?, b.six ts m (r.getRight?.elim [] (·.2.2)))) <$>
          seenAfterCommit t i S (signing t i p ts m) {} (fun j => move (.online (.sign (c j) ts m))) true true c none
      else (fun r => (r.1, b.four ts m r.2)) <$>
        seenFourRounds t i S b.held (fastSigning t i p ts m) {} (fun j => move (.online (.fastSign (c j) ts m (sharedPad t a j)))) true c
    let spent (s : ℕ) : Log := ⟨m, k ≠ 0, true, y.isSome, #(t.parties \ t.signers), ts.length, s⟩ :: M.log
    if y.isSome then return ((y, signed), { M with log := spent 0 })
    let s ← oracles (validSignatures v)
    phases i S c n { p with image := fun τ => if τ ∈ ts then none else p.image τ } (signed ∨ 0 < s)
      { M with log := spent s, ended := if k = 0 then (v, s) :: M.ended else M.ended, short := if k = 0 then M.short else (v, s) :: M.short }
/-- One batch with its phases. -/
def batch (S : List (Party G)) (i : Party G) (key : KeyInfo) (K : Size) (n : ℕ) (M : Memory G) :
    Coordinator G ((Option (Finding G) × Bool) × Memory G) := do
  let t : Task G := .batch S.toFinset key K
  let y ← coordBeforeCommit t key (t.plan.party t i) {} {} 0
  let .inr (κ, h, c) := y | pure ((y.getLeft?, false), M)
  let v := h.rounds.getLast?.elim {} (·.2); let word := h.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word)
  match ← seenAfterCommit t.afterCommit i t.parties (openMaskedKey t.afterCommit i key word κ.revealed) v
      (fun j => move (.reply (c j) v.broadcast (v.priv j))) true false c none with
  | .inr (some p, c, l) => phases t.afterCommit ⟨t, key, h, l, κ.revealed⟩ i t.parties c n p false M
  | y => pure ((y.getLeft?, false), M)
/-- At most n batches under one selector. -/
def lifetime (key : KeyInfo) (K : ℕ) : ℕ → Selector G → Memory G → Coordinator G ((Selector G × List (List (Party G) × Finding G)) × Memory G)
  | 0, p, M => pure ((p, []), M)
  | n + 1, p, M => do
    let a ← askCorrupt {}
    let (p, some (i :: W)) := p.pick key.committee a.search | pure ((p, []), M)
    let (S, k, w) := p.widen key.committee (i :: W)
    let ((y, signed), M) ← batch S i key ⟨if p.failed then 4 else K, k, w, chosenSigners key.committee (i :: W) a.signers⟩ n M
    let p := if signed then { p with failed := false } else p
    let ((p', l), M) ← lifetime key K n (y.elim p (p.note key.committee (i :: W))) M
    pure ((p', (y.map fun y => (if y.misfit.isSome then i :: W else S, y)).toList ++ l), M)
/-- This coordinator with the cheaters, as an adversary of the game, for at most n batches and with a limit. -/
def beside (B : Cheaters G) (n limit : ℕ) : Adversary G (RunSummary G × Memory G) := fun _ =>
  let p : Coordinator G _ := do let a ← askCorrupt {}; pure (a.key, ← lifetime a.key (if a.attempts ∈ [8, 12, 16, 20, 24, 28, 32] then a.attempts else 4) n {} { limit })
  (fun y => ((y.1.1.1, y.1.1.2.1.1, y.1.1.2.1.2, y.1.2.missed), y.1.1.2.2)) <$>
    (p.run {}).serve (fun | .inl x, s => (·, s) <$> call x | .inr x, s => B.act x s) B.first
end MoulinHelped.Fallback.Firm
