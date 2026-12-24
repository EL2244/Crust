import Refine.OgiveGame.Statement
/-! # Witnesses: the games are played -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Common
open _root_.Ogive (Ora)

/-- Each move in turn has an outcome of the host in which ok holds of the reply. -/
def Served {Q σ : Type} {R : Q → Type} (host : (y : Q) → σ → PMF (R y × σ)) (ok : (y : Q) → R y → Prop) : List Q → σ → Prop
  | [], _ => True
  | y :: l, s => ∃ r ∈ (host y s).support, ok y r.1 ∧ Served host ok l r.2
/-- A request to a keeper, or Toss, has a reply. -/
def Three.Answered {Y : Three.Setup} : (y : Ora .three Y.Γ ⊕ Three.Move Y) → Three.Reply Y y → Prop
  | .inr (.send ..), r => r.isSome | _, _ => True
def Pairs.Answered {slots : Bool} {Y : Pairs.Setup slots} : (y : Ora (.pairs slots) Y.Γ ⊕ Pairs.Move Y) → Pairs.Reply Y y → Prop
  | .inr (.send ..), r | .inr (.toss ..), r => r.isSome | _, _ => True
/-- **One of three signers answers each step.** At each fitting setup with room for a pool, on some table, an honest party keeps a pool and answers Commit, Open, Take,
List, Score, Release and Reclaim. In the proof key and matrix are zero, the hash of FIPS 204 is constant, the block has one attempt, and the requests are made
from the table for this party alone, so it is no honest session and no signature is shown. -/
def Three.Played : Prop := ∀ (Y : Three.Setup) (K : Calls Y), Y.Fit → 16 ≤ Y.Qa → ∃ g a, ∃ x ∈ Y.Γ.D.piece.support, Drawn g ∧
  ∃ S pid named i, ∃ b : ℕ → Bytes, Served (Three.host K g a x) Three.Answered
    (([Three.Move.deal 0, .pool S 16 16, .toss pid named, .keep i pid] ++ [Request.commit (b 0), .open (b 1), .take (b 2), .list (b 3) Y.did Y.gid (i + 1) (seats S) [] [],
      .score (b 4), .release (b 5), .reclaim (b 6)].map (Three.Move.send i)).map .inr) ⟨.start, Three.keepers a 0 0, []⟩
/-- **A party of two pairs answers each step,** in both forms and with room for one attempt: Toss, Commit, Open, Take, List, Flags and Call. The proof is made in the same way, and the coins of the
test are zero. -/
def Pairs.Played : Prop := ∀ slots (Y : Pairs.Setup slots) (K : Calls Y), Y.Fit → 1 ≤ Y.Qa → ∃ g a, ∃ x ∈ Y.Γ.D.piece.support, Drawn g ∧
  ∃ S i, ∃ b : ℕ → Bytes, Served (Pairs.host K g a x) Pairs.Answered
    (([Pairs.Move.deal 0, .toss i (b 0), .join 0 (b 1)] ++ [Request.commit (b 2), .open (b 3), .take (b 4), .list (b 5) Y.did Y.gid (i + 1) S [] [], .flags (b 6),
      .call (b 7)].map (Pairs.Move.send i)).map .inr) ⟨.start, [], ∅, Pairs.keepers a 0 0, []⟩
/-- **Control: a win beside an answered list.** Among three signers a player wins on opened lists with a message on whose list one honest party replied, to List
or help, and at T = 2 this run is no win on approvals. The proof is made as that of Three.Played. -/
def Three.Wider : Prop := ∀ (Y : Three.Setup) (K : Calls Y), Y.Fit → 16 ≤ Y.Qa → ∃ g A, Drawn g ∧ 0 < Three.wins K g .opened A ∧
  ∃ r ∈ (lawWith (Three.host K g (0, 0) (some 0)) (A (0, 0)) ⟨.start, Three.keepers (0, 0) 0 0, []⟩).support, (∃ e ∈ r.2.log, e.2.msg = r.1.1) ∧
    (∃ s ∈ r.2.σ.key, Wins .opened g (.of (0, 0) (Ogive.Three.vector 0 s)) r.2.log r.1) ∧ (Y.T = 2 → ¬ Goal.New r.2.log r.1.1 .approvals)
end Refine.Ogive.Play
