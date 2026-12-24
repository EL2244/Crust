import Refine.GlazeNamed.Statement.Watched
import Refine.GlazeNamed.Argument.Statement.Exact
/-! # Proofs in the crate's bytes

In Statement/Carried a signer writes and reads proofs in a byte form φ, and it verifies them by the game's check. Here it writes
the proofs of the game's prover in the crate's bytes, and it verifies with a function V that accepts just where the proof
rebuilt from these bytes passes the game's check, as the text of the crate's verifier does on a table that reads its hash. The
adversary recoded A rewrites proofs in both directions, with at most 2^17 calls of oracles a move, and on each drawn table it
wins as often with proofs in the form φ. The rewriting parses by choice (anyOf), and calls are counted and not time. -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function
open Common (Bytes Prog Pair Dig fixed lawWith call)
open Common.KeyOnly (Public)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
open Argument (crateBytes rebuilt)
variable {Y : Setup} (φ : Form)

def Form.toCrate (π : Bytes) : Bytes := (φ.dec π).elim π crateBytes
/-- The functions X with proofs in the crate's bytes and the verifier V. -/
def Outer.recode (X : Outer) (V : Input → Bytes → Option Bool) : Outer :=
  { X with prove := fun st x r s s' => (X.prove st x r s s').map (·.map φ.toCrate), verify := V }
def Funs.recode (K : Funs Y) (V : Y.Tables → Order Y.G → Input → Bytes → Option Bool) : Funs Y := ⟨K.φ, fun g B => (K.X g B).recode K.φ (V g B)⟩
/-- V accepts just where the rebuilt proof passes the game's check on the table g, at the row of B and for block, attempt and matrix in range. -/
def Vets (g : Y.Tables) (B : Order Y.G) (V : Input → Bytes → Option Bool) : Prop := ∀ X k (r : Root Y.G) (s : FullClaim Y.G) (d : Dig) x π,
  let b : Name Y.G := (r.1, r.2.1, s.n / B.K)
  b.2.2 < 2 ^ 16 → s.n < 2 ^ 64 → s.size = B.row → (∀ i j, |s.w.rounded i j| < 2 ^ 15) →
  V (statement (Y.numbers X k B) r s (str d) (leafList x)) π = some (decide (∃ p,
    fixed (argued g) (rebuilt b s.shown (narrow d) x π) = .pure (some p) ∧ fixed (argued g) (p.check b s.shown (narrow d) x) = .pure True))

section
variable (B : Order Y.G) (p : Pool)
/-- A reply to Prove, as the text reads it, and the reply with another proof. -/
def partsOf (raw : Bytes) : Option Pool.Proved := ((Pool.readProved (Y.sizes B) (Glaze.Game.depth ⟨p.blocks, B.K⟩)).all raw).toOption
def withProof (raw : Bytes) (r : Pool.Proved) (π : Bytes) : Bytes := raw.take (raw.length - r.proof.length - 4) ++ le 4 π.length ++ π
/-- The reply of member j with its proof in the form φ, or its view alone if the bytes give no proof. -/
def rewritten (t : Toss) (b a : ℕ) (ct : Bytes) (c : Fips204.R) (sent : F) (raw : Bytes) (j : Party Y.ρ) : Above₅ Y Bytes :=
  (partsOf B p raw).elim (pure (raw.take 72)) fun r => do
    let n := b * B.K + a
    let w ← look₂ (.tossOut (cut 64 t.seed) j n)
    let s : FullClaim Y.G :=
      ⟨n, cut 64 ct, fun e => c.toList[e.val]!, w, fun e => field.symm (t.lambda e), field.symm sent, fun e => field.symm (r.links e), B.row⟩
    let π ← (rebuilt (cut 32 p.id, j, b) s.shown (cut 48 r.block) ((anyOf (leafList · = r.values)).getD 0) r.proof).via look₃
    pure (π.elim (raw.take 72) fun π => withProof raw r (φ.enc π))
/-- The request as it is passed on: Answer gets the rewritten replies. -/
def passedIn (S : Finset (Party Y.ρ)) (i : Party Y.ρ) : Request → Above₅ Y Request
  | .answer m => match p.state[blockIn m]!, p.toss, p.replies.all (m.drop 34) with
    | .proved _ _ bd a sent, some t, .ok raw => if m.length < 34 then pure (.answer m) else
      (fun v => .answer (m.take 34 ++ (across (G := Y.G) (S.erase i) fun j => le 4 (v j).length ++ v j).flatten)) <$>
        forMembers (Γ := Y.G) (S.erase i) [] fun j =>
          rewritten φ B p t (blockIn m) a bd.content (bd.picks[a]!.elim default (·.c)) (placeIn p sent j) (placeIn p raw j) j
    | _, _, _ => pure (.answer m)
  | x => pure x
/-- The reply as it is shown: a proof, which follows its length at a fixed place, is written in the crate's bytes. -/
def shownOut : Request → Bytes → Bytes
  | .prove _, out => let n := 6394 + 128 * Glaze.Game.depth ⟨p.blocks, B.K⟩; let π := φ.toCrate (out.drop (n + 4))
    out.take n ++ le 4 π.length ++ π
  | _, out => out
end
/-- Each move is passed on, between the two rewritings, and the notes follow it. -/
def recoding (k : Public) : (y : Y.Point ⊕ Move Y) → Watch Y → Above₅ Y (Replies Y y × Watch Y)
  | .inr (.send i a x), w => do
    let x' ← (w.pool i a).elim (pure x) (passedIn φ (w.order i a) · a.1 i x)
    let r ← call (R := Replies Y) (.inr (.send i a x'))
    pure (r.map fun out => (w.pool i a).elim out (shownOut φ (w.order i a) · x out), ← noting k (.inr (.send i a x')) r w)
  | y, w => do let r ← call (R := Replies Y) y; pure (r, ← noting k y r w)
/-- A program behind the rewriting. -/
def recoded {α : Type} (A : (Public × Pair) × (Party Y.ρ → Option Y.S.State) → Prog (Y.Point ⊕ Move Y) (Replies Y) α) :
    (Public × Pair) × (Party Y.ρ → Option Y.S.State) → Prog (Y.Point ⊕ Move Y) (Replies Y) α :=
  fun x => Prod.fst <$> (A x).serve (recoding φ x.1.1) {}
/-- The law of the result of a program and of the host's last state, on the tables g. -/
def played {α : Type} (K : Funs Y) (g : Y.Tables) (A : (Public × Pair) × (Party Y.ρ → Option Y.S.State) → Prog (Y.Point ⊕ Move Y) (Replies Y) α) :
    PMF (Public × α × Hosted Y) := (fixed g Y.S.setup).bind fun d =>
  (lawWith (host K g fun i => (d.2.1 i).1.1.1.1) (A (d.1, fun i => if i ∈ Y.C then some (d.2.1 i) else none)) {}).map (d.1.1, ·)

/-- **Proofs in the crate's bytes cost only calls.** -/
def Recoded : Prop := ∀ (Y : Setup) (K : Calls Y) V R, Y.ρ ∈ rows → Y.Δ.OnRows → Y.Δ.Sound R →
  (∀ g, Y.Drawn g → (∀ B, Vets g B (V g B)) → (∀ α A, played (α := α) (K.toFuns.recode V) g A = played K g (recoded K.φ A)) ∧
    ∀ A : Player Y, wins (K.toFuns.recode V) g A = wins K g (recoded K.φ A)) ∧
  ((∀ g B, Y.Drawn g → Vets g B (V g B)) → ∀ A : Player Y, chance (K.toFuns.recode V) A ≤ chance K (recoded K.φ A)) ∧
  ∀ (A : Player Y) q M, Counted₅ A q M → Counted₅ (recoded K.φ A) (q + 2 ^ 17 * M) M
/-- **The text of the crate's verifier is such a function**, on a table that reads its hash at the crate's names. -/
def Vetted : Prop := ∀ (Y : Setup) (g : Y.Tables) (B : Order Y.G) (H : Hash) tree, Y.Δ.OnRows →
  Argument.ReadsArgument (Γ := Y.G) H ⟨(two ·), named, tree⟩ B.row (argued g) → Vets g B (Argument.accepts H Argument.level192)

end Refine.Glaze.Play
