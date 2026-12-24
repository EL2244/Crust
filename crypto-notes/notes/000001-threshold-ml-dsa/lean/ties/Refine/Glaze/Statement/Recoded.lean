import Refine.Glaze.Statement.Reasons
import Refine.GlazeProof.Statement.Exact
/-! # Proofs in the crate's bytes

In Statement/Carried a signer writes and reads proofs in a byte form φ, and it verifies them by the game's check. Here it writes
the proofs of the game's prover in the crate's bytes, and it verifies with a function V that gives the verdict of the crate's
verifier, as Refine.Glaze.Argument.Verdict shows for a table that reads the hash. The adversary recoded A rewrites proofs in
both directions and finds the reasons as mute does, with at most 2^23 calls of oracles a move, and on each drawn table it wins as
often with proofs in the form φ and no reasons. The tables are typed, the rewriting parses by choice (anyOf), the claim holds for
any encoder and gives no bound, and Statement/InBytes and Statement/Crate state the bounds. V is fixed for one table, and calls are counted
and not time. Refine.Glaze.Argument.Welcomes says that the crate's verifier accepts the proofs of the game's prover, unless its work runs out of its 2^20 tries. -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function
open Common (Bytes Prog Pair Dig fixed call)
open Common.KeyOnly (Public)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
open Argument (crateBytes rebuilt)
variable {Y : Setup} (φ : Form)

def Form.toCrate (π : Bytes) : Bytes := (φ.dec π).elim π crateBytes
/-- The functions X with proofs in the crate's bytes and the verifier V, which reads the signers' hash. -/
def Outer.recode (X : Outer) (V : Hash → Input → Bytes → Option Bool) : Outer :=
  { X with prove := fun st x r s s' => (X.prove st x r s s').map (·.map φ.toCrate), verify := V }
def Funs.recode (K : Funs Y) (V : Hash → Input → Bytes → Option Bool) : Funs Y := ⟨K.φ, fun g B => (K.X g B).recode K.φ V⟩
/-- V accepts just where the rebuilt proof passes the game's check on the table g, for block, attempt and matrix in range. -/
def Vets (g : Y.Tables) (V : Input → Bytes → Option Bool) : Prop := ∀ X k (r : Root Y.G) (s : FullClaim Y.G) (d : Dig) x B,
  let b : Name Y.G := (r.1, r.2.1, s.n / Y.ρ.K)
  b.2.2 < 2 ^ 16 → s.n < 2 ^ 64 → (∀ i j, |s.w.rounded i j| < 2 ^ 15) →
  V (statement (Y.numbers X k) r s (str d) (leafList x)) B = some (decide (∃ π,
    fixed (argued g) (rebuilt b s.shown (narrow d) x B) = .pure (some π) ∧ fixed (argued g) (π.check b s.shown (narrow d) x) = .pure True))

/-- A reply to Prove, as the text reads it, and the reply with another proof. -/
def partsOf (p : Pool) (raw : Bytes) : Option Pool.Proved :=
  ((Pool.readProved Y.sizes (Glaze.Game.depth Y.G p.blocks)).all raw).toOption
def withProof (raw : Bytes) (r : Pool.Proved) (π : Bytes) : Bytes := raw.take (raw.length - r.proof.length - 4) ++ le 4 π.length ++ π
/-- The reply of member j with its proof in the form φ, or its view alone if the bytes give no proof. -/
def rewritten (p : Pool) (t : Toss) (b a : ℕ) (ct : Bytes) (c : Fips204.R) (sent : F) (raw : Bytes) (j : Party Y.ρ) : Above₅ Y Bytes :=
  (partsOf (Y := Y) p raw).elim (pure (raw.take 72)) fun r => do
    let n := b * Y.ρ.K + a
    let w ← look₂ (.tossOut (cut 64 t.seed) j n)
    let s : FullClaim Y.G :=
      ⟨n, cut 64 ct, fun e => c.toList[e.val]!, w, fun e => field.symm (t.lambda e), field.symm sent, fun e => field.symm (r.links e)⟩
    let π ← (rebuilt (cut 32 p.id, j, b) s.shown (cut 48 r.block) ((anyOf (leafList · = r.values)).getD 0) r.proof).via fun z =>
      look (.inl (.inr (.inr z)))
    pure (π.elim (raw.take 72) fun π => withProof raw r (φ.enc π))
/-- The request as it is passed on: Answer gets the rewritten replies. -/
def passedIn (S : Finset (Party Y.ρ)) (i : Party Y.ρ) (p : Pool) : Request → Above₅ Y Request
  | .answer m => match p.state[blockIn m]!, p.toss, p.replies.all (m.drop 34) with
    | .proved _ _ bd a sent, some t, .ok raw => if m.length < 34 then pure (.answer m) else
      (fun v => .answer (m.take 34 ++ (across (G := Y.G) (S.erase i) fun j => le 4 (v j).length ++ v j).flatten)) <$>
        forMembers (Γ := Y.G) (S.erase i) [] fun j =>
          rewritten φ p t (blockIn m) a bd.content (bd.picks[a]!.elim default (·.c)) (placeIn p sent j) (placeIn p raw j) j
    | _, _, _ => pure (.answer m)
  | x => pure x
/-- The reply as it is shown: a proof, which follows its length at a fixed place, is written in the crate's bytes. -/
def shownOut (p : Pool) : Request → Bytes → Bytes
  | .prove _, out => let n := 6394 + 128 * Glaze.Game.depth Y.G p.blocks; let π := φ.toCrate (out.drop (n + 4))
    out.take n ++ le 4 π.length ++ π
  | _, out => out
/-- listen, between the two rewritings. -/
def recoding (k : Public) : (y : Y.Point ⊕ Move Y) → Watch Y → Above₅ Y (Tells Y y × Watch Y)
  | .inr (.send i S x), w => do
    let r ← listen φ k (.inr (.send i S (← (w.pool i S).elim (pure x) (passedIn φ S i · x)))) w
    pure (r.1.map (·.map fun out => (w.pool i S).elim out (shownOut (Y := Y) φ · x out)), r.2)
  | y, w => listen φ k y w
def recoded (A : Listener Y) : Player Y := fun x => Prod.fst <$> (A x).serve (recoding φ x.1.1) {}

/-- **Proofs in the crate's bytes cost only calls**, with reasons shown. -/
def Recoded : Prop := ∀ (Y : Setup) (K : Calls Y) (A : Listener Y) R, Y.ρ ∈ rows → Y.Δ.Sound R →
  (∀ g V, Y.Drawn g → Vets g (V (K.X g 0).H) → winsTold (K.toFuns.recode V) g A = wins K g (recoded K.φ A)) ∧
  ∀ q M, (∀ x, Common.Law.Calls Sum.isLeft (A x) q ∧ Common.Law.Calls Sum.isRight (A x) M) → Counted₅ (recoded K.φ A) (q + 2 ^ 23 * M) M
/-- **The text of the crate's verifier is such a function**, on a table that reads its hash at the crate's names. -/
def Vetted : Prop := ∀ (Y : Setup) (g : Y.Tables) (H : Hash) tree, Y.ρ ∈ rows →
  Argument.ReadsArgument (Γ := Y.G) H ⟨(two ·), named, tree⟩ (argued g) → Vets g (Argument.accepts H Argument.level192)

end Refine.Glaze.Play
