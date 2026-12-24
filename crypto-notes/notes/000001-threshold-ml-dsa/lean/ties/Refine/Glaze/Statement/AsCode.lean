import Refine.Glaze.Statement.Crate
/-! # The signer of the game and the signer of the code

The signer of Statement/Crate runs the text of Steps on a table. Here the table is cSHAKE256, the oracle is SHAKE256 and the
prover is the code's. Then the translated calls give the replies of that signer's step. This is the one link from this game
to the replies of the code.
It carries no bound: the bound counts random tables and the game's prover, and it charges nothing for the premises below. The
game asks neither for messages below 2^32 bytes nor for shares below 2^40, and it draws its matrix apart from the seed.

The host around the step is not compared. It keeps the caps, notes approvals and answers, and sets the coins at each start, to
none if the ideal coins refuse. The code takes any coins by a call of its own, and any seeds. -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Rust Classical Function glaze
open Common (Bytes)
open Common.KeyOnly (Public)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
variable {Y : Setup}

/-- One call of the signer of party i for the set S, on whole streams. -/
def wholeStep (X : Outer) (s : Public × Ledger Y.G × Vault Y.G) (i : Party Y.ρ) (S : Finset (Party Y.ρ)) (σ : Signer) (c : Call) :
    Step Signer Bytes :=
  let P := programsFor X s i S fun _ => 0
  σ.step (if c matches .commit .. then { P with H := X.H } else P) (Y.numbers X s.1) (keyFor X s i S) c
/-- The reply that the adversary sees, and the signer after the call. -/
def seen (σ : Signer) : Step Signer Bytes → Option (Except Abort Bytes) × Signer
  | some (y, σ') => (some y, σ')
  | none => (none, σ)
/-- **The host runs this step**, by unfolding. For Pool1 and Answer this is said of runsTold, which the host calls past its caps, with
the count of blocks that Pool1 names. -/
def Hosts : Prop := ∀ (Y : Setup) (K : Funs Y) g dealt i S (s : Hosted Y),
  (∀ x seed B σ, ¬ (x matches .commit _) → (runsTold K g dealt i S x seed B σ s).map
    (fun z => (z.1, z.2.signers i S)) = .pure (seen (s.signers i S) (wholeStep (K.X g B) (dealt i) i S σ (x.call (str seed))))) ∧
  ∀ h x, HasSigner i S → ¬ (x matches .start _ | .answer _) →
    (hostWhole K h g dealt (.inr (.send i S x)) s).map (fun z => (z.1, z.2.signers i S)) = (Common.unif B32).map fun seed =>
      seen (s.signers i S) (wholeStep ((K.over h).X g 0) (dealt i) i S (s.signers i S) (x.call (str seed)))
/-- The events are those of the step, oldest first, from a signer that holds nothing. -/
inductive Gave (step : Signer → Call → Step Signer Bytes) : List Event → Signer → Prop
  | new : Gave step [] ⟨none, none, none⟩
  | step {h σ c y σ'} : Gave step h σ → step σ c = some (y, σ') → Gave step (h ++ [(c, y)]) σ'

/-- The group and the key hold the game's public key, matrix, low part and dealt values, and X has the code's SHAKE256 and prover.
The game's key has the mark apart, so the code's pair keys are not zero and differ. The state s need not be one that the game deals, and X need not read the game's tables. -/
structure Holds₅ (g : session.Group) (A : Vector (Vector Fips204.Rq 5) 6) (K : session.Key) (Z : Prover) (X : Outer)
    (s : Public × Ledger Y.G × Vault Y.G) (i : Party Y.ρ) (S : Finset (Party Y.ρ)) : Prop where
  shake : X.shake = Fips204.real.H
  prover : X.blockCommit = Z.blockCommit ∧ X.leaf = Z.leaf ∧ X.prove = Z.prove
  pk : (setting g).pk = s.1.pk.encode
  matrix : SameMatrix A s.1
  low : g.public.t0.val.map ip = (Fips204.ofVec (Common.low s.1.2)).toList
  key : keyOf K = keyFor X s i S
  rest : let x := Y.Δ.rest s.2.2.key S i; let t := Nonce.restOf K.tested
    Flat t.x x ∧ Y.shape x (Y.Δ.shape x) = (t.inverse, t.phi)
/-- **The code replies as the signer of the game.** Take the premises of Joined, at a row of Table 1 with its blocks and level
192, and a key that fits, with pair keys that are apart (in Holds₅). At each state that calls reach, each translated call ends just if the step has a value, and then gives
its reply or refusal and its next state. So all events of a history are those of the step. The game has a row with the group's T
and N. -/
def AsCode : Prop := ∀ [glaze.Ext] g A K Z a, Words64 → Made g A Argument.level192 → (keyOf K).Ok →
  Nonce.KeyIn (setting g).l (setting g).k (Nonce.restOf K.tested) → Proves g.proof Z → params.ROWS = .ok a → g.row ∈ a.val →
  g.per_block = g.row.per_block → (keyOf K).Fits (own g A Argument.level192 K Z) (setting g) →
  (∃ ρ ∈ rows, ρ.T = (setting g).signers ∧ ρ.N = (setting g).n) ∧
  ∀ ρ ∈ rows, ρ.T = (setting g).signers → ρ.N = (setting g).n → ∀ A', HEq A A' → ∀ Δ rules heavy shape L C n Qr,
    let Y : Setup := ⟨ρ, Δ, rules, heavy, shape, L, C, n, Qr⟩
    ∀ (F : Funs Y) T B s i S, let X := (F.crate.over (Function.uncurry cshake)).X T B
    Holds₅ (Y := Y) g A' K Z X s i S →
    (∀ σ, Reached g K σ → ∀ c : Glaze.Ask, c.Ok →
      Runs (c.run σ) (wholeStep (Y := Y) X s i S (signerOf σ) c.call) fun r y => r.1 = y.1 ∧ signerOf r.2 = y.2) ∧
    ∀ h σ, After g K h σ → Gave (wholeStep (Y := Y) X s i S) h (signerOf σ)
/-- Witness: the premises of AsCode hold together, for a signer that the host keeps. In the proof the row is 8 of 8, key, rest and
kappa are zero, the dealer is not sound, and the prover refuses to prove, so no proof passes through the crate's bytes. -/
def AsCodeMet : Prop := Words64 → ∃ (_ : glaze.Ext) (g : session.Group) (A : MatrixOf g) (K : session.Key) (Z : Prover), ∃ a,
  Made g A Argument.level192 ∧ (keyOf K).Ok ∧ Nonce.KeyIn (setting g).l (setting g).k (Nonce.restOf K.tested) ∧ Proves g.proof Z ∧
  params.ROWS = .ok a ∧ g.row ∈ a.val ∧ g.per_block = g.row.per_block ∧ (keyOf K).Fits (own g A Argument.level192 K Z) (setting g) ∧
  ∃ ρ ∈ rows, ρ.T = (setting g).signers ∧ ρ.N = (setting g).n ∧ ∃ A', HEq A A' ∧ ∃ Δ rules heavy shape L C n Qr,
    let Y : Setup := ⟨ρ, Δ, rules, heavy, shape, L, C, n, Qr⟩
    ∃ (F : Funs Y) (T : Y.Tables), ∃ B s i S, HasSigner (Y := Y) i S ∧ Holds₅ (Y := Y) g A' K Z ((F.crate.over (Function.uncurry cshake)).X T B) s i S
/-- Witness: the same at each row of Table 1, also at T < N, with a prover that always answers. In the proof it sends kappa, and
the functions read no table. -/
def AllRows : Prop := ∀ a, params.ROWS = .ok a → ∀ r ∈ a.val, r.format = .MlDsa65 →
  ∃ (_ : glaze.Ext) (g : session.Group) (A : MatrixOf g) (K : session.Key) (Z : Prover), g.row = r ∧
  (∀ st x n s s', ∃ π, Z.prove st x n s s' = some (some π)) ∧
  Made g A Argument.level192 ∧ (keyOf K).Ok ∧ Nonce.KeyIn (setting g).l (setting g).k (Nonce.restOf K.tested) ∧ Proves g.proof Z ∧
  g.per_block = g.row.per_block ∧ (keyOf K).Fits (own g A Argument.level192 K Z) (setting g) ∧
  ∃ ρ ∈ rows, ρ.T = (setting g).signers ∧ ρ.N = (setting g).n ∧ ∃ A', HEq A A' ∧ ∃ Δ rules heavy shape L C n Qr,
    let Y : Setup := ⟨ρ, Δ, rules, heavy, shape, L, C, n, Qr⟩
    ∃ (F : Funs Y) (T : Y.Tables), ∃ B s i S, HasSigner (Y := Y) i S ∧ Holds₅ (Y := Y) g A' K Z ((F.crate.over (Function.uncurry cshake)).X T B) s i S

end Refine.Glaze.Play
