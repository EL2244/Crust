import Refine.GlazeNamed.Statement.Carried
import Refine.Glaze.Statement.Parts.Listed
/-! # The carried game beside the code

SameReplies is a step to RepliesInBytes in Statement/InBytes. Each other claim joins one part of this game to the text that the crate computes
(Refine.Glaze.listedParts, steering, installing and listedCheck), and Statement/Installed joins Install. None carries a bound. SameAsOwn takes the crate's hashes, and no
claim shows a table of the game that they read as ReadsAll asks. That law has one view for all picks with one challenge, which the crate's steering is not shown to meet.
Three claims take the game's uniform matrix as the group's, which almost never holds of a matrix that comes from a seed. Not joined: the translated calls to the steps of
the host, the prover and both verifiers, the leaf digest, List::new, the dealer, the ideal coins, the file of an order
against that of a group, and groups with another count of attempts in a block than their row has. -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Rust glaze Classical
open Common (Bytes Prog Pair Pad Dig fixed lawWith)
open Common.KeyOnly (Public)
open Fips204 (R sampleInBall)
open Mldsa (read par used)
open _root_.JointTest (Chal)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape

/-! ## Replies -/

/-- **The text and the game behind the front reply alike.** For a program with any output, such as all that it saw, the output and the answered blocks have
one law on each table of values that the oracles can give, and each call of the text ends. -/
def SameReplies : Prop := ∀ (Y : Setup) (K : Calls Y) R, Y.ρ ∈ rows → Y.Δ.OnRows → Y.Δ.Sound R → ∀ g, Y.Drawn g → ∀ (α : Type)
  (A : (Public × Pair) × (Party Y.ρ → Option Y.S.State) → Prog (Y.Point ⊕ Move Y) (Replies Y) α),
  ((fixed g Y.S.setup).bind fun d => (lawWith (host K g fun i => (d.2.1 i).1.1.1.1)
    (A (d.1, fun i => if i ∈ Y.C then some (d.2.1 i) else none)) {}).map fun z => (z.1, z.2.broke, z.2.answered)) =
  (fixed g (Y.model.play Y.C fun x => Prod.fst <$> (A x).serve (front K.φ x.1.1) {})).map fun z => (z.1, false,
    z.2.log.events.filterMap fun | .step _ _ (.inr (.other (.answer id b _, _))) (.inner (.inner (.response _), _)) _ => some (str id, b) | _ => none)

/-! ## Rows, keys and programs -/

/-- The crate's row r prints the numbers of the game's row σ. -/
def Prints (r : params.Row) (σ : Row) : Prop := Wide.shown r =
  (Wide.c65, [σ.number, σ.T, σ.N, σ.T', σ.bits, σ.dev₁, σ.dev₂, σ.dev₀, σ.bt, σ.level, σ.chain, σ.K, σ.bar].map (↑))
/-- **The numbered rows for ML-DSA-65 are the rows of the game**, both ways. -/
def SameRows : Prop := (∀ r, IsListed r → r.format = .MlDsa65 → ∃ σ ∈ rows, Prints r σ) ∧ ∀ σ ∈ rows, ∃ r, IsListed r ∧ Prints r σ
/-- **At the crate's hashes, the signer of the game has the numbers, the key and seven programs of the code.** Take a group on a numbered row at level 192,
with the blocks of the row, a key that fits it, and an order of the game on this row with the group's name. Let the group hold the game's public key. Then the
numbers agree, and so do normal values, rotation, latent, pad, dither and the hash, at Commit if the host's bytes past L are those of cSHAKE256. If the key
holds the dealt values, the list and pair keys that are apart, then the keys agree. If it also holds the values of shape and the group has the game's matrix,
then the nonce agrees. -/
def SameAsOwn : Prop := ∀ [glaze.Ext] g A file K Z (Y : Setup) (B : Order Y.G), Words64 → MadeListed g A Argument.level192 file →
  let O := ownWith g A Argument.level192 K Z (file.map fun b => Centred.decode (bytes b.val)); let σ := Y.Δ.row B.row
  g.per_block = g.row.per_block → (keyOf K).Fits O (setting g) → σ ∈ rows → Prints g.row σ → B.row = σ.number → B.rules.ten = σ.ten →
  (setting g).tag = B.sn.map nameBytes → ∀ (X : Outer) s i S f, X.H = cshake → X.shake = Fips204.real.H → (setting g).pk = s.1.pk.encode →
    let P := programsFor X s i S B f; let κ := keyFor X s i S B; let x := Y.Δ.rest s.2.2.key S i; let t := Nonce.restOf K.tested
    setting g = Y.numbers X s.1 B ∧ (∀ l y, l ≠ "glaze/commit" ∨ f = cshake l y → P.H l y = O.H l y) ∧ P.shake = O.shake ∧ P.fix = O.fix ∧
    (∀ seed, seed.length = 64 → P.expand seed = O.expand seed) ∧ P.rounded = O.rounded ∧ P.latent = O.latent ∧ P.padded = O.padded ∧
    P.dithered = O.dithered ∧
    (((keyOf K).id, (keyOf K).share, (keyOf K).scale, (keyOf K).kappa, (keyOf K).pairs, (keyOf K).set, (keyOf K).list, (keyOf K).apart) =
      (κ.id, κ.share, κ.scale, κ.kappa, κ.pairs, κ.set, κ.list, true) → keyOf K = κ) ∧
    (Flat t.x x → t.scale = Y.ρ.D → Y.shape B.row x (Y.Δ.shape B.row x) = (t.inverse, t.phi) → ∀ A', HEq A A' → SameMatrix A' s.1 →
      ∀ v : Fin 257 → ℤ, P.nonce ((List.ofFn v).take 256) = O.nonce ((List.ofFn v).take 256))
/-- **The rules of the game steer as this text does**, by SteerC on each string as a file at a centred row and by Steer at a plain row, with the same challenge and
commitment hash, if t0 is the low part of the game's key, at each hash X on which SampleInBall ends within 256 bytes for each commitment hash of mu. -/
def SameSteer : Prop := ∀ (Y : Setup) (g : Y.Tables) (X : Fips204.Xof) r (file : Bytes) (k : Public) A (t0 : List R) mu (w : Pad 11), let σ := Y.Δ.row r
  let R := Y.Δ.steering r file; σ ∈ rows → SameMatrix A k → (∀ x : Fin (6 * 256), (t0[x.val / 256]!)[x.val % 256]! = Common.low k.2 x) →
  (∀ x, str (hashed g x) = X.h x 256) → w = JointTest.trim σ.ten w →
  let ct (j : Fin 64) := X.h (mu ++ Common.w1Encode (R.high k w j)) 48
  (∀ j, (sampleInBall (par .MlDsa65) X used (ct j)).isSome) →
  let c (j : Fin 64) : Chal := Common.sampleInBall (hashed g (ct j))
  (Steering.steer (Steering.keyOf .MlDsa65 A t0 σ.dev₂ σ.cell (if σ.Centred then some (Centred.decode file) else none)) mu (padList σ.ten w) σ.T' X).map
    (fun p => (p.c, p.ct.take 48)) = (R.pick k w c).map fun j => (chal (c j), ct j)
/-- **A group on a numbered row steers by this text**, under its own matrix, t0 and file. MadeListed leaves t0 free, and no claim ties it to the key. -/
def OwnSteers : Prop := ∀ [glaze.Ext] g A file K Z, ∀ σ ∈ rows, MadeListed g A Argument.level192 file → Prints g.row σ → ∀ A', HEq A A' → ∀ F mu x T,
  (ownWith g A Argument.level192 K Z F).steer mu x T = Steering.steer (Steering.keyOf .MlDsa65 A' (g.public.t0.val.map ip) σ.dev₂ σ.cell F) mu x T
/-- **The key check of the game's dealer is the program that the crate computes**, with the same kappa. -/
def SameCheck : Prop := ∀ r d, ∀ σ ∈ rows, IsListed r → Derives r d → Prints r σ → ∀ x,
  (Listed.check (Listed.rowOf d) (polys x) σ.D).toOption.map (·.1) = (σ.keyCheck x).map fun κ => .ofFn (selfAdjoint κ)
/-- **A rest that passes the check lies in the ranges of listedParts**, if shape has the errors that the game asks. The size of the share is not covered. -/
def DealtIn : Prop := ∀ σ ∈ rows, ∀ (t : Shape) x κ, t.Sharp σ → σ.Passes x κ →
  Nonce.KeyIn 5 6 (restAt σ x (t x κ)) ∧ Small 31 (.ofFn (selfAdjoint κ))
/-- Witness: the premises of SameAsOwn on group, key and order hold at each row of the game. Those on public key, matrix and dealt values, and those of SameSteer, are not tried. -/
def OwnMet : Prop := Words64 → ∀ σ ∈ rows, ∃ (_ : glaze.Ext) (g : session.Group) (A : MatrixOf g) (file : Option (Slice U8)) (K : session.Key) (Z : Prover)
  (Y : Setup) (B : Order Y.G), Y.Δ.row B.row = σ ∧ MadeListed g A Argument.level192 file ∧ g.per_block = g.row.per_block ∧
  (keyOf K).Fits (ownWith g A Argument.level192 K Z (file.map fun b => Centred.decode (bytes b.val))) (setting g) ∧ Prints g.row σ ∧
  B.row = σ.number ∧ B.rules.ten = σ.ten ∧ (setting g).tag = B.sn.map nameBytes

end Refine.Glaze.Play
