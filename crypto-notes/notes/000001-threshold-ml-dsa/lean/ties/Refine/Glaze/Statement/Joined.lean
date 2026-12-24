import Refine.Glaze.Statement.Parts.Latent
import Refine.Glaze.Statement.Parts.Nonce
import Refine.Glaze.Statement.Parts.Rows
import Refine.Glaze.Statement.Parts.Steer
import Refine.GlazeProof.Statement
/-! # The crate's own samplers, steering and verifier meet the premises

The prover stays outside, and so does the making of the key's values kappa^-1 and phi, which enter through KeyIn. -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R Rq)
open Mldsa (par)
open Argument (Level ParamsIs)

abbrev MatrixOf (g : session.Group) := Vector (Vector Rq (par (setOf g.row.format)).l) (par (setOf g.row.format)).k

/-- The three calls of the prover. The outer none is a call that does not end, and the inner one a refusal. -/
structure Prover where
  blockCommit : Bytes → Bytes → List ℤ → Option (Option Bytes)
  leaf : Bytes → Bytes → Before → Option (Option (List F))
  prove : Input → Before → ℕ → Bytes → Bytes → Option (Option Bytes)
/-- The prover does not panic, its results depend on its arguments alone, a leaf has 1,035 values, and a proof has under
2^30 bytes. -/
structure Proves [Ext] (p : glaze_proof.params.Params) (Z : Prover) : Prop where
  blockCommit : ∀ (c : Slice U8) s kappa, c.length = 36 → Runs (glaze_proof.proof.block_commit p c s kappa)
    (Z.blockCommit (bytes c.val) (bytes s.val) (ints kappa.val)) (made fun r y => bytes r.val = y)
  leaf : ∀ (c : Slice U8) s x, c.length = 36 → BeforeOk x → Runs (glaze_proof.proof.leaf p c s x)
    (Z.leaf (bytes c.val) (bytes s.val) (before x)) (made fun r y => Holds r.val y)
  prove : ∀ st x (r : U32) s s', InputOk st → BeforeOk x → Runs (glaze_proof.proof.prove p st x r s s')
    (Z.prove (input st) (before x) r.val (bytes s.val) (bytes s'.val)) (made fun r y => bytes r.val = y)
  lengths : (∀ c s x, ∀ y ∈ (Z.leaf c s x).join, y.length = 1035) ∧ ∀ st x r s s', ∀ y ∈ (Z.prove st x r s s').join, y.length < 2 ^ 30

/-- The parts of the group are made by the crate's calls on one of its rows, with blocks of at most 2^10 attempts. Whether
the group has a u_0 is left free. -/
structure Made [Ext] (g : session.Group) (A : MatrixOf g) (L : Level) : Prop where
  row : IsRow g.row
  derived : params.derive g.row = .ok g.derived
  key : PublicIs g A ∧ (setting g).k ≤ g.public.t0.length ∧ ∀ x ∈ g.public.t0.val, Small 40 (ip x)
  steering : steer.Table.new g.public g.row.dev2 g.derived.cell = .ok g.steering
  samplers : nonce.Samplers.new g.derived = .ok g.samplers
  proof : L ∈ Argument.levels ∧ ParamsIs g.proof L
  perBlock : g.per_block.val ≤ 2 ^ 10
  plain : g.«name» = none

/-- The programs of the specification, under a group and a key. A toss seed has 64 bytes. -/
def own (g : session.Group) (A : MatrixOf g) (L : Level) (K : session.Key) (Z : Prover) : Outside where
  H := cshake
  shake := Fips204.real.H
  fix := Sample.fix
  expand s i k := if s.length = 64 then Rotation.expand cshake s i k else none
  rounded r := some (Rotation.matrix cshake r)
  latent x s r f i := some (Sample.latent x s r f i)
  nonce := Nonce.build (Nonce.restOf K.tested) A g.derived.cell.val.toNat
  padded := Score.padded g.derived.inverse_scale.val g.derived.b.val
  dithered := Score.dithered
  steer := Steering.steer (Steering.keyOf g.row.format A (g.public.t0.val.map ip) g.row.dev2.val g.derived.cell.val)
  blockCommit := Z.blockCommit
  leaf := Z.leaf
  leafDigest := Argument.leafDigest cshake L
  prove := Z.prove
  verify := Argument.accepts cshake L

/-- The same with a file, or none, behind the steering. -/
def ownWith (g : session.Group) (A : MatrixOf g) (L : Level) (K : session.Key) (Z : Prover) (F : Option Steering.File) : Outside :=
  { own g A L K Z with
    steer := Steering.steer (Steering.keyOf g.row.format A (g.public.t0.val.map ip) g.row.dev2.val g.derived.cell.val F) }

/-- **The premises hold for the crate's own code.** So all claims on a signer hold with the programs of the specification as
outside functions, for each group that is so made, each key in range and each prover that does not panic. -/
def Joined : Prop := ∀ [Ext] g A L K Z, Words64 → Made g A L → (keyOf K).Ok →
  Nonce.KeyIn (setting g).l (setting g).k (Nonce.restOf K.tested) → Proves g.proof Z → Premises g K (own g A L K Z) ranges

/-- **Each statement that a signer forms is at the numbers of its row**, as Totals asks of the cheaters' statements, and the
tolerance of a proved score is under 0.0037 nat there. -/
def AtRow (g : session.Group) (O : Outside) : Prop := let S := realScale g.derived; let h := (setting g).halfB2
  Argument.tolerance S ((setting g).b / S) (2 ^ 15) h ≤ 37 / 10 ^ 4 ∧
  ∀ (p : Pool) t j b k c content sent links block (values : List F), Small 1 c → values.length = 1035 →
    ∀ st ∈ p.statement O (setting g) t j b k c content sent links block values,
      Argument.AtRow st S ((setting g).b / S) (2 ^ 15) h
def AtRows : Prop := ∀ [Ext] g A L K Z, Made g A L → AtRow g (own g A L K Z)

/-! ## Witnesses -/
/-- At each row and level, some group, key and prover meet the premises of Joined, and the key, of the first party of a set of the
row's size, fits the group and passes the test of scale and pair keys. -/
def Met : Prop := ∀ r, IsRow r → ∀ L ∈ Argument.levels, ∃ (_ : Ext) (g : session.Group) (A : MatrixOf g) (K : session.Key) (Z : Prover),
  g.row = r ∧ Made g A L ∧ (keyOf K).Ok ∧ Nonce.KeyIn (setting g).l (setting g).k (Nonce.restOf K.tested) ∧ Proves g.proof Z ∧
  (keyOf K).Fits (own g A L K Z) (setting g) ∧ (keyOf K).Sound (setting g) ∧ K.id = 0#usize ∧ (keyOf K).set = List.range r.signers.val
/-- Some signer of the translated code replies to Pool1, and then to Pool2, with the crate's own hashes and samplers. -/
def Replies : Prop := Words64 → ∃ (_ : Ext) (g : session.Group) (A : MatrixOf g) (L : Level) (K : session.Key) (Z : Prover),
  Made g A L ∧ Premises g K (own g A L K Z) ranges ∧ ∃ s₀ m₁ seed out₁ s₁ m₂ out₂ s₂, Reached g K s₀ ∧
    Ask.run s₀ (.start m₁ seed) = .ok (.ok out₁, s₁) ∧ Ask.run s₁ (.echo m₂) = .ok (.ok out₂, s₂)

end Refine.Glaze
