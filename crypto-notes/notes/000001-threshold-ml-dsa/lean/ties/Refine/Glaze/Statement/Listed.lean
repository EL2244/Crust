import Refine.Glaze.Statement.Joined
import Refine.Glaze.Statement.Parts.Centred
import Refine.Glaze.Statement.Parts.Wide
/-! # The crate's own parts on the numbered rows of specs/glaze-centred.md -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Rust glaze Classical
open Common (Bytes)
open Argument (Level ParamsIs)

/-- The parts of the group are made by the crate's calls on a numbered row. With a file, table and name are those that
install gave on these bytes. With no file, the table is the plain one. -/
structure MadeListed [Ext] (g : session.Group) (A : MatrixOf g) (L : Level) (file : Option (Slice U8)) : Prop where
  row : IsListed g.row
  derived : params.derive g.row = .ok g.derived
  key : PublicIs g A ∧ (setting g).k ≤ g.public.t0.length ∧ ∀ x ∈ g.public.t0.val, Small 40 (ip x)
  steering : match file with
    | none => steer.Table.new g.public g.row.dev2 g.derived.cell = .ok g.steering ∧ g.«name» = none
    | some b => b.length < 2 ^ 61 ∧ ∃ l kept x, centred.install g.public l g.row.number b kept = .ok (.Ok x) ∧
        g.steering = x.table ∧ g.«name» = some x.«name»
  samplers : nonce.Samplers.new g.derived = .ok g.samplers
  proof : L ∈ Argument.levels ∧ ParamsIs g.proof L
  perBlock : g.per_block.val ≤ 2 ^ 10

/-- **The premises hold on the numbered rows too**, with SteerC on the installed bytes and the nonce at three variances, and
each statement is at the numbers of its row. -/
def JoinedListed : Prop := ∀ [Ext] g A L file K Z, Words64 → MadeListed g A L file →
  let O := ownWith g A L K Z (file.map fun b => Centred.decode (bytes b.val))
  AtRow g O ∧ ((keyOf K).Ok → Nonce.KeyIn (setting g).l (setting g).k (Nonce.restOf K.tested) → Proves g.proof Z → Premises g K O ranges)
/-- **How the name of a made group is formed.** With a file, the row is centred, and each run of install hashes into the name the
row, its numbers, the digest of the file under the rho of the public key, and the digest of the pass that it returns. The name
binds these values unless a collision of cSHAKE256 is found, which no claim uses. No claim binds the list or the pass: with a
kept pass, install takes each string of 619,072 bytes. -/
def Tagged : Prop := ∀ [Ext] g A L b, Words64 → MadeListed g A L (some b) → g.row.dev0.val ≠ 0 ∧ b.length = 619072 ∧
  ∀ l kept x, centred.install g.public l g.row.number b kept = .ok (.Ok x) → bytes x.«name».val = Centred.steeringName g.row g.derived
    (Centred.basis (Fips204.pkDecode (Mldsa.par (setOf g.row.format)) (setting g).pk).1 (bytes b.val)) (bytes x.passed.pd.val)
/-- Witness: at each numbered row and level, some group, key with a list and prover meet these premises. The group has a file
just if the row is centred, and the key fits the group, passes the test of scale and pair keys, and serves the first parties. -/
def MetListed : Prop := Words64 → ∀ r, IsListed r → ∀ L ∈ Argument.levels,
  ∃ (_ : Ext) (g : session.Group) (A : MatrixOf g) (file : Option (Slice U8)) (K : session.Key) (Z : Prover), g.row = r ∧
    MadeListed g A L file ∧ (file = none ↔ r.dev0.val = 0) ∧ (keyOf K).Ok ∧
    Nonce.KeyIn (setting g).l (setting g).k (Nonce.restOf K.tested) ∧ Proves g.proof Z ∧
    (keyOf K).Fits (own g A L K Z) (setting g) ∧ (keyOf K).Sound (setting g) ∧ (keyOf K).set = List.range r.signers.val
/-- Witness: under an installed file, some signer of the translated code replies to Pool1, Pool2 and Pool3, whose seed reads the
steering name. -/
def RepliesListed : Prop := Words64 → ∃ (_ : Ext) (g : session.Group) (A : MatrixOf g) (L : Level) (b : Slice U8) (K : session.Key)
  (Z : Prover), MadeListed g A L (some b) ∧ Premises g K (ownWith g A L K Z (some (Centred.decode (bytes b.val)))) ranges ∧
  ∃ s₀ m₁ seed out₁ s₁ m₂ out₂ s₂ m₃ out₃ s₃, Reached g K s₀ ∧ Ask.run s₀ (.start m₁ seed) = .ok (.ok out₁, s₁) ∧
    Ask.run s₁ (.echo m₂) = .ok (.ok out₂, s₂) ∧ Ask.run s₂ (.toss m₃) = .ok (.ok out₃, s₃)

end Refine.Glaze
