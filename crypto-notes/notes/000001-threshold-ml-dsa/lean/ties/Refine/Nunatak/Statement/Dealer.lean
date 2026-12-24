import Refine.Nunatak.Statement.EngineValues
/-!
# The dealer of a batch

Plans and requests as src/engine.rs writes and reads them, and the dealer's one message. On the bytes of a request of the
model under the key's hash, followed by both signers' tags on it, the dealer named by the plan sends the two parts of
Nunatak.Engine.dealer, each padded and followed by its MAC, from the seeds of its two pair keys and with the crate's
hashes as the oracles. It refuses other tags (Mac), another party refuses the request (Order), and every party refuses bytes
that are no request and 64 more (Malformed). The crate also refuses a plan that names an old nonce twice, which the model's
Plan.Ok allows. Inputs have under 2^30 bytes.
-/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol

/-- The keys hold piece K of the signing key under these roles, and the pair key of that piece gives these seeds. -/
structure HoldsSeed [nunatak.Ext] (keys : nunatak.engine.Keys) (roles : Roles) (K : Piece) (piece : ModPair)
    (seed : Sid → Seed gfField etaMac) : Prop where
  piece : IsPair (keys.s1.val[(roles (lacking K)).val]!).val (keys.s2.val[(roles (lacking K)).val]!).val piece
  seed : Seeded (bytes (keys.pair.val[(roles (lacking K)).val]!).val) seed

/-- **Plans and requests.** -/
structure Forms [nunatak.Ext] : Prop where
  valid : ∀ r, nunatak.engine.Plan.valid r ⦃ b => b = true ↔ ∃ p, IsPlan r p ∧ p.Ok ⦄
  encode : ∀ r p, IsPlan r p → p.Ok → nunatak.engine.Plan.encode r ⦃ y => bytes y.val = planBytes p ⦄
  decode : ∀ (x : Slice U8) (a : Usize), x.val.length < 2 ^ 30 → a.val ≤ x.val.length →
    nunatak.engine.Plan.decode x a ⦃ o => match o with
      | some (r, e) => ∃ p, IsPlan r p ∧ p.Ok ∧ planBytes p <+: (bytes x.val).drop a.val ∧ e.val = a.val + (planBytes p).length
      | none => ∀ p : Plan, p.Ok → p.old.Nodup → ¬ planBytes p <+: (bytes x.val).drop a.val ⦄
  request : ∀ tr r n₁ n₂ (rq : Request), IsPlan r rq.plan → rq.plan.Ok → bytes n₁.val = b32Bytes rq.n₁ →
    bytes n₂.val = b32Bytes rq.n₂ → nunatak.engine.request tr r n₁ n₂ ⦃ y => bytes y.val = requestBytes (bytes tr.val) rq ⦄
  readRequest : ∀ tr (x : Slice U8), x.val.length < 2 ^ 30 → nunatak.engine.read_request tr x ⦃ o => match o with
    | some (r, n₁, n₂) => ∃ rq : Request, IsPlan r rq.plan ∧ rq.plan.Ok ∧ bytes n₁.val = b32Bytes rq.n₁ ∧
        bytes n₂.val = b32Bytes rq.n₂ ∧ bytes x.val = requestBytes (bytes tr.val) rq
    | none => ∀ rq : Request, rq.plan.Ok → rq.plan.old.Nodup → bytes x.val ≠ requestBytes (bytes tr.val) rq ⦄
  tag : ∀ k sid s seed (i : Signer), bytes sid.val = b64Bytes s → Seeded (bytes k.val) seed →
    nunatak.engine.request_tag k sid (decide (i = 0)) ⦃ t => bytes t.val = b32Bytes ((seed s).requestTag i) ⦄

/-- The request is for this party as its dealer, which holds pieces A and B with their seeds, under the oracles g. -/
structure Asked [nunatak.Ext] (keys : nunatak.engine.Keys) (rq : Request) (A : Mat) (keyA keyB : ModPair)
    (seedA seedB : Sid → Seed gfField etaMac) (g : (z : Call gfField etaMac) → z.Reply) : Prop where
  plan : rq.plan.Ok
  party : keys.party.val = (rq.plan.roles 0).val
  mat : IsMat keys.a A
  a : HoldsSeed keys rq.plan.roles 0 keyA seedA
  b : HoldsSeed keys rq.plan.roles 1 keyB seedB
  coins : CoinWords
  oracles : Answers (bytes keys.tr.val) rq.plan g
  digests : Digests rq.plan (g (.sid rq)) g
  seals : SealsOne rq.plan (seedA (g (.sid rq))).linkMac g ∧ SealsTwo rq.plan (seedB (g (.sid rq))).linkMac g
  once : rq.plan.old.Nodup
/-- The tags of E₁ and E₂ on the request of name s. -/
def tagsOn (seedA seedB : Sid → Seed gfField etaMac) (s : Sid) : Bytes :=
  b32Bytes ((seedA s).requestTag 0) ++ b32Bytes ((seedB s).requestTag 1)

/-- **The dealer's message**, on a request followed by 64 bytes t. -/
structure Deals [nunatak.Ext] : Prop where
  malformed : ∀ keys (x : Slice U8), x.val.length < 2 ^ 30 →
    (∀ (rq : Request) (t : Bytes), rq.plan.Ok → rq.plan.old.Nodup → t.length = 64 →
      bytes x.val ≠ requestBytes (bytes keys.tr.val) rq ++ t) →
    nunatak.engine.dealer keys x ⦃ r => r = .Err .Malformed ⦄
  other : ∀ keys (x : Slice U8) (rq : Request) (t : Bytes), rq.plan.Ok → rq.plan.old.Nodup → t.length = 64 →
    bytes x.val = requestBytes (bytes keys.tr.val) rq ++ t → keys.party.val ≠ (rq.plan.roles 0).val →
    nunatak.engine.dealer keys x ⦃ r => r = .Err .Order ⦄
  untagged : ∀ keys (x : Slice U8) (rq : Request) seedA seedB g (t : Bytes), rq.plan.Ok → rq.plan.old.Nodup →
    keys.party.val = (rq.plan.roles 0).val → Seeded (bytes (keys.pair.val[(rq.plan.roles 2).val]!).val) seedA →
    Seeded (bytes (keys.pair.val[(rq.plan.roles 1).val]!).val) seedB → Answers (bytes keys.tr.val) rq.plan g → t.length = 64 → bytes x.val = requestBytes (bytes keys.tr.val) rq ++ t → t ≠ tagsOn seedA seedB (g (.sid rq)) →
    nunatak.engine.dealer keys x ⦃ r => r = .Err .Mac ⦄
  deals : ∀ keys (x : Slice U8) rq A keyA keyB seedA seedB g, Asked keys rq A keyA keyB seedA seedB g →
    bytes x.val = requestBytes (bytes keys.tr.val) rq ++ tagsOn seedA seedB (g (.sid rq)) →
    nunatak.engine.dealer keys x ⦃ r => ∃ y₁ y₂ v, r = .Ok (y₁, y₂) ∧
      Common.fixed g (dealer A rq (g (.sid rq)) seedA seedB keyA keyB) = PMF.pure v ∧
      oneOf rq.plan (bytes y₁.val) = v.1.1 ∧ (bytes y₁.val).drop (oneLen rq.plan) = b32Bytes v.1.2 ∧
      twoOf rq.plan (bytes y₂.val) = v.2.1 ∧ (bytes y₂.val).drop (twoLen rq.plan) = b32Bytes v.2.2 ⦄

/-- The model's dealer reads its seeds only at the batch's name and at the names of the old nonces. -/
def ReadsNamed : Prop := ∀ A (rq : Request) s (seedA seedA' seedB seedB' : Sid → Seed gfField etaMac) keyA keyB,
  (∀ n, n = s ∨ n ∈ rq.plan.old.map (·.1) → seedA n = seedA' n ∧ seedB n = seedB' n) →
  dealer A rq s seedA seedB keyA keyB = dealer A rq s seedA' seedB' keyA keyB

/-- The dealer's side of the engine, for all outside calls. -/
def Dealt : Prop := ReadsNamed ∧ ∀ [nunatak.Ext], Forms ∧ Deals

end Refine.Nunatak.Engine
