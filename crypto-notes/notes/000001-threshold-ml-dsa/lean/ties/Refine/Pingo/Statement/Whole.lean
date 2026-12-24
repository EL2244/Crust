import Refine.Pingo.Statement.Keys
import Refine.Pingo.Statement.Glue
import Refine.Pingo.Statement.Code
import Pingo.Statement.Programs
/-! # From load to the steps

If the calls into ML-KEM-1024 and ML-DSA-87 end with some functions (Obeys), the two calls that read floats meet their laws
(Proposes and Matrices) and each queue of the rounding ends within 2^56 turns on all seeds (Prompt), none of which is shown of the crate, the premises of Refines and
CodePlays hold for the crate's own calls and a key that it has loaded, in the family coded. A verify that accepts all meets Obeys, so the
certificate gives these claims nothing. The claims speak of values, and of no law of a key, draw, string or coin. No witness reaches a key.

The model's bound FixedRamp speaks of this family, but of the scheme with its engine, where CodePlays joins the party with ideal coins.
No clause reads the dealer: no claim says that the key lies in its support or meets AllPass, that the public key of the record belongs to
the pieces, or that other signers hold the same seeds. The limits of Refines, Plays and CodePlays stand, and no bound is carried. -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (ofFn)

/-- The public key of the model that a record holds. -/
def Record.pub (x : Record) : Common.KeyOnly.Public := ((fix 32 x.rho, Fips204.toMat (matrix x.rho)), fun i => ((x.t[i.val]! : ℕ) : Fq))

/-- A store that load gives is that of the text. A key that Store::key gives on it holds the digest of the description and meets IsKey, the crate's own engine, draws, rotation
and steering meet Meets with one O, whose draws are Fix, Latent and Nonce at the shape of the part, and at each layout with attempts a world with this O, the record's public key and the parts of the model's
dealer meets Agree. -/
def Composes : Prop := ∀ [Keys] [Nonempty Scores.KeptWords] C, Obeys C → Proposes → Matrices → Prompt → Words64 →
  ∀ (desc stored cert : Slice U8) kid (i : Usize) s, keygen.load desc (kid, i) stored cert = .ok (.Ok s) → ∃ ρ x k t,
    (loaded C (bytes desc.val) (bytes kid.val) i.val (bytes cert.val) (bytes stored.val)).run = some (.ok (⟨ρ, x, k⟩, t)) ∧ IsStore s ρ x k ∧
    ∀ h X deal (set : Slice Usize) y, let Γ := coded ρ h (scaleOf ρ) X deal
      key.Store.key s set = .ok (.Ok y) → bytes y.group.val.did.val = didOf (bytes desc.val) ∧
      ∃ (S : Place Γ ↪o Party Γ) (j : Place Γ), nats set.val = ofFn (S · |>.val) ∧ S j = k.i ∧
        let K := signerOf (Γ := Γ) k (Fips204.real.h x.pk 64) S.toEmbedding j
        ∃ O live, IsKey y K ∧ Meets y K O live ∧
          (∃ O₀ T, O = own O₀ ρ T (fun n => let z := k.part ((Γ.actives n).map S.toEmbedding)
              shapeOf ρ (Scores.scaledRest (scaleOf ρ) z) z.kappa) (Fips204.toMat (matrix x.rho)) ∧
            ∀ tr b n p, ∀ w ∈ O₀.twist tr b n p, w.shift.val < 2 ^ 32 ∧ IsRotation w.rotation (T w)) ∧ ∀ L : Layout Γ, L.S = S → 0 < L.size.val → ∃ W : World Γ,
          W.K = { K with blocks := L.blocks, size := L.size } ∧ W.O = O ∧ W.L = L ∧ W.key = x.pub ∧ W.part = k.part ∧ W.Agree
/-- On active sets with the party, the parts are those under the rule of FixedRamp. -/
def SameParts : Prop := ∀ ρ ∈ Coin.rows.take 10, ∀ (k : Keyed ρ) A, A.card = ρ.active → k.i ∈ A →
  k.part A = k.draw.part (shapeRule ρ (scaleOf ρ)) k.i A

/-- After load, key and name, some world with this key and the code's calls meets Agree and is joined to the request and the reply of
name, and start on any bytes gives the reply of its step, which the party matches. -/
def Feeds : Prop := ∀ [Keys] [Nonempty Scores.KeptWords] C, Obeys C → Proposes → Matrices → Prompt → Words64 →
  ∀ (desc stored cert : Slice U8) filed s, keygen.load desc filed stored cert = .ok (.Ok s) → ∃ ρ x k, IsStore s ρ x k ∧
    ∀ h X deal (set : Slice Usize) (ky : alloc.sync.Arc key.Key), key.Store.key s set = .ok (.Ok ky.val) →
    ∀ request most fresh p r, session.Pool.name ky request most fresh = .ok (.Ok (p, r)) →
      ∃ (W : World (coded ρ h (scaleOf ρ) X deal)) (y : Salt) (live : _), let st := Stage.named (bytes request.val) (bytes r.val)
        W.Agree ∧ W.key = x.pub ∧ W.part = k.part ∧ IsKey ky.val W.K ∧ Meets ky.val W.K W.O live ∧
        (∀ v, W.Same v st (.named y)) ∧ ∀ (m : Slice U8) v ok, Glaze.Runs (session.Pool.start p m) (W.step ok [] (.coins 0) (bytes m.val) st)
          fun r o => Res (fun a b => bytes a.val = b) r.1 o.1 ∧ W.Matched ok [] st (.named y) v (.coins 0) (bytes m.val) o

end Refine.Pingo
