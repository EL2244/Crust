import Refine.PingoHelped.Statement.Keys
import Refine.PingoHelped.Statement.Draws
/-! # From key generation to the steps

All claims but ThenKeys and Composes speak of the text alone, and none joins Reloads to ThenKeys. No claim says that honest parties get equal seeds or roots, that a run passes round 2
or 3 or meets the premises of Reloads, or that the public key of a loaded record belongs to the pieces of the store, and no witness reaches a
key. -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical
open pingo (Abort)
open Common (Bytes Dig Fq Pair)
open _root_.Pingo
open Refine.Mldsa (Gives read AllRed)
open Refine.Glaze (Flow label cshake stream digest two Runs)
open Refine.Pingo (P take num done need orElse ends many within lex hashed putBits getBits Record image' matrix Words64 Res Left IsRow IsSeeds Counts word Digest)
open List (ofFn range)
open glaze_helped
open pingo (Keys)
open Refine.Pingo (Crypto Obeys Proposes Matrices Prompt slice context didOf own IsRotation)
open Refine.Pingo.Run (coeffs)

/-- On one list of seeds, the carried pieces of all parties sum to the sum of all pieces, and the shares of a set that can be active to L
times this sum. -/
def Sums : Prop := ∀ k : Keyed, k.x.Valid → let total := (k.x.holders.map fun G => (k.piece G).getD 0).sum
  ((range k.x.row.N).map fun i => ({ k with i } : Keyed).carried).sum = total ∧
  ∀ A, k.x.CanBeActive A → ((members A).map fun i => ({ k with i } : Keyed).share A).sum = (k.x.line.lcm : ℤ) • total

/-- The runs s of all parties, on one plan on a row of Table 1 of specs/glaze-helped.md, name, description and list of coins, pass round 3 with the results y. -/
def Passed (x : Plan) (s : ℕ → Run) (m : ℕ → Bytes) (y : ℕ → (Run × Bytes) × Bytes) (sid did coins : Bytes) : Prop :=
  x.line ∈ online ∧ ∀ j < x.row.N, (s j).k.x = x ∧ (s j).k.i = j ∧ (s j).k.sid = sid ∧ (s j).did = did ∧ (m j).take (64 * x.row.N) = coins ∧
    ((s j).commit (m j)).run = some (.ok (y j))
/-- Before rounds 4 and 5 the relay gives each party the messages of all, joined by rising number. -/
def Forwards : Prop := ∀ (x : Plan) (g : ℕ → Bytes), ∀ n ∈ [2, 3], (∀ j, (g j).length = if n = 2 then 64 + x.part else 64) →
  (forwarded x n ((range x.row.N).map g) []).run = some (.ok ((range x.row.N).map fun _ => (range x.row.N).flatMap g, []))
/-- The one call of round 5 that signs gives a value on the record r. -/
def Run.Signs (C : Crypto) (s : Run) (r : Bytes) : Prop := let kid := hashed "pingo/key-id" r 64
  (C.sign (hashed "pingo/enrol-identity" s.lasting 32) context (kid ++ two s.k.i) (s.drawOn 4 kid 32)).isSome
/-- Such runs pass round 4 on the joined messages, and round 5 with one record, unless signing on it gives no value. -/
def Finishes : Prop := ∀ (C : Crypto) x s m y sid did coins, Passed x s m y sid did coins →
  ∃ record, ∀ j < x.row.N, let l := (range x.row.N).flatMap fun j => (y j).1.2
    let r : Run := { (y j).1.1 with listed := l }
    let o := (r.certify C ((range x.row.N).flatMap fun j => (y j).1.1.sd)).run
    ((y j).1.1.open l).run = some (.ok ((r, (y j).1.1.sd), [])) ∧
    ((∃ st sg, o = some (.ok ((record, st, sg), []))) ∨ o = some (.error .Own) ∧ ¬ r.Signs C record)
/-- With equal roots of pairs the masks cancel: the fraction is the sum of the carried pieces modulo 2^10, and t the sum of their images
less the image of the fraction. -/
def Cancels : Prop := ∀ (C : Crypto) x s m y sid did coins, Passed x s m y sid did coins →
  (∀ i < x.row.N, ∀ j < x.row.N, (y i).1.1.k.root (2 ^ i ||| 2 ^ j) = (y j).1.1.k.root (2 ^ j ||| 2 ^ i)) →
  ∀ j < x.row.N, ∀ r, (({ (y j).1.1 with listed := (range x.row.N).flatMap fun j => (y j).1.2 } : Run).certify C
      ((range x.row.N).flatMap fun j => (y j).1.1.sd)).run = some (.ok r) → ∃ z : Record, r.1.1 = recordText z ∧
    (z.rho = (y j).1.1.rho ∧ (z.steps.length = x.steps ∧ ∀ v ∈ z.steps, v < 2 ^ 10) ∧ z.t.length = 1536 ∧ ∀ v ∈ z.t, v < Common.q) ∧
    (∀ c < x.steps, ((z.steps[c]! : ℕ) : ZMod 1024) = ((((range x.row.N).map fun j => (coeffs (y j).1.1.k.carried)[c]!).sum : ℤ) : ZMod 1024)) ∧
    ∀ c, ((z.t[c.val]! : ℕ) : Fq) = ((range x.row.N).map fun j => Run.imageOf x (y j).1.1.rho (y j).1.1.k.carried c).sum -
      Run.imageOf x z.rho (fun c => (z.steps[c.val]! : ℕ), fun c => (z.steps[1280 + c.val]! : ℕ)) c

/-- If the runs agree with one list of seeds on the groups that they hold, t is the image of the sum of all pieces less that of the fraction. -/
def Joins : Prop := ∀ (C : Crypto) x s m y sid did coins (k : Keyed), x.Valid → Passed x s m y sid did coins → k.x = x →
  (∀ j < x.row.N, (y j).1.1.k.sid = k.sid ∧ (y j).1.1.k.salt = k.salt ∧ ∀ H ∈ (y j).1.1.k.held, (y j).1.1.k.seed H = k.seed H) →
  ∀ j < x.row.N, ∀ r, (({ (y j).1.1 with listed := (range x.row.N).flatMap fun j => (y j).1.2 } : Run).certify C
      ((range x.row.N).flatMap fun j => (y j).1.1.sd)).run = some (.ok r) → ∃ z : Record, r.1.1 = recordText z ∧
    (z.rho = (y j).1.1.rho ∧ (z.steps.length = x.steps ∧ ∀ v ∈ z.steps, v < 2 ^ 10) ∧ z.t.length = 1536 ∧ ∀ v ∈ z.t, v < Common.q) ∧
    ∀ c, ((z.t[c.val]! : ℕ) : Fq) = Run.imageOf x z.rho (x.holders.map fun G => (k.piece G).getD 0).sum c -
      Run.imageOf x z.rho (fun c => (z.steps[c.val]! : ℕ), fun c => (z.steps[1280 + c.val]! : ℕ)) c

/-- The string that round 5 gives, filed under the kid of its record and the party, is loaded under a certificate whose signatures verify, with the record, party, names and seeds of the run,
if the description passes (G0) and names and seeds have their lengths. -/
def Reloads : Prop := ∀ (C : Crypto) (s : Run) desc msg rest record stored sig (cert : Bytes),
  (setup C desc []).run = some (.ok ((s.k.x, s.keys), [])) → s.did = didOf desc → s.k.i < s.N → s.k.sid.length = 64 → s.k.salt.length = 64 →
  s.rho.length = 32 → (∀ H ∈ s.k.held, (s.k.seed H).length = 32) → (s.certify C msg).run = some (.ok ((record, stored, sig), rest)) →
  cert.length = 4627 * s.N → (∀ j < s.N, C.verify (identityOf s.keys j) context (hashed "pingo/key-id" record 64 ++ two j) (slice cert 4627 j)) →
  ∃ y k, (loaded C desc (hashed "pingo/key-id" record 64) s.k.i cert stored).run = some (.ok ((y, k), [])) ∧ recordText y = record ∧ k.x = s.k.x ∧ k.i = s.k.i ∧ k.sid = s.k.sid ∧
    k.salt = s.k.salt ∧ ∀ H ∈ k.held, k.seed H = s.k.seed H
/-- A store on a row of Table 1 of specs/glaze-helped.md with the plan, party, names and held seeds of a run that passed (G5) gives a key on each admitted signer set
with the party. -/
def ThenKeys : Prop := Words64 → ∀ s y (k k' : Keyed) (set active : Slice Usize), IsStore s y k' → k'.x.line ∈ online → k'.x = k.x → k'.i = k.i →
  k'.sid = k.sid → k'.salt = k.salt → (∀ H ∈ k'.held, k'.seed H = k.seed H) → k.Ends → k.Good → (∀ A ∈ k.x.rests k.i, (k.kappa A).isOk) →
  k.x.Admits (nats set.val) (nats active.val) → k.i ∈ nats set.val → ∃ z, key.Store.key s set active = .ok (.Ok z)

/-- A store that load gives is that of the text, and its group holds the digest of the description. On a row of Table 1 of specs/glaze-helped.md, a key that
Store::key gives on it has this group and meets the premise of Refines on keys, and the crate's own calls meet those on calls, with the draws Fix, Latent and Nonce at the shape of the text's rest and the matrix of
the record. The functions of engine, rotation and steering are not named here. -/
def Composes : Prop := ∀ [X : Keys] [Nonempty Scores.KeptWords] C, Obeys C → Proposes → Matrices → Prompt → Words64 →
  ∀ (desc stored cert : Slice U8) kid (i : Usize) s, keygen.load desc (kid, i) stored cert = .ok (.Ok s) → ∃ y k t,
    (loaded C (bytes desc.val) (bytes kid.val) i.val (bytes cert.val) (bytes stored.val)).run = some (.ok ((y, k), t)) ∧ IsStore s y k ∧
    bytes s.group.val.did.val = didOf (bytes desc.val) ∧
    ∀ Γ : Family, Counts Γ.places → k.x.row = Γ.row → k.x.line ∈ online → ∀ (set active : Slice Usize) z,
      key.Store.key s set active = .ok (.Ok z) → z.group = s.group ∧ ∃ (S : Place Γ ↪ Party Γ) (j : Place Γ),
        ofFn (S · |>.val) = placed (nats set.val) (nats active.val) ∧ (S j).val = k.i ∧
        IsKey z (signerOf k (Fips204.real.h y.pk 64) S j) ∧ let A (n : ℕ) := word ((Γ.actives n).map S)
        ∃ O T live, (∀ tr b n p, ∀ w ∈ O.twist tr b n p, w.shift.val < 2 ^ 32 ∧ IsRotation w.rotation (T w)) ∧
          @Meets { toPingo := X.toExt } z (own O Γ.row T
            (fun n => shapeOf Γ.row k.x.line.scale (k.rest (A n)) ((k.kappa (A n)).toOption.getD 0)) (Fips204.toMat (matrix y.rho))) live

end Refine.PingoHelped
