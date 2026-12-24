import Refine.PingoHelped.Statement.Heads
import Refine.PingoHelped.Statement.Nonce
import Refine.PingoHelped.Statement.Desk
import Refine.Pingo.Statement.Glue
/-! # The group, the store and the key of a signer

No claim joins t, the fraction or the public key of a record to the pieces that a store holds, and none gives the law of a draw. -/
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
open Refine.Pingo (IsPublicKey flat)

/-- g is the group of the record y on the plan x. -/
structure IsRecord (g : key.Group) (x : Plan) (y : Record) : Prop where
  plan : IsPlan g.plan x ∧ x.Valid
  row : IsRow g.d x.row ∧ g.d.row = g.plan.row.base ∧
    g.engine = if x.named then { g.d with row := { g.d.row with t := g.d.row.active } } else g.d
  names : bytes g.sid.val = y.sid ∧ bytes g.salt.val = y.salt ∧ bytes g.kid.val = hashed "pingo/key-id" (recordText y) 64
  draws : nonce.Samplers.of g.plan.row = .ok g.samplers ∧ pieces.Laws.new g.plan.row = .ok g.laws
  key : g.public.format = pingo.params.FORMAT ∧ Mldsa.IsMatrix g.public.a (matrix y.rho) ∧ bytes g.public.rho.val = y.rho ∧
    bytes g.public.pk.val = y.pk ∧ bytes g.public.tr.val = Fips204.real.h y.pk 64 ∧
    g.public.t0.val.flatMap (ints ·.val) = (range 1536).map (fun c => (y.high c).2) ∧
    (g.public.t1.val.flatMap (nats ·.val)).map Nat.cast = (range 1536).map fun c => (y.high c).1
  fraction : g.fraction.length = 11 ∧ AllRed g.fraction.val 11 ∧
    ∀ c < 2816, (((g.fraction.val[c / 256]!).val[c % 256]!).val : Fq) = (y.steps[c]! : ℕ) * (1024 : Fq)⁻¹
  steering : pingo.steer.Table.new g.public g.d.row.dev2 = .ok g.steering
  did : bytes g.did.val = y.did
/-- s holds the seeds of k for the group of y, and the pair keys with all holders. -/
structure IsStore (s : key.Store) (y : Record) (k : Keyed) : Prop where
  group : IsRecord s.group.val k.x y ∧ k.sid = y.sid ∧ k.salt = y.salt ∧ k.kid = bytes s.group.val.kid.val
  party : s.party.val = k.i ∧ k.i < k.x.row.N
  seeds : nats s.held.val = k.held ∧ bytes s.seeds.val = k.held.flatMap k.seed ∧ ∀ H ∈ k.held, (k.seed H).length = 32
  links : s.links.val.map (bytes ·.val) = (range k.x.row.N).map fun p => k.sigma (2 ^ k.i ||| 2 ^ p)

/-- On each valid plan, read takes any bytes, and gives the group of a record on the trusted description or a refusal. -/
def Records : Prop := Words64 → ∀ p x, IsPlan p x → x.Valid → ∀ (did : Digest) (b : Slice U8), key.Group.read p did b ⦃ r =>
  match (recorded x (bytes b.val)).run with
  | some (.ok y) => if y.1.did = bytes did.val then ∃ g, r = .Ok g ∧ g.plan = p ∧ IsRecord g x y.1 else r = .Err .Refused
  | _ => r = .Err .Malformed ⦄
/-- On a row of Table 1 of specs/glaze-helped.md, such a group meets the premises on samplers, steering and Combine, at the matrix of its seed and its t. -/
def Glues : Prop := Words64 → ∀ g x y, IsRecord g x y → x.line ∈ online → OnRow g.d x.row ∧ Samples g.samplers g.d g.public (matrix y.rho) ∧
  Verifies g (matrix y.rho) (flat g.fraction.val) ∧
  ∀ r, IsPublicKey g.public ((r, Fips204.toMat (matrix y.rho)), fun i => ((y.t[i.val]! : ℕ) : Fq))

/-- places takes any lists, and gives the parties by place or refuses. -/
def Placing : Prop := Words64 → ∀ (g : key.Group) x (set active : Slice Usize), IsPlan g.plan x → x.Valid → key.Group.places g set active ⦃ r =>
  Res (fun v l => nats v.val = l) r
    (if x.Admits (nats set.val) (nats active.val) then .ok (placed (nats set.val) (nats active.val)) else .error .Refused) ⦄
/-- The coordinator opens a pool for such lists and a layout of 1 to 2^16 attempts on a key for helpers online, and else refuses. -/
def Opens : Prop := Words64 → ∀ (Γ : Family) (g : alloc.sync.Arc key.Group) x y (set active : Slice Usize) (ℓ : pingo.engine.Layout),
  Counts Γ.places → IsRecord g.val x y → (x.Online → x.row = Γ.row) → let b := ℓ.blocks.val; let a := ℓ.attempts.val
  coordinator.Coordinator.new g set active ℓ ⦃ r =>
    if x.Online ∧ x.Admits (nats set.val) (nats active.val) ∧ b < 2 ^ 16 ∧ a < 2 ^ 16 ∧ 0 < b * a ∧ b * a ≤ 2 ^ 16 then
      ∃ co out, ∃ K : Signer Γ, r = .Ok (co, out) ∧ co.group = g ∧ ofFn K.party = placed (nats set.val) (nats active.val) ∧
        (K.blocks, K.size) = (b, a) ∧ bytes out.val = K.request b a ∧ let z := List.replicate 64 0; IsDesk co K ⟨z, z, z, z, [], none⟩
    else r = .Err .Refused ⦄

/-- approve takes any bytes and any approval. It refuses one for another description, and else gives the keys or the refusal of the text. -/
def Approves : Prop := Words64 → ∀ s y k (m : Slice U8) (a : key.Outside), IsStore s y k → Runs (key.Store.approve s m a)
  (if bytes a.did.val = y.did then (k.approve (Fips204.real.h y.pk 64) (bytes a.kid.val) a.party.val (bytes a.ctx.val) (bytes a.message.val) (bytes m.val)).run
    else some (.error .Refused))
  (Res fun r z => bytes r.val = z.1)

/-- key refuses lists that are no signer set with the party. On a row of Table 1 of specs/glaze-helped.md it else fails to end if the stream of a stock piece runs
short, refuses if a draw fails or a rest fails the key check, and else gives a key that meets the premises on key and shape. -/
def Stores : Prop := Words64 → ∀ s y k (set active : Slice Usize), IsStore s y k → let σ := nats set.val; let α := nats active.val
  (¬ (k.x.Admits σ α ∧ k.i ∈ σ) → key.Store.key s set active = .ok (.Err .Refused)) ∧
  ∀ Γ : Family, Counts Γ.places → k.x.row = Γ.row → k.x.line ∈ online → k.x.Admits σ α → k.i ∈ σ →
    ∃ (S : Place Γ ↪ Party Γ) (j : Place Γ), ofFn (S · |>.val) = placed σ α ∧ (S j).val = k.i ∧
      let K := signerOf k (Fips204.real.h y.pk 64) S j; let A (n : ℕ) := word ((Γ.actives n).map S)
      Runs (key.Store.key s set active) (if k.Ends then some () else none) fun r _ =>
        if k.Good ∧ ∀ n < K.turns, Γ.Active n j → (k.kappa (A n)).isOk then
          ∃ key, r = .Ok key ∧ key.group = s.group ∧ IsKey key K ∧ ∀ (n : ℕ) t, key.turns.val[n]? = some (some t) →
            ∃ κ, k.kappa (A n) = .ok κ ∧ IsShape t.shape Γ.row (shapeOf Γ.row k.x.line.scale (k.rest (A n)) κ)
        else r = .Err .Own

def Stored : Prop := Records ∧ Glues ∧ Placing ∧ Opens ∧ Approves ∧ Stores

end Refine.PingoHelped
