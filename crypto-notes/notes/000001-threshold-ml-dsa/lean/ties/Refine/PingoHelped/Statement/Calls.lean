import Refine.PingoHelped.Statement.Engine
import Refine.PingoHelped.Statement.Steps
import Rust.PingoHelped.Funs
/-! # The calls of a signer compute these steps -/
noncomputable section
namespace Refine.PingoHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open pingo (latent.fix latent.draw latent.twist latent.Twist.void latent.Twist.matrix steer.steer)
open pingo.engine (Engine Layout)
open Refine.Pingo.Signer (pooling coins)
open Glaze (Runs)
open Mldsa (AllRed)
variable {Γ : Family}

/-- The group is on a row, and its head and names are those of K. The engine reads T' in the place of T if a pool names its active set. -/
structure IsGroup (g : key.Group) (K : Signer Γ) : Prop where
  row : OnRow g.d Γ.row ∧ g.plan.row.base = g.d.row ∧ Counts Γ.places
  plan : (K.named ↔ g.plan.forms.val ≠ 0 ∨ g.plan.row.kind ≠ .Ramp) ∧ (K.online ↔ g.plan.forms.val = 0) ∧
    (K.free ↔ Γ.row.T < Γ.row.N ∧ g.plan.closed = false) ∧ g.plan.approvers.val = K.approvers
  engine : g.engine = if K.named then { g.d with row := { g.d.row with t := g.d.row.active } } else g.d
  names : bytes g.kid.val = K.kid ∧ bytes g.public.tr.val = K.tr
/-- The key of the code holds K, with kappa in the range of the key check. -/
structure IsKey (key : key.Key) (K : Signer Γ) : Prop where
  group : IsGroup key.group.val K
  set : nats key.set.val = K.signers ∧ nats key.active.val = K.active ∧ nats key.order.val = List.ofFn K.party ∧ key.place.val = K.j
  seeds : IsSeeds Γ.places key.seeds K.j (fun U => word (Seeds.group K.S U)) K.seed
  pairs : key.pairs.val.map (bytes ·.val) = List.ofFn K.pair ∧ key.links.val.map (bytes ·.val) = List.ofFn K.link
  turns : key.turns.length = K.turns ∧ ∀ n < K.turns, match key.turns.val[n]!, K.part n with
    | some t, some x => t.share.length = 5 ∧ AllRed t.share.val 5 ∧ flat t.share.val = x.1 ∧
        IntsAre t.shape.kappa.val (Relation.whole x.2) ∧ ∀ i, |x.2 i| ≤ 2 ^ 18
    | none, none => True
    | _, _ => False

/-- The parts of a key that the engine reads. -/
def partsOf (key : key.Key) : pingo.engine.Parts := ⟨key.group.val.engine, key.order.deref, key.place, key.seeds, key.pairs.deref⟩
/-- What the calls outside must meet under this key: each computes its function of O with no panic, and in these ranges. This asks
nothing on secrecy or on laws. live marks the engines of a pool with n attempts. First the engine, the rotation and the steering. -/
structure MeetsRest [Ext] (key : key.Key) (O : Outside) (live : Engine → ℕ → Prop) : Prop
    extends MeetsEngine (partsOf key) O live where
  twist : ∀ tr b k p, Runs (latent.twist tr b k p) (O.twist (bytes tr.val) b.val k.val p.val) fun r y => r = y ∧ r.shift.val < 2 ^ 32 ∧
    latent.Twist.void r = .ok (O.void r) ∧ (O.void r = false → latent.Twist.matrix r ⦃ m =>
      ints m.val = (List.ofFn fun i => List.ofFn (O.matrix r i)).flatten ∧ ∀ i j, |O.matrix r i j| < 2 ^ 25 ⦄)
  steer : ∀ mu (cells : Slice (Std.Array U16 256#usize)), cells.length = 6 → (∀ p ∈ cells.val, ∀ v ∈ p.val, v.val < 1024) →
    steer.steer key.group.val.steering mu cells key.group.val.d.row.active ⦃ r =>
      r = O.steer (bytes mu.val) (cells.val.flatMap (nats ·.val)) ∧ ∀ c ∈ r, ∀ v ∈ c.c.val, |v.val| ≤ 1 ⦄
/-- The same for the three draws. -/
structure Meets [Ext] (key : key.Key) (O : Outside) (live : Engine → ℕ → Prop) : Prop extends MeetsRest key O live where
  fix : ∀ d f i, Gives d f i → Runs (latent.fix d) (O.fix f i) fun r y => r.1 = y.1 ∧ Gives r.2 f y.2 ∧
    (∀ a ∈ r.1.a.val, |a.val| ≤ 2 ^ 14) ∧ r.1.u.val < 2 ^ 32
  /-- The shell is that of the rank, and the rounded radius lies in its range. -/
  latent : ∀ d f i x w, Gives d f i → O.Drew x w → Runs (latent.draw d x w) (O.latent x w f i) fun r y =>
    r.1 = y.1 ∧ Gives r.2 f y.2 ∧ r.1.g.length = 257 ∧ r.1.shell.val = Scores.shell (Scores.rank x.u.val w.shift.val) ∧
    Squares.least r.1.shell.val ≤ (r.1.rho.val + 2 ^ 99) / 2 ^ 100 ∧ (r.1.rho.val + 2 ^ 99) / 2 ^ 100 ≤ Scores.ends r.1.shell.val ∧
    ∀ v ∈ r.1.g.val, |v.val| < 2 ^ 96
  nonce : ∀ d f i n t (l : glaze.latent.Latent) (g : Slice I128), Gives d f i → key.turns.val[n]? = some (some t) → g.val = l.g.val.take 256 →
    (∃ x w f i j, O.Drew x w ∧ O.latent x w f i = some (l, j)) →
    Runs (nonce.build d key.group.val.samplers key.group.val.public t.shape g) (O.nonce n l f i) fun r y =>
      Gives r.2 f y.2 ∧ 5 ≤ r.1.y.length ∧ r.1.cells.length = 6 ∧
      (∀ p ∈ r.1.y.val, ∀ v ∈ p.val, |v.val| < 2 ^ 49) ∧ r.1.cells.val.flatMap (nats ·.val) = y.1.2 ∧
      y.1.1 = fun x => (((r.1.y.val[x.val / 256]!).val[x.val % 256]!).val : Fq)

/-- A call gave the reply or the refusal of its step, and left a pool that stands for the next state. -/
def Gave (Stands : session.Pool → Stage → Prop) (r : core.result.Result (alloc.vec.Vec U8) Abort × session.Pool) (y : Except Abort Bytes × Stage) : Prop :=
  Res (fun a b => bytes a.val = b) r.1 y.1 ∧ Stands r.2 y.2

/-- Each public call of a signer but stored, in the build with no feature, on any bytes and in any order, never panics, and gives the reply or the refusal of its step. It fails
to end only where a call outside or the draw of a score does. Stands says which layout and state a pool of the code holds: name makes it
true and each call keeps it, so the replies agree on each sequence of calls. -/
def Refines : Prop := ∀ [Ext], Words64 → ∀ (Γ : Family) (key : alloc.sync.Arc key.Key) (K : Signer Γ) O live,
  IsKey key.val K → Meets key.val O live → ∃ Stands : ℕ × ℕ → session.Pool → Stage → Prop,
    (∀ request (most : Layout) fresh, Runs (session.Pool.name key request most fresh)
      (K.opens (most.blocks.val, most.attempts.val) (bytes fresh.val) (bytes request.val)).run (Res fun r y =>
        bytes r.2.val = y.1.1 ∧ Stands y.1.2.1 r.1 y.1.2.2)) ∧
    ∀ ℓ p s, Stands ℓ p s → let K := { K with blocks := ℓ.1, size := ℓ.2 }; (∀ x : Slice U8, let m := bytes x.val
      Runs (session.Pool.start p x) (pooling (K.start O) m s) (Gave (Stands ℓ)) ∧
      Runs (session.Pool.coins p x) (pooling (coins O) m s) (Gave (Stands ℓ)) ∧
      Runs (session.Pool.toss p x) (pooling K.toss m s) (Gave (Stands ℓ)) ∧
      Runs (session.Pool.ready p x) (pooling K.ready m s) (fun r y => Res (fun _ b => b = []) r.1 y.1 ∧ Stands ℓ r.2 y.2) ∧
      (∀ fresh, Runs (session.Pool.roots p x fresh) (pooling (K.roots O (bytes fresh.val)) m s) (Gave (Stands ℓ)) ∧
        Runs (session.Pool.commit p x fresh) (blocking (fun y tr _ b => K.commit O y tr b (bytes fresh.val)) m s) (Gave (Stands ℓ)) ∧
        Runs (session.Pool.score p x fresh) (blocking (fun y _ _ b => K.score O y b (bytes fresh.val)) m s) (Gave (Stands ℓ))) ∧
      (∀ a : session.Approval, Runs (session.Pool.approve p x a) (Refine.Pingo.described (bytes key.val.group.val.did.val) (bytes a.did.val)
        (K.approve (bytes a.kid.val) (nats a.set.val) a.party.val (bytes a.ctx.val) (bytes a.message.val) m) s) (Gave (Stands ℓ))) ∧
      Runs (session.Pool.help p x) (K.help m s) (Gave (Stands ℓ)) ∧
      Runs (session.Pool.prove p x) (blocking (fun y tr _ b => K.prove O y tr b) m s) (Gave (Stands ℓ)) ∧
      Runs (session.Pool.answer p x) (blocking (fun y tr r b => K.answer O y tr r b) m s) (Gave (Stands ℓ))) ∧
    (∀ b, session.Pool.ahead p b ⦃ r p' => Res (fun _ _ => True) r (ahead b.val s).1 ∧ Stands ℓ p' (ahead b.val s).2 ⦄ ∧
      session.Pool.close p b ⦃ p' => Stands ℓ p' (close b.val s) ⦄) ∧
    session.Pool.roots_due p ⦃ r => r = match s with | .coins _ e => O.verdict e | _ => false ⦄

end Refine.PingoHelped
