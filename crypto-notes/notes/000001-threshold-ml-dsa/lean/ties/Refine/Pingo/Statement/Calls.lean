import Refine.Pingo.Statement.Steps
/-! # The calls of a signer compute these steps -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Mldsa (AllRed)
variable {Γ : Family}

/-- The key of the code holds K, on a row of the model, with kappa in the range of the key check. -/
structure IsKey (key : key.Key) (K : Signer Γ) : Prop where
  row : OnRow key.group.val.d Γ.row ∧ Counts Γ.places
  names : bytes key.group.val.kid.val = K.kid ∧ bytes key.group.val.public.tr.val = K.tr
  set : nats key.set.val = List.ofFn K.party ∧ key.place.val = K.j
  seeds : IsSeeds Γ.places key.seeds K.j (fun U => word (Seeds.group K.S U)) K.seed
  pairs : key.pairs.val.map (bytes ·.val) = List.ofFn K.pair
  turns : key.turns.length = Γ.turns ∧ ∀ n < Γ.turns, match key.turns.val[n]!, K.part n with
    | some t, some x => t.share.length = 5 ∧ AllRed t.share.val 5 ∧ flat t.share.val = x.1 ∧
        IntsAre t.shape.kappa.val (Relation.whole x.2) ∧ ∀ i, |x.2 i| ≤ 2 ^ 18
    | none, none => True
    | _, _ => False

/-- x and w are results of fix and twist. -/
def Outside.Drew (O : Outside) (x : latent.Fixed) (w : latent.Twist) : Prop :=
  (∃ f i j, O.fix f i = some (x, j)) ∧ ∃ tr b k p, O.twist tr b k p = some w

/-- What the calls outside must meet under this key: each computes its function of O with no panic, and in these ranges. This asks
nothing on secrecy or on laws. live marks the engines of a pool with n attempts. Statement.Engine shows this part for the code's own. -/
structure MeetsEngine (key : key.Key) (O : Outside) (live : engine.Engine → ℕ → Prop) : Prop where
  start : ∀ pid (ℓ : engine.Layout), 0 < ℓ.blocks.val * ℓ.attempts.val → ℓ.blocks.val * ℓ.attempts.val ≤ 2 ^ 16 →
    Runs (engine.Engine.start key pid ℓ) (O.start (bytes pid.val) ℓ.blocks.val ℓ.attempts.val) fun r y =>
      r.1 = y.1 ∧ bytes r.2.val = y.2 ∧ live r.1 (ℓ.blocks.val * ℓ.attempts.val)
  verdict : ∀ e, engine.Engine.at_verdict e = .ok (O.verdict e)
  step : ∀ e n reply, live e n → Runs (engine.Engine.step e key reply) (O.step e (bytes reply.val)) (Res fun
    | .Send e' out, .inl y => e' = y.1 ∧ bytes out.val = y.2 ∧ live e' n
    | .Pass c, .inr y => nats c.masked.val = y.1 ∧ bytes c.digest.val = y.2 ∧ c.masked.length = n
    | _, _ => False)
/-- The same for the rotation and the steering. Statement.Steering shows it for the code's own, under laws on the two calls that read floats, which are not translated. -/
structure MeetsRest [Ext] (key : key.Key) (O : Outside) (live : engine.Engine → ℕ → Prop) : Prop extends MeetsEngine key O live where
  twist : ∀ tr b k p, Runs (latent.twist tr b k p) (O.twist (bytes tr.val) b.val k.val p.val) fun r y => r = y ∧ r.shift.val < 2 ^ 32 ∧
    latent.Twist.void r = .ok (O.void r) ∧ (O.void r = false → latent.Twist.matrix r ⦃ m =>
      ints m.val = (List.ofFn fun i => List.ofFn (O.matrix r i)).flatten ∧ ∀ i j, |O.matrix r i j| < 2 ^ 25 ⦄)
  steer : ∀ mu (cells : Slice (Std.Array U16 256#usize)), cells.length = 6 → (∀ p ∈ cells.val, ∀ v ∈ p.val, v.val < 1024) →
    steer.steer key.group.val.steering mu cells key.group.val.d.row.active ⦃ r =>
      r = O.steer (bytes mu.val) (cells.val.flatMap (nats ·.val)) ∧ ∀ c ∈ r, ∀ v ∈ c.c.val, |v.val| ≤ 1 ⦄
/-- The same for the three draws. Statement.Joined shows it for the code's own, if rotations, group and shapes are in their ranges and each queue of the
rounding ends within 2^56 turns on all seeds (Prompt, which is not shown). -/
structure Meets [Ext] (key : key.Key) (K : Signer Γ) (O : Outside) (live : engine.Engine → ℕ → Prop) : Prop extends MeetsRest key O live where
  fix : ∀ d f i, Gives d f i → Runs (latent.fix d) (O.fix f i) fun r y => r.1 = y.1 ∧ Gives r.2 f y.2 ∧
    (∀ a ∈ r.1.a.val, |a.val| ≤ 2 ^ 14) ∧ r.1.u.val < 2 ^ 32
  /-- The shell is that of the rank, and the rounded radius lies in its range. -/
  latent : ∀ d f i x w, Gives d f i → O.Drew x w → Runs (latent.draw d x w) (O.latent x w f i) fun r y =>
    r.1 = y.1 ∧ Gives r.2 f y.2 ∧ r.1.g.length = 257 ∧ r.1.shell.val = Scores.shell (Scores.rank x.u.val w.shift.val) ∧
    Squares.least r.1.shell.val ≤ (r.1.rho.val + 2 ^ 99) / 2 ^ 100 ∧ (r.1.rho.val + 2 ^ 99) / 2 ^ 100 ≤ Scores.ends r.1.shell.val ∧
    ∀ v ∈ r.1.g.val, |v.val| < 2 ^ 96
  nonce : ∀ d f i n t (l : glaze.latent.Latent) (g : Slice I128), Gives d f i → key.turns.val[n]? = some (some t) → g.val = l.g.val.take 256 →
    (∃ x w f i j, O.Drew x w ∧ O.latent x w f i = some (l, j)) → Runs (nonce.build d key.group.val t g) (O.nonce n l f i) fun r y => Gives r.2 f y.2 ∧ 5 ≤ r.1.y.length ∧ r.1.cells.length = 6 ∧
      (∀ p ∈ r.1.y.val, ∀ v ∈ p.val, |v.val| < 2 ^ 49) ∧ r.1.cells.val.flatMap (nats ·.val) = y.1.2 ∧
      y.1.1 = fun x => (((r.1.y.val[x.val / 256]!).val[x.val % 256]!).val : Fq)

/-- Name reads the layout, and opens a pool if the request names the signer set and a layout that the caller allows. -/
def opens (K : Signer Γ) (most : ℕ × ℕ) (fresh : Bytes) : P (Bytes × (ℕ × ℕ) × Stage) := do
  let request ← get
  let _ ← take (2 * Γ.row.T)
  let blocks ← num
  let size ← num
  done
  need (request = Pingo.request (List.ofFn K.party) blocks size ∧ 0 < blocks * size ∧ blocks * size ≤ 2 ^ 16 ∧
    blocks ≤ most.1 ∧ size ≤ most.2) .Refused
  let x := read (stream cshake "pingo/fresh" [fresh]) 0 32
  pure (x, (blocks, size), .named request x)

/-- A call gave the reply or the refusal of its step, and left a pool that stands for the next state. -/
def Gave (Stands : session.Pool → Stage → Prop) (r : core.result.Result (alloc.vec.Vec U8) Abort × session.Pool) (y : Except Abort Bytes × Stage) : Prop :=
  Res (fun a b => bytes a.val = b) r.1 y.1 ∧ Stands r.2 y.2

/-- Each public call of a signer but stored, in the build with no feature, on any bytes and in any order, never panics, and gives the reply or the refusal of its step. It fails
to end only where a call outside or the draw of a score does. Stands says which layout and state a pool of the code holds: name makes it
true and each call keeps it, so the replies agree on each sequence of calls. -/
def Refines : Prop := ∀ [Ext], Words64 → ∀ (Γ : Family) (key : alloc.sync.Arc key.Key) (K : Signer Γ) O live,
  IsKey key.val K → Meets key.val K O live → ∃ Stands : ℕ × ℕ → session.Pool → Stage → Prop,
    (∀ request (most : engine.Layout) fresh, Runs (session.Pool.name key request most fresh)
      (opens K (most.blocks.val, most.attempts.val) (bytes fresh.val) (bytes request.val)).run (Res fun r y =>
        bytes r.2.val = y.1.1 ∧ Stands y.1.2.1 r.1 y.1.2.2)) ∧
    ∀ ℓ p s, Stands ℓ p s → let K := { K with blocks := ℓ.1, size := ℓ.2 }; (∀ x : Slice U8, let m := bytes x.val
      Runs (session.Pool.start p x) (Signer.pooling (K.start O) m s) (Gave (Stands ℓ)) ∧
      Runs (session.Pool.coins p x) (Signer.pooling (Signer.coins O) m s) (Gave (Stands ℓ)) ∧
      Runs (session.Pool.toss p x) (Signer.pooling K.toss m s) (Gave (Stands ℓ)) ∧
      Runs (session.Pool.ready p x) (Signer.pooling K.ready m s) (fun r y => Res (fun _ b => b = []) r.1 y.1 ∧ Stands ℓ r.2 y.2) ∧
      (∀ fresh, Runs (session.Pool.roots p x fresh) (Signer.pooling (K.roots O (bytes fresh.val)) m s) (Gave (Stands ℓ)) ∧
        Runs (session.Pool.commit p x fresh) (blocking (fun y tr _ b => K.commit O y tr b (bytes fresh.val)) m s) (Gave (Stands ℓ)) ∧
        Runs (session.Pool.score p x fresh) (blocking (fun y _ _ b => K.score O y b (bytes fresh.val)) m s) (Gave (Stands ℓ))) ∧
      (∀ a : session.Approval, Runs (session.Pool.reveal_for p x a) (described (bytes key.val.group.val.did.val) (bytes a.did.val)
        (K.revealFor (bytes a.kid.val) (nats a.set.val) a.party.val (bytes a.ctx.val) (bytes a.message.val) m) s) (Gave (Stands ℓ))) ∧
      Runs (session.Pool.prove p x) (blocking (fun y tr _ b => K.prove O y tr b) m s) (Gave (Stands ℓ)) ∧
      Runs (session.Pool.answer p x) (blocking (fun y tr r b => K.answer O y tr r b) m s) (Gave (Stands ℓ))) ∧
    (∀ b, session.Pool.ahead p b ⦃ r p' => Res (fun _ _ => True) r (ahead b.val s).1 ∧ Stands ℓ p' (ahead b.val s).2 ⦄ ∧
      session.Pool.close p b ⦃ p' => Stands ℓ p' (close b.val s) ⦄) ∧
    session.Pool.roots_due p ⦃ r => r = match s with | .coins _ e => O.verdict e | _ => false ⦄

end Refine.Pingo
