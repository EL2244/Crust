import Refine.PingoHelped.Statement.DealtSteps
import Rust.PingoHelpedDealtCalls.Funs
/-! # The calls of a signer on dealt masks compute these steps -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open pingo.engine (Layout)
open dealt.engine (Engine)
open dealt.session (Pool.name Pool.start Pool.coins Pool.roots Pool.toss Pool.link Pool.ready Pool.close Pool.roots_due)
open dealt.session.block (Pool.commit Pool.approve Pool.help Pool.score Pool.prove Pool.answer)
open Glaze (Runs)
open Mldsa (AllRed)
open List (range)
open dealt

def Five (v : List Mldsa.Poly) (y : Common.Vec 5 Fq) : Prop := v.length = 5 ∧ AllRed v 5 ∧ flat v = y
/-- The key of the code holds S. Its groups rise, and those of one or two places have the seeds of S. -/
structure IsKey (key : key.dealt.Key) (S : Signer) : Prop where
  group : IsGroup key.group.val S.toGroup
  place : key.groups.me.val = S.j ∧ S.j < 25 ∧ nats key.groups.set.val = range 25
  pairs : (nats key.groups.groups.val).Pairwise (· < ·) ∧ ∀ q < 25, ∃ i : ℕ, (nats key.groups.groups.val)[i]? = some (2 ^ S.j ||| 2 ^ q) ∧
    (key.groups.seeds.val.map (bytes ·.val))[i]? = some (S.pair q)
  turn : Five key.turn.share.val S.share ∧ IntsAre key.turn.shape.kappa.val (Relation.whole S.κ) ∧ ∀ i, |S.κ i| ≤ 2 ^ 18
/-- What a signer keeps of the engine, for the layout ℓ. -/
def IsPassed (ℓ : ℕ × ℕ) (c : engine.Passed) (y : Passed) : Prop := let n := 13 * (ℓ.1 * ℓ.2 + ℓ.1) + 160
  nats c.coins.masked.val = y.coins ∧ bytes c.coins.digest.val = y.digest ∧ nats c.own.val = y.own ∧ c.points.val.map (nats ·.val) = y.points ∧
  y.coins.length = ℓ.1 * ℓ.2 ∧ y.own.length = n ∧ (∀ b ∈ y.own, b ≤ 1) ∧ y.points.length = 25 ∧ ∀ v ∈ y.points, v.length = n
def IsMade (D : Deal) (m : deal.Made) (y : Made) : Prop := bytes m.listing.val = y.listing ∧ bytes m.root.val = y.root ∧ AreFp m.zero.val y.zero ∧
  AreFp m.own.val y.own ∧ nats m.own_small.val = y.small ∧ y.listing.length < 2 ^ 40 ∧ y.zero.length = D.residues ∧ y.own.length = D.residues ∧
  y.small.length = D.small
def IsDrafts (j : ℕ) (r : deal.Drafts) (y : Drafts) : Prop := r.me.val = j ∧ IsPoints r.points y
def FixedIn (x : attempt.Fixed) : Prop := (∀ a ∈ x.base.a.val, |a.val| ≤ 2 ^ 14) ∧ ∀ u ∈ x.u.val, u.val < 2 ^ 17
def IsMatrix (O : Outside) (m : List I32) (w : attempt.Twist) : Prop :=
  ints m = (List.ofFn fun i => List.ofFn (O.matrix w i)).flatten ∧ (∀ i j, |O.matrix w i j| < 2 ^ 25) ∧ ∀ s ∈ w.shifts.val, s.val < 2 ^ 17
/-- x came from fix and w from twist, and l came from such values. -/
def Outside.Drew (O : Outside) (x : attempt.Fixed) (w : attempt.Twist) : Prop :=
  (∃ f i j, O.fix f i = some (x, j)) ∧ ∃ tr b k q, O.twist tr b k q = some w
def Outside.Gave (O : Outside) (l : glaze.latent.Latent) : Prop := ∃ x w f i y j, O.Drew x w ∧ O.latent x w f i = some ((l, y), j)

/-- What the calls outside must meet under this key: each computes its function of O with no panic, and in these ranges. This asks
nothing on secrecy or on laws. live marks the engines of a pool with its layout. First the engine and the secret side of deals. -/
structure MeetsDeals [Dealing] (key : key.dealt.Key) (O : Outside) (live : Engine → ℕ × ℕ → Prop) : Prop where
  start : ∀ pid (ℓ : Layout), 0 < ℓ.blocks.val * ℓ.attempts.val → ℓ.blocks.val * ℓ.attempts.val ≤ 2 ^ 16 →
    Runs (Engine.start ⟨key.group.val.d, key.groups⟩ pid ℓ) (O.start (bytes pid.val) ℓ.blocks.val ℓ.attempts.val) fun r y =>
      r.1 = y.1 ∧ bytes r.2.val = y.2 ∧ live r.1 (ℓ.blocks.val, ℓ.attempts.val)
  last : ∀ e, Engine.at_last e = .ok (O.last e)
  step : ∀ e ℓ reply note, live e ℓ → Runs (Engine.step e ⟨key.group.val.d, key.groups⟩ reply note) (O.step e (bytes reply.val) (bytes note.val)) (Res fun
    | .Send e' out, .inl y => e' = y.1 ∧ bytes out.val = y.2 ∧ live e' ℓ
    | .Pass c, .inr y => IsPassed ℓ c y
    | _, _ => False)
  make : ∀ d D, IsDeal d D → D.a = key.group.val.plan.receivers.val → D.dealer = key.groups.me.val →
    Runs (deal.Deal.make d key.groups) (O.make D) (IsMade D)
  drafts : ∀ d D, IsDeal d D → D.a = key.group.val.plan.receivers.val → D.dealer ≠ key.groups.me.val →
    Runs (deal.Deal.drafts d key.groups) (O.drafts D) (IsDrafts key.groups.me.val)
/-- The same for the draws, the rotation, the steering and the score. -/
structure Meets [Dealing] (key : key.dealt.Key) (O : Outside) (live : Engine → ℕ × ℕ → Prop) : Prop extends MeetsDeals key O live where
  fix : ∀ d f i, Gives d f i → Runs (attempt.fix d) (O.fix f i) fun r y => r.1 = y.1 ∧ Gives r.2 f y.2 ∧ FixedIn r.1
  twist : ∀ tr b k q, Runs (attempt.twist tr b k q) (O.twist (bytes tr.val) b.val k.val q.val) fun r y => r = y ∧
    attempt.Twist.void r = .ok (O.void r) ∧ (O.void r = false → attempt.Twist.matrix r ⦃ m => IsMatrix O m.val r ⦄)
  latent : ∀ d f i x w, Gives d f i → O.Drew x w → Runs (attempt.draw d x w) (O.latent x w f i) fun r y =>
    (r.1, r.2.2) = y.1 ∧ Gives r.2.1 f y.2 ∧ r.2.2.base.a = x.base.a ∧ r.2.2.u = x.u ∧ r.1.g.length = 257 ∧ r.1.shell.val < 16 ∧ |r.1.rho.val| < 2 ^ 119
  nonce : ∀ d f i (l : glaze.latent.Latent) (g : Slice I128), Gives d f i → g.val = l.g.val.take 256 → O.Gave l →
    Runs (nonce.build d key.group.val.samplers key.group.val.public key.turn.shape g) (O.nonce l f i) fun r y =>
      Gives r.2 f y.2 ∧ 5 ≤ r.1.y.length ∧ r.1.cells.length = 6 ∧ (∀ p ∈ r.1.y.val, ∀ v ∈ p.val, |v.val| < 2 ^ 49) ∧
      r.1.cells.val.flatMap (nats ·.val) = y.1.2 ∧ y.1.1 = fun x => (((r.1.y.val[x.val / 256]!).val[x.val % 256]!).val : Fq)
  steer : ∀ mu (cells : Slice (Std.Array U16 256#usize)), cells.length = 6 → (∀ p ∈ cells.val, ∀ v ∈ p.val, v.val < 2 ^ 11) →
    glaze.steer.steer key.steering mu cells 25#usize ⦃ r => r = O.steer (bytes mu.val) (cells.val.flatMap (nats ·.val)) ∧ ∀ c ∈ r, ∀ v ∈ c.c.val, |v.val| ≤ 1 ⦄
  score : ∀ d f i (c : glaze.steer.Pick) l, Gives d f i → (∀ v ∈ c.c.val, |v.val| ≤ 1) → O.Gave l →
    Runs (pingo.score.rounded d key.group.val.d key.turn.shape.kappa c.c l) (O.score c l f i) fun r y =>
      r.1.map (·.val) = y.1 ∧ Gives r.2 f y.2 ∧ ∀ n ∈ y.1, |n| < 2 ^ 40

/-! ## Which state a pool of the code holds -/
section
variable (S : Signer) (O : Outside) (live : Engine → ℕ × ℕ → Prop) (pid tr : Bytes) (b : ℕ)
def EarlyIs (e : dealt.session.block.Early) (y : Early) : Prop := bytes e.seed.val.val = y.seed ∧ IsMade (S.blockDeal pid b S.j) e.made y.made ∧
  y.leaves.length = S.size ∧ IsTree (input pid [b, S.j]) y.leaves e.nodes.val
def DrawnIs (d : dealt.session.block.Drawn) (a : List Try) : Prop := a.length = S.size ∧ d.fixed.val = a.map (·.fixed) ∧
  d.salts.val.val.map (bytes ·.val) = a.map (·.salt) ∧ d.void.val = a.map (·.void) ∧ d.latents.val = a.map (·.latent) ∧
  List.Forall₂ (fun v y => Five v.val.val y.nonce) d.nonces.val a ∧ ∀ (k : ℕ) z, a[k]? = some z → FixedIn z.fixed ∧ O.Gave z.latent ∧
    z.latent.shell.val < 16 ∧ |z.latent.rho.val| < 2 ^ 119 ∧ ∃ w ∈ O.twist tr b k S.j, z.void = O.void w
def BlockIs : dealt.session.block.Block → Block → Prop
  | .Rooted e, .rooted y => EarlyIs S pid b e y
  | .Committed e d, .committed y a sd cm => EarlyIs S pid b e y ∧ DrawnIs S O tr b d a ∧ bytes d.sd.val.val = sd ∧ bytes d.cm.val = cm
  | .Bound e d x, .bound y a ct mu cms padded => EarlyIs S pid b e y ∧ DrawnIs S O tr b d a ∧ bytes x.ct.val = ct ∧ bytes x.mu.val = mu ∧
      bytes x.cms.val = cms ∧ bytes x.padded.val = padded ∧ cms.length = 64 * 25
  | .Scored e d ct s, .scored y a ct' picks sent => EarlyIs S pid b e y ∧ DrawnIs S O tr b d a ∧ bytes ct.val = ct' ∧ picks.length = S.size ∧
      s.picks.val = picks.map (·.map (·.1)) ∧ ints s.scores.val.val = picks.map (·.elim 0 (·.2)) ∧ nats s.sent.val = sent ∧ sent.length = S.size ∧
      ∀ (k : ℕ) c n, picks[k]? = some (some (c, n)) → (∀ v ∈ c.c.val, |v.val| ≤ 1) ∧ |n| < 2 ^ 40 ∧ ∀ z ∈ a[k]?, z.void = false
  | .Proved q, .proved y => bytes q.ct.val = y.ct ∧ q.k.val = y.k ∧ q.pick = y.pick ∧ (∀ v ∈ y.pick.c.val, |v.val| ≤ 1) ∧ q.sent.val = y.sent ∧
      bytes q.proof.val = y.proof ∧ y.proof.length < 2 ^ 32 ∧ q.shifts = y.twist.shifts ∧ IsMatrix O q.matrix.val y.twist ∧
      IsMade (S.blockDeal pid b S.j) q.made y.made ∧ Five q.nonce.val.val y.nonce
  | .Used, .used => True
  | _, _ => False
/-- r holds x, with count common parts of len bytes. -/
def PoolIs (count len : ℕ) (r : dealt.session.Rooted) (x : Pool) : Prop := bytes r.pid.val = x.pid ∧ IsPassed (S.blocks, S.size) r.passed x.passed ∧
  owned r.common.val = x.common ∧ x.common.length = count ∧ (∀ c ∈ x.common, c.length = len) ∧
  List.Forall₂ (fun v w => AreFp v.val w) r.pooled.val x.pooled ∧ x.pooled.length = count ∧ (∀ v ∈ x.pooled, v.length = S.pooled) ∧
  r.blocks.length = S.blocks ∧ x.blocks.length = S.blocks ∧ r.ahead.length = S.blocks ∧ x.ahead.length = S.blocks ∧
  ∀ b < S.blocks, (∀ u ∈ r.blocks.val[b]?, BlockIs S O x.pid tr b u x.blocks[b]!) ∧ (x.blocks[b]! = .used ∨ ∀ v ∈ r.ahead.val[b]?, if x.ahead[b]! then
    List.Forall₂ (fun d q => ∃ y ∈ O.drafts (S.blockDeal x.pid b q), IsDrafts S.j d y) v.val S.others else v.val = [])
def StageIs : dealt.session.Stage → Stage → Prop
  | .Named request fresh, .named request' fresh' => bytes request.val = request' ∧ bytes fresh.val = fresh' ∧ request'.length < 2 ^ 16
  | .Coins pid e, .coins pid' e' => bytes pid.val = pid' ∧ e = e' ∧ live e (S.blocks, S.size)
  | .Rooted r s, .rooted x s' => (∀ tr, PoolIs S O tr 1 S.rootedLength r x) ∧ bytes s.val.val = s'
  | .Tossed r lst, .tossed x lst' => (∀ tr, PoolIs S O tr 25 S.rootedLength r x) ∧ bytes lst.val = lst'
  | .Linked r k, .linked x tr message own => PoolIs S O tr 25 S.rootedLength r x ∧ bytes k.tr.val = tr ∧ bytes k.message.val = message ∧
      64 ≤ message.length ∧ message.length < 2 ^ 40 ∧ AreFp k.points.val.val own ∧ own.length = sharings S.twins
  | .Ready r k, .ready x tr linked v => PoolIs S O tr 25 (64 * S.blocks) r x ∧ bytes k.tr.val = tr ∧ bytes k.linked.val = linked ∧
      IsK k.values.val.1 v.1 ∧ IsL k.values.val.2 v.2
  | .Ended, .ended => True
  | _, _ => False
/-- The pool p has the key, the layout of S and the state s. -/
def Stands (key : key.dealt.Key) (p : dealt.session.Pool) (s : Stage) : Prop := p.key.val = key ∧ IsLayout p.layout S.toGroup ∧ StageIs S O live p.stage s
end
/-- A call gave the reply or the refusal of its step, and left a pool that stands for the next state. -/
def Gave (R : dealt.session.Pool → Stage → Prop) (r : core.result.Result (alloc.vec.Vec U8) Abort × dealt.session.Pool) (y : Except Abort Bytes × Stage) : Prop :=
  Res (fun a b => bytes a.val = b) r.1 y.1 ∧ R r.2 y.2

/-! ## Claims

Each public call of a pool but stored, in the build with no feature, on any bytes and in any state, never panics and gives the reply or the refusal of its step. It fails to end only where
a call outside or a draw from a stream does. -/

/-- The frame of all claims: a key, calls outside that meet their laws, a pool that stands for s, and a request x. -/
def OnPools (C : ∀ [Dealing], Signer → Outside → (dealt.session.Pool → Stage → Prop) → dealt.session.Pool → Stage → Slice U8 → Prop) : Prop :=
  ∀ [Dealing], Words64 → ∀ key S O live p s x, IsKey key S → Meets key O live → Stands S O live key p s → C S O (Stands S O live key) p s x

def Opens' : Prop := ∀ [Dealing], Words64 → ∀ (key : alloc.sync.Arc key.dealt.Key) S O live request (most : Layout) fresh, IsKey key.val S →
  Runs (Pool.name key request most fresh) (Signer.opens (most.blocks.val, most.attempts.val) (bytes fresh.val) (bytes request.val)).run
    (Res fun r y => bytes r.2.val = y.1.1 ∧ Stands { S with blocks := y.1.2.1.1, size := y.1.2.1.2 } O live key.val r.1 y.1.2.2)
def Coins : Prop := OnPools fun S O R p s x => Runs (Pool.start p x) (Signer.pooling (S.start O) (bytes x.val) s) (Gave R) ∧
  (∀ u, Runs (Pool.coins p x u) (Signer.pooling (S.coins O (bytes u.val)) (bytes x.val) s) (Gave R)) ∧
  Pool.roots_due p ⦃ r => r = match s with | .coins _ e => O.last e | _ => false ⦄
def Roots : Prop := OnPools fun S O R p s x => ∀ u v,
  Runs (Pool.roots p x u v) (Signer.pooling (S.roots O (bytes u.val) (bytes v.val)) (bytes x.val) s) (Gave R)
def Tosses : Prop := OnPools fun S O R p s x => Runs (Pool.toss p x) (Signer.pooling (S.toss O) (bytes x.val) s) (Gave R)
def Links : Prop := OnPools fun S O R p s x => ∀ u, Runs (Pool.link p x u) (Signer.pooling (S.link O (bytes u.val)) (bytes x.val) s) (Gave R)
def Readies : Prop := OnPools fun S O R p s x =>
  Runs (Pool.ready p x) (Signer.pooling (S.ready O) (bytes x.val) s) fun r y => Res (fun _ b => b = []) r.1 y.1 ∧ R r.2 y.2
def Closes : Prop := OnPools fun S O R p s _ => ∀ b, Runs (dealt.session.Pool.ahead p b) (S.ahead O b.val s) (fun r y => Res (fun _ _ => True) r.1 y.1 ∧ R r.2 y.2) ∧
  Pool.close p b ⦃ p' => R p' (S.close b.val s) ⦄
def Commits : Prop := OnPools fun S O R p s x => ∀ u,
  Runs (Pool.commit p x u) (S.blocking (fun y tr _ _ b => S.commit O y tr b (bytes u.val)) (bytes x.val) s) (Gave R)
def Reveals : Prop := OnPools fun S _ R p s x => (∀ a : glaze_helped.session.Approval, Runs (Pool.approve p x a)
    (Refine.Pingo.described (bytes p.key.val.group.val.did.val) (bytes a.did.val)
      (S.approve (bytes a.kid.val) (nats a.set.val) a.party.val (bytes a.ctx.val) (bytes a.message.val) (bytes x.val)) s) (Gave R)) ∧
  Runs (Pool.help p x) (S.blocking (fun y _ l _ b => S.reveal y l b false none) (bytes x.val) s) (Gave R)
def Scores : Prop := OnPools fun S O R p s x => ∀ u,
  Runs (Pool.score p x u) (S.blocking (fun y _ _ _ b => S.score O y b (bytes u.val)) (bytes x.val) s) (Gave R)
def Proves : Prop := OnPools fun S O R p s x => ∀ u,
  Runs (Pool.prove p x u) (S.blocking (fun y tr _ _ b => S.prove O y tr b (bytes u.val)) (bytes x.val) s) (Gave R)
def Answers : Prop := OnPools fun S O R p s x => Runs (Pool.answer p x) (S.blocking (fun y tr _ v b => S.answer O y tr v b) (bytes x.val) s) (Gave R)

end Refine.PingoHelped.Dealt
