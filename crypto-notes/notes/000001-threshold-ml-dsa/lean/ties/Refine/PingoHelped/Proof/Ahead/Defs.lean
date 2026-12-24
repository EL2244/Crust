import Refine.PingoHelped.Statement.AheadCalls
import Refine.PingoHelped.Proof.Steps.Base
/-! # Helpers ahead: which values and states the code holds -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
variable {Γ : Family}

def IsBasis (b : glaze_helped.ahead.fold.Basis) : Prop :=
  b.val.length = 47 ∧ ∀ i < 47, Holds (b.val[i]!).val ((range (if i < 16 then 16 else 31)).map (basis i).coeff)
/-- The weights of the held sets over the small field, and modulo P in halves of words. -/
def SmallIs (R : Rig Γ) (s : seeds.Seeds) (w : List U8) : Prop := w.length = s.sets.length ∧ ∀ i < w.length, ∀ U : Sets Γ.row.T Γ.row.f,
  (s.sets.val[i]!).val = word U.1 → R.τ.byte (w[i]!).val = R.π.phi U.1 (R.π.x R.K.j)
def PhiIs (R : Rig Γ) (s : seeds.Seeds) (w : List (Std.Array U64 8#usize)) : Prop := w.length = s.sets.length ∧ ∀ i < w.length,
  (∀ h ∈ (w[i]!).val, h.val < 2 ^ 32) ∧ ∀ U : Sets Γ.row.T Γ.row.f, (s.sets.val[i]!).val = word U.1 →
    ((Nat.ofDigits (2 ^ 32) (nats (w[i]!).val) : ℕ) : F) = Γ.places.phi U.1 (Γ.places.x R.K.j)
structure Keeps (R : Rig Γ) (p : engine.Parts) (Z : Form) (z : ahead.Sizes) (h : glaze_helped.ahead.values.Held) (pid : Bytes) (μ : List F) : Prop where
  pool : bytes h.pid.val = pid
  sizes : h.sizes = z
  phi : PhiIs R p.seeds h.phi.val
  small : SmallIs R p.seeds h.small.val
  basis : Z.coin = true → IsBasis h.basis
  blinds : Is h.lambda (blind R pid) ∧ bigVal R.τ h.twin = twin R pid
  powers : Holds h.powers.val.val μ ∧ μ.length = if Z.coin then 31 * Z.series else 0
structure At (e : glaze_helped.ahead.powers.Powers) (y : Powers) : Prop where
  names : bytes e.pid.val = y.pid ∧ bytes e.g.val = y.g
  counts : e.series.val = y.z.length ∧ y.z.length < 2 ^ 16 ∧ e.round.val = y.round ∧ 1 ≤ y.round ∧ y.round ≤ 32
  values : Holds e.z.val.val y.z ∧ Holds e.mu.val.val y.μ ∧ Holds e.kept.val.val y.kept
  lengths : y.μ.length = 31 * y.z.length ∧ y.kept.length = if y.round ≤ 30 then y.z.length else 1
/-- The parts of a key with the row, the places and the sizes of a pool. -/
structure Rigged (R : Rig Γ) (p : engine.Parts) (Z : Form) (z : ahead.Sizes) : Prop where
  (words : Words64) (parts : ∃ turns, IsParts p R.K turns) (counts : Counts Γ.places) (sizes : IsSizes z Γ Z)

def TwistIs (O : Outside) (t : U64 × alloc.vec.Vec I32) (w : latent.Twist) : Prop := t.1 = w.shift ∧ MatrixIs O t.2.val w

/-- The key, the calls outside and the form. -/
structure Ctx [glaze_helped.Ext] (key : glaze_helped.key.Key) (H : Holder Γ) (O : Outside) (live : engine.Engine → ℕ → Prop) : Prop where
  (c : PingoHelped.Ctx key H.key O live) (named : H.K.named = true) (fine : H.Z.Fine) (brief : Brief O live)

variable (key : glaze_helped.key.Key) (H : Holder Γ) (O : Outside) (live : engine.Engine → ℕ → Prop) (z : ahead.Sizes) (r : Ready) (b : ℕ)
def OwnIs (pid : Bytes) (μ : List F) (s : ℕ) (o : glaze_helped.ahead.blocks.Own) : Prop :=
  HoldBoth H.τ (o.prime, o.binary) (ofSeries H.rig H.Z pid μ s) ∧ HoldBoth H.τ (o.screens.prime, o.screens.binary) (screens H.rig pid s)
def SeriesIs (pid : Bytes) (μ : List F) (s : ℕ) : glaze_helped.ahead.blocks.Series → Option (List Dig × Bool) → Prop
  | .Open e own, some y => KnownIs H.key "pingo/early" (input pid [s, H.party]) (sizes.take 258) 0 e.1 ∧ y.1.length = H.Z.blocks * H.Z.attempts ∧
      IsTree (input pid [s, H.party]) y.1 e.2.val ∧ own.isSome = y.2 ∧ ∀ o ∈ own, OwnIs H pid μ s o
  | .Spent, none => True
  | _, _ => False
def DrawnIs (d : glaze_helped.ahead.blocks.Drawn) (a : List Attempt) : Prop :=
  a.length = H.Z.attempts ∧ d.fixed.val = a.map (·.fixed) ∧ d.salts.val.val.map (bytes ·.val) = a.map (·.salt) ∧ d.void.val = a.map (·.void) ∧
  d.latents.val = a.map (·.latent) ∧ List.Forall₂ (fun v y => Five v.val.val y.nonce) d.nonces.val a ∧
  d.sums.val.val.map (nats ·.val) = (range H.Z.attempts).map (fun k => ofFn fun l => Coin.bitSum H.K.j (H.bit r b k l)) ∧
  ∀ (k : ℕ) (x : Attempt), a[k]? = some x → FixedIn x.fixed ∧ ∃ w, O.twist r.tr b k H.party = some w ∧
    x.latent.shell.val = Scores.shell (Scores.rank x.fixed.u.val w.shift.val) ∧
    Squares.least x.latent.shell.val ≤ (x.latent.rho.val + 2 ^ 99) / 2 ^ 100 ∧ (x.latent.rho.val + 2 ^ 99) / 2 ^ 100 ≤ Scores.ends x.latent.shell.val ∧
    x.void = O.void w ∧ x.latent.g.length = 257 ∧ ∀ v ∈ x.latent.g.val, |v.val| < 2 ^ 96
def ScoredIs (s : glaze_helped.ahead.blocks.Scored) (picks : List (Option (Refine.Pingo.Pick × ℤ))) (sent : List ℕ) : Prop :=
  picks.length = H.Z.attempts ∧ s.picks.val = picks.map (·.map (·.1)) ∧ ints s.scores.val.val = picks.map (·.elim 0 (·.2)) ∧
  nats s.sent.val = sent ∧ sent.length = H.Z.attempts ∧ ∀ k c n, picks[k]? = some (some (c, n)) → (∀ v ∈ c.c.val, |v.val| ≤ 1) ∧ |n| < 2 ^ 40 ∧
    (∀ x ∈ H.K.part 0, ∑ i, Relation.spin (fun i => (c.c.val[i.val]!).val) (Relation.whole x.2) i ^ 2 ≤ (Γ.row.Bt : ℤ) ^ 2) ∧
    sent[k]! = (Coin.shown n (Coin.mask H.K.j (H.bit r b k) : ℕ)).val
def KeptIs (p : glaze_helped.ahead.blocks.Proved) (y : Kept) : Prop :=
  bytes p.ct.val = y.ct ∧ p.k.val = y.k ∧ y.k < H.Z.attempts ∧ bytes p.hash.val = y.hash ∧ p.sent.val = y.sent ∧ bytes p.proof.val = y.proof ∧
  y.proof.length = H.Z.proofLength Γ ∧ TwistIs O p.twist y.twist ∧ Five p.nonce.val.val y.nonce ∧ ∀ o ∈ p.own, OwnIs H r.x.pid r.x.μ (b / H.Z.blocks) o
def RestIs (p : glaze_helped.ahead.blocks.Proved) (y : Kept) : Prop := H.Z.coin = true →
  ∃ c m, p.rest = some (c, m) ∧ IsClaim c y.rest.1 ∧ Holds m.val.val y.rest.2 ∧ y.rest.2.length = 10
def SeenIs (s : glaze_helped.ahead.blocks.Seen) (y : Seen) : Prop := IsCall Γ s.call y.call ∧ y.call.b = b ∧ y.call.k < H.Z.attempts ∧
  List.Forall₂ (IsProof H.Z) s.proofs.val y.proofs ∧ y.proofs.length = Γ.row.active ∧ bytes s.first.val = y.first ∧ Is s.coin y.z ∧
  bytes s.second.val = y.second ∧ ∀ a < Γ.row.active, a ≠ H.K.j → ∃ w, O.twist r.tr b y.call.k H.K.active[a]! = some w ∧ O.void w = false
/-- These read the name, the powers and tr of r alone. -/
def BlockIs : glaze_helped.ahead.blocks.Block → Block → Prop
  | .Rooted seed, .rooted y => bytes seed.val.val = y
  | .Committed d, .committed a sd cm => DrawnIs H O r b d a ∧ bytes d.sd.val.val = sd ∧ bytes d.cm.val = cm
  | .Bound d x, .bound a ct mu cms padded => DrawnIs H O r b d a ∧ bytes x.ct.val = ct ∧ bytes x.mu.val = mu ∧ bytes x.cms.val = cms ∧
      bytes x.padded.val = padded ∧ cms.length = 64 * Γ.row.active ∧ padded.length = H.Z.attempts * 1920
  | .Scored d s, .scored a ct picks sent => DrawnIs H O r b d a ∧ bytes s.ct.val = ct ∧ ScoredIs H r b s picks sent ∧
      ∀ (k : ℕ) y (x : Attempt), picks[k]? = some (some y) → a[k]? = some x → x.void = false
  | .Proved p, .proved y => KeptIs H O r b p y ∧ RestIs H p y
  | .Coined p s, .coined y w => KeptIs H O r b p y ∧ RestIs H p y ∧ SeenIs H O r b s w ∧ H.Z.coin = true
  | .Folded p s, .folded y w => KeptIs H O r b p y ∧ SeenIs H O r b s w ∧ H.Z.coin = true ∧ w.second.length = 352
  | .Opened o, .opened vw ct nonce => bytes o.vw.val = vw ∧ bytes o.hash.val = ct ∧ Five o.nonce.val.val nonce ∧ OwnIs H r.x.pid r.x.μ (b / H.Z.blocks) o.own
  | .Used, .used => True
  | _, _ => False
def PassedIs (q : glaze_helped.ahead.pool.Passed) : Prop :=
  bytes q.pid.val = r.x.pid ∧ bytes q.coins.digest.val = r.x.digest ∧ nats q.coins.masked.val = r.x.coins ∧ r.x.coins.length = H.Z.count ∧
  Keeps H.rig (partsOf key) H.Z z q.held r.x.pid r.x.μ ∧
  q.series.length = r.x.series.length ∧ q.blocks.length = r.x.blocks.length ∧
  (Signs H.rig → r.x.series.length = H.Z.series ∧ r.x.blocks.length = H.Z.series * H.Z.blocks) ∧
  (∀ s, ∀ u ∈ q.series.val[s]?, SeriesIs H r.x.pid r.x.μ s u r.x.series[s]!) ∧ ∀ b, ∀ u ∈ q.blocks.val[b]?, BlockIs H O r b u r.x.blocks[b]!
def ReadyIs (q : glaze_helped.ahead.pool.Ready) : Prop := let pool := ofPool H.rig r.x.pid
  Signs H.rig ∧ PassedIs key H O z r q.pool ∧ bytes q.tr.val = r.tr ∧ q.roots.val.map (·.val.map (bytes ·.val)) = r.roots.map (·.2) ∧
  r.roots.length = Γ.row.active ∧ (∀ y ∈ r.roots, y.1.length = 128 ∧ y.2.length = H.Z.series) ∧
  Holds q.one.val.val [pool.1[0]!] ∧ HoldsL H.τ q.twin.val.val pool.2 ∧ Holds q.kappa.val.val (kappas (r.roots.map (·.1)) pool.1)
def CoinIs : glaze_helped.ahead.pool.Coin → engine.Engine ⊕ List ℕ × Bytes → Prop
  | .Running e, .inl e' => e = e' ∧ live e H.Z.count
  | .Passed c, .inr y => nats c.masked.val = y.1 ∧ bytes c.digest.val = y.2 ∧ y.1.length = H.Z.count
  | _, _ => False
def PowerIs : glaze_helped.ahead.pool.Power → Powers ⊕ List F → Prop
  | .Running e, .inl y => At e y ∧ y.z.length = H.Z.series ∧ H.Z.coin = true
  | .Passed m, .inr μ => Holds m.val.val μ ∧ μ.length = if H.Z.coin then 31 * H.Z.series else 0
  | _, _ => False
def StageIs : glaze_helped.ahead.pool.Stage → Stage → Prop
  | .Named request fresh, .named request' fresh' => bytes request.val = request' ∧ bytes fresh.val = fresh' ∧ request'.length < 2 ^ 16
  | .Engines e, .engines pid n c w => bytes e.pid.val = pid ∧ e.round.val = n ∧ 1 ≤ n ∧ n ≤ H.Z.rounds Γ ∧ CoinIs H live e.coins c ∧ PowerIs H e.powers w
  | .Rooted q own, .rooted x own' => (∀ tr m, PassedIs key H O z ⟨x, tr, m⟩ q) ∧ bytes own.val = own' ∧ (Signs H.rig → own'.length = H.Z.rootsLength Γ)
  | .Tossed q t roots, .tossed x lst y m => (∀ tr m, PassedIs key H O z ⟨x, tr, m⟩ q) ∧ bytes t.1.val = lst ∧ Is t.2 y ∧
      List.Forall₂ (IsRoots H.Z) roots.val m ∧ (Signs H.rig → m.length = Γ.row.active)
  | .Echoed q, .echoed r => ReadyIs key H O z r q
  | .Ready q, .ready r => ReadyIs key H O z r q
  | .Ended, .ended => True
  | _, _ => False
def Stands (p : glaze_helped.ahead.pool.Pool) (s : Stage) : Prop := p.key.val = key ∧ IsSizes p.z Γ H.Z ∧ StageIs key H O live p.z p.stage s

end Refine.PingoHelped.Ahead
