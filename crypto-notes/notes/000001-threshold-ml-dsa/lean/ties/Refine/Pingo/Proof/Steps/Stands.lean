import Refine.Pingo.Statement.Calls
import Refine.Pingo.Proof.Names
import Refine.Pingo.Proof.Seeds
import Refine.GlazeProof.Proof.Runs
/-! # Which state a pool of the code holds -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open Mldsa (AllRed)
open Refine.Pingo.Signer (sizes)
variable {Γ : Family}

/-- The key, the calls outside and the layout. -/
structure Ctx [Ext] (key : key.Key) (K : Signer Γ) (O : Outside) (live : engine.Engine → ℕ → Prop) : Prop where
  (laws : Laws) (words : Words64) (isKey : IsKey key K) (meets : Meets key K O live)
  (pos : 0 < K.blocks * K.size) (most : K.blocks * K.size ≤ 2 ^ 16) (blocks : K.blocks < 2 ^ 16) (size : K.size < 2 ^ 16)
def IsLayout (K : Signer Γ) (ℓ : engine.Layout) : Prop := ℓ.blocks.val = K.blocks ∧ ℓ.attempts.val = K.size

variable (K : Signer Γ) (O : Outside) (live : engine.Engine → ℕ → Prop)

def intPoints (i : Place Γ) (l : String) (x : Bytes) (m : List ℕ) : List F :=
  (List.range m.length).map fun e => Γ.places.point (without i fun U => (piece (K.ofSet l x U) m e : F)) K.j
def PointsIs (i : Place Γ) (l : String) (x : Bytes) (m : List ℕ) (n : ℕ) (p : seeds.Points) : Prop :=
  Holds p.ints.val (intPoints K i l x m) ∧
  Holds p.fields.val ((List.range n).map fun e => Γ.places.point (without i fun U => element (K.ofSet l x U) m e) K.j)
def KnownIs (l : String) (x : Bytes) (m : List ℕ) (n : ℕ) (k : seeds.Known) : Prop :=
  ints k.ints.val = (List.range m.length).map (fun e => value (without K.j fun U => piece (K.ofSet l x U) m e)) ∧
  Holds k.fields.val ((List.range n).map fun e => value (without K.j fun U => element (K.ofSet l x U) m e)) ∧
  PointsIs K K.j l x m n k.points
def kappaPoints (pid : Bytes) (n : ℕ) (p : Place Γ) (v : List ℤ) : List F :=
  (List.range 128).map fun t => ((v[t]! : ℤ) : F) - Γ.places.point (without p fun U => (K.kappaPieces pid n p t U : F)) K.j
def FixedIn (x : latent.Fixed) : Prop := (∀ a ∈ x.a.val, |a.val| ≤ 2 ^ 14) ∧ x.u.val < 2 ^ 32
def Five (v : List Mldsa.Poly) (y : Common.Vec 5 Fq) : Prop := v.length = 5 ∧ AllRed v 5 ∧ flat v = y
def MatrixIs (m : List I32) (w : latent.Twist) : Prop :=
  ints m = (List.ofFn fun i => List.ofFn (O.matrix w i)).flatten ∧ ∀ i j, |O.matrix w i j| < 2 ^ 25

variable (pid tr : Bytes) (b : ℕ)
def EarlyIs (e : session.Early) (leaves : List Dig) : Prop :=
  Γ.Active b K.j ∧ KnownIs K "pingo/early" (input pid [b, K.party K.j]) (sizes.take 258) 0 e.mask ∧ leaves.length = K.size ∧
  IsTree (input pid [b, K.party K.j]) leaves e.nodes.val
def DrawnIs (d : session.Drawn) (a : List Attempt) : Prop :=
  a.length = K.size ∧ d.fixed.val = a.map (·.fixed) ∧ d.salts.val.val.map (bytes ·.val) = a.map (·.salt) ∧ d.void.val = a.map (·.void) ∧
  d.latents.val = a.map (·.latent) ∧ List.Forall₂ (fun v y => Five v.val.val y.nonce) d.nonces.val a ∧
  (∀ s ∈ K.slot b, d.sums.val.val.map (nats ·.val) = (List.range K.size).map fun k => List.ofFn fun l => Coin.bitSum K.j (K.bit pid b k s l)) ∧
  ∀ (k : ℕ) (z : Attempt), a[k]? = some z → FixedIn z.fixed ∧ ∃ w, ∃ _ : Flow, ∃ _ _ : ℕ, O.twist tr b k (K.party K.j) = some w ∧ True ∧
    z.latent.shell.val = Scores.shell (Scores.rank z.fixed.u.val w.shift.val) ∧
    Squares.least z.latent.shell.val ≤ (z.latent.rho.val + 2 ^ 99) / 2 ^ 100 ∧ (z.latent.rho.val + 2 ^ 99) / 2 ^ 100 ≤ Scores.ends z.latent.shell.val ∧
    z.void = O.void w ∧ z.latent.g.length = 257 ∧ ∀ v ∈ z.latent.g.val, |v.val| < 2 ^ 96
def ScoredIs (s : session.Scored) (picks : List (Option (Pick × ℤ))) (sent : List ℕ) : Prop :=
  picks.length = K.size ∧ s.picks.val = picks.map (·.map (·.1)) ∧ ints s.scores.val.val = picks.map (·.elim 0 (·.2)) ∧
  nats s.sent.val = sent ∧ sent.length = K.size ∧ ∀ k c n, picks[k]? = some (some (c, n)) → (∀ v ∈ c.c.val, |v.val| ≤ 1) ∧ |n| < 2 ^ 40 ∧
    (∀ x ∈ K.part (b % Γ.turns), ∑ i, Relation.spin (fun i => (c.c.val[i.val]!).val) (Relation.whole x.2) i ^ 2 ≤ (Γ.row.Bt : ℤ) ^ 2) ∧
    ∀ s ∈ K.slot b, sent[k]! = (Coin.shown n (Coin.mask K.j (K.bit pid b k s) : ℕ)).val
/-- Inside a pool of a bound form the blocks of an active signer are idle too (p), and under late binding a leaf has more entries. -/
class Loose where
  p : Prop
  leaf : List ℕ
instance (priority := low) : Loose := ⟨False, sizes.take 258⟩
variable [Loose]
def ProvedIs (p : session.Proved) (y : Proved) : Prop :=
  Γ.Active b K.j ∧ bytes p.ct.val = y.ct ∧ p.k.val = y.k ∧ y.k < K.size ∧ (bytes p.pick.c_tilde.val).take 48 = y.hash ∧ p.sent.val = y.sent ∧
  bytes p.proof.val = y.proof ∧ y.proof.length < 2 ^ 32 ∧ p.shift = y.twist.shift ∧ MatrixIs O p.matrix.val y.twist ∧
  KnownIs K "pingo/early" (input pid [b, K.party K.j]) Loose.leaf 0 p.early ∧
  KnownIs K "pingo/late" (input y.ct [y.k, K.party K.j]) (sizes.drop 258) 19 p.late ∧ Five p.nonce.val.val y.nonce
def BlockIs : session.Block → Block → Prop
  | .Idle, .idle => ¬ Γ.Active b K.j ∨ Loose.p
  | .Approved ct, .approved ct' => ¬ Γ.Active b K.j ∧ bytes ct.val = ct'
  | .Rooted e, .rooted seed leaves => EarlyIs K pid b e leaves ∧ bytes e.seed.val.val = seed
  | .Committed e d, .committed leaves a sd cm => EarlyIs K pid b e leaves ∧ DrawnIs K O pid tr b d a ∧ bytes d.sd.val.val = sd ∧ bytes d.cm.val = cm
  | .Bound e d x, .bound leaves a ct mu cms padded => EarlyIs K pid b e leaves ∧ DrawnIs K O pid tr b d a ∧ bytes x.ct.val = ct ∧
      bytes x.mu.val = mu ∧ bytes x.cms.val = cms ∧ bytes x.padded.val = padded ∧ cms.length = 64 * Γ.row.active ∧ padded.length = K.size * 1920
  | .Scored e d ct s, .scored leaves a ct' picks sent => EarlyIs K pid b e leaves ∧ DrawnIs K O pid tr b d a ∧ bytes ct.val = ct' ∧
      ScoredIs K pid b s picks sent ∧ ∀ (k : ℕ) y (z : Attempt), picks[k]? = some (some y) → a[k]? = some z → z.void = false
  | .Proved p, .proved y => ProvedIs K O pid b p y
  | .Used, .used => True
  | _, _ => False
/-- The points that were computed ahead for block b. -/
def AheadIs (v : List (alloc.vec.Vec field.Fe)) (mark : Bool) : Prop :=
  if mark then v.length = Γ.row.active ∧ ∀ a : Slot Γ, Γ.seat K.j b a ≠ K.j → ∀ u ∈ v[a.val]?,
    Holds u.val (intPoints K (Γ.seat K.j b a) "pingo/early" (input pid [b, K.party (Γ.seat K.j b a)]) Loose.leaf) else v = []
omit pid b in
def RootedIs (r : session.Rooted) (x : Pool) : Prop :=
  bytes r.pid.val = x.pid ∧ bytes r.coins.digest.val = x.digest ∧ nats r.coins.masked.val = x.coins ∧ x.coins.length = K.blocks * K.size ∧
  r.blocks.length = K.blocks ∧ x.blocks.length = K.blocks ∧ r.ahead.length = K.blocks ∧ x.ahead.length = K.blocks ∧
  r.kappa.length = min K.blocks Γ.turns ∧ (∀ v ∈ r.kappa.val, v.length = Γ.row.active) ∧
  ∀ b, ∀ u ∈ r.blocks.val[b]?, BlockIs K O x.pid tr b u x.blocks[b]! ∧
    (x.blocks[b]! = .used ∨ ∀ v ∈ r.ahead.val[b]?, AheadIs K x.pid b v.val x.ahead[b]!)
omit tr b in
/-- r holds the points of the kappa of the place p, whose message was m. -/
def KappaIs (r : session.Rooted) (p : Place Γ) (m : Roots) : Prop :=
  ∀ n < min K.blocks Γ.turns, ∀ a : Slot Γ, Γ.seat K.j n a = p → ∀ v ∈ r.kappa.val[n]?, ∀ u ∈ v.val[a.val]?,
    Holds u.val (kappaPoints K pid n p m.1[n]!)
omit pid tr b in
def Listing (r : session.Rooted) (x : Pool) (roots : alloc.vec.Vec (alloc.vec.Vec Digest)) (m : List Roots) : Prop :=
  m.length = Γ.row.T ∧ roots.val.map (·.val.map (bytes ·.val)) = m.map (·.2) ∧
  ∀ p : Place Γ, KappaIs K x.pid r p m[p.val]! ∧ (m[p.val]!).2.length = K.blocks
omit pid tr b in
def StageIs : session.Stage → Stage → Prop
  | .Named request fresh, .named request' fresh' => bytes request.val = request' ∧ bytes fresh.val = fresh' ∧ request'.length < 2 ^ 16
  | .Coins pid e, .coins pid' e' => bytes pid.val = pid' ∧ e = e' ∧ live e (K.blocks * K.size)
  | .Rooted r own, .rooted x own' => (∀ tr, RootedIs K O tr r x) ∧ bytes own.val = own' ∧ own'.length < 2 ^ 32 ∧
      ∀ s m s', (within own' (K.readRoots K.j) s).run = some (.ok (m, s')) → KappaIs K x.pid r K.j m
  | .Tossed r lst y roots, .tossed x lst' y' m => (∀ tr, RootedIs K O tr r x) ∧ bytes lst.val = lst' ∧ Is y y' ∧ Listing K r x roots m
  | .Ready r y, .ready x tr m => RootedIs K O tr r x ∧ bytes y.tr.val = tr ∧ Listing K r x y.roots m
  | .Ended, .ended => True
  | _, _ => False
omit pid tr b in
def Stands (key : key.Key) (p : session.Pool) (s : Stage) : Prop := p.key.val = key ∧ IsLayout K p.layout ∧ StageIs K O live p.stage s

end Refine.Pingo
