import Refine.Glaze.Statement.Steps
import Rust.Glaze.Funs
/-! # The calls of the crate glaze compute the steps -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives par ri)
open glaze_proof.field (Fp)

/-! ## Rust's values as the specification's -/

abbrev Vec := alloc.vec.Vec
abbrev Ints := Std.Array I64 256#usize
def text (v : Vec U8) : Bytes := bytes v.val
def ip (a : Ints) : R := Vector.ofFn fun j => (a.val[j.val]!).val
def strs {N : Usize} (l : List (Std.Array U8 N)) : List Bytes := l.map fun a => bytes a.val
def fourOf (a : Std.Array Fp 4#usize) : Four := four (a.val.map fp)
def threeOf (a : Std.Array Fp 3#usize) : F3 := three (a.val.map fp)
def cellsOf (l : List (Std.Array U16 256#usize)) : List ℕ := l.flatMap fun a => nats a.val
def setOf : params.Format → mldsa.params.Set | .MlDsa65 => .MlDsa65 | .MlDsa87 => .MlDsa87
def pairs (l : List (I64 × I64)) : List (ℤ × ℤ) := l.map fun v => (v.1.val, v.2.val)

def abort : session.Abort → Abort
  | .Malformed => .malformed | .Coordinator => .coordinator | .Party j => .party j.val | .Nobody => .nobody | .Key => .key
def outcome {α β : Type} (f : α → β) : core.result.Result α session.Abort → Except Abort β
  | .Ok x => .ok (f x) | .Err e => .error (abort e)

/-- The variances of the draw are those of the nonce less 16^2. -/
def setting (g : session.Group) : Setting where
  signers := g.row.signers.val
  n := g.row.n.val
  k := (par (setOf g.row.format)).k
  l := (par (setOf g.row.format)).l
  bits := g.row.cell_bits.val
  chain := g.row.chain.val
  perBlock := g.per_block.val
  level := g.derived.level.val
  window := g.derived.window.val
  b := g.derived.b.val
  m0 := g.derived.m0.val
  halfB2 := g.derived.half_b2_units.val
  variances := (pairs [g.derived.var1, g.derived.var2]).map fun v => (v.1 - 16 ^ 2 * v.2, v.2)
  pk := bytes g.public.pk.val
  tr := bytes g.public.tr.val
  low := nats tables.LOW.val
  high := nats tables.HIGH.val
  salt := g.proof.salt_bytes.val
  number := g.row.number.val
  centred := g.row.dev0.val ≠ 0
  wide := (g.derived.var0.1.val - 16 ^ 2 * g.derived.var0.2.val, g.derived.var0.2.val)
  tag := g.«name».map (bytes ·.val)
  hash := (par (setOf g.row.format)).lambda / 4
  scale := ((Finset.Icc 1 (g.row.n.val - g.row.t.val + 1)).lcm id : ℕ)
/-- The pair keys of me with the other members of the set, in the order of the set. -/
def others (pairs : List Bytes) (set : List ℕ) (me : ℕ) : List Bytes := (set.filter fun j => j ≠ me ∧ j < pairs.length).map (pairs[·]!)
def keyOf (k : session.Key) : Key where
  id := k.id.val
  share := k.share.val.map ip
  scale := k.scale.val
  kappa := ip k.tested.kappa
  pairs := strs k.pairs.val
  set := nats k.set.val
  group := bytes k.group.val
  variances := pairs k.tested.variances.val
  bound := (k.tested.bound.1.val, k.tested.bound.2.val)
  l := k.tested.l.val
  polys := k.tested.rest.x.val.length
  restScale := k.tested.rest.scale.val
  row := k.tested.row.val
  wide := (k.tested.wide.1.val, k.tested.wide.2.val)
  list := k.list.map fun l => (nats l.rows.val, nats l.sets.val)
  apart := let x := others (strs k.pairs.val) (nats k.set.val) k.id.val; .replicate 32 0 ∉ x ∧ x.Nodup
def coinOf (c : session.Coin) : Coin := ⟨fp c.e, fourOf c.mu, threeOf c.key, fun j => threeOf c.macs.val[j.val]!⟩
def coinsOf (c : session.Coins) : Coins :=
  ⟨bytes c.pool.val, nats c.set.val, c.party.val, bytes c.group.val, c.chain.val, c.far.val, c.«name».map (bytes ·.val),
    c.shares.val.map coinOf⟩
def fixedOf (f : latent.Fixed) : Fixed := ⟨ints f.direction.val, ints f.a.val, f.j.val, f.j2.val⟩
def rotOf (r : rotation.Rotation) : Rot := ⟨r.vectors.val.map (ints ·.val), ints r.squares.val, ints r.signs.val, bytes r.name.val⟩
def latentOf (x : latent.Latent) : Latent := ⟨x.shell.val, x.rho.val, ints x.g.val⟩
def nonceOf (x : nonce.Nonce) : Nonce := ⟨x.y.val.map ip, cellsOf x.cells.val⟩
def drawnOf (l : List session.Drawn) : List (Latent × Nonce) := l.map fun x => (latentOf x.latent, nonceOf x.nonce)
def pickOf (x : steer.Pick) : Pick :=
  ⟨(x.offset.1.val, x.offset.2.val), x.w1.val.map ri, bytes x.c_tilde.val, ip x.c, x.first.map ip⟩
def boundOf (x : session.Bound) : Bound :=
  ⟨bytes x.content.val, bytes x.mu.val, bytes x.sums.val, strs x.cms.val, x.picks.val.map (·.map pickOf), x.scores.val.map fp⟩
def blockOf : session.Block → Block
  | .Fresh => .fresh
  | .Committed drawn seed cm => .committed (drawnOf drawn.val) (bytes seed.val.val) (bytes cm.val)
  | .Bound drawn bd => .bound (drawnOf drawn.val) (boundOf bd)
  | .Proved y links bd k sent => .proved (y.val.val.map ip) (fourOf links) (boundOf bd) k.val (sent.val.map fp)
  | .Used => .used
def tossOf (seed : Std.Array U8 64#usize) (lambda : Std.Array Fp 4#usize) (links : Vec (Std.Array Fp 4#usize)) : Toss :=
  ⟨bytes seed.val, fourOf lambda, links.val.map fourOf⟩
def linkOf : session.Link → Link
  | .Started => .started
  | .Echoed => .echoed
  | .Tossed s l x => .tossed (tossOf s l x)
  | .Opened s l x => .opened (tossOf s l x)
  | .Committed s l x share salt c => .committed (tossOf s l x) (threeOf share) (bytes salt.val) (bytes c.val)
  | .Settling s l x c => .settling (tossOf s l x) (strs c.val)
  | .Ready => .ready
def poolOf (p : session.Pool) : Pool where
  id := bytes p.id.val
  set := nats p.set.val
  place := p.place.val
  blocks := p.blocks.val
  coins := p.coins.val.map coinOf
  fixed := p.fixed.val.map fixedOf
  seeds := strs p.block_seeds.val.val
  digests := strs p.block_digests.val
  salts := owned p.salts.val.val
  tree := p.tree.levels.val.map fun l => strs l.val
  tossSecret := bytes p.toss_secret.val
  tossCommit := bytes p.toss_commit.val
  checkSecret := bytes p.check_secret.val
  checkCommit := bytes p.check_commit.val
  roots := strs p.roots.val
  tossCommits := strs p.toss_commits.val
  checkCommits := strs p.check_commits.val
  link := linkOf p.link
  toss := p.toss.map fun t => tossOf t.seed t.lambda t.links
  state := p.state.val.map blockOf
def signerOf (s : session.Signer) : Signer := ⟨s.coins.map coinsOf, s.pool.map poolOf, s.last_pool.map fun a => bytes a.val⟩

/-! ## Premises -/

/-- Words have 64 bits. -/
def Words64 : Prop := System.Platform.numBits = 64
/-- Each coefficient is below 2^e in size. -/
def Small (e : ℕ) (x : R) : Prop := ∀ v ∈ x, |v| < 2 ^ e
/-- The numbers of the group lie in ranges that hold all rows. -/
structure Setting.Ok (Γ : Setting) (g : session.Group) : Prop where
  bits : 1 ≤ Γ.bits ∧ Γ.bits ≤ 15
  perBlock : Γ.perBlock ≤ 2 ^ 10
  window : 0 ≤ Γ.level ∧ Γ.level < 2 ^ 44 ∧ 0 ≤ Γ.window ∧ Γ.window < 2 ^ 44
  scale : 0 ≤ Γ.b ∧ Γ.b < 2 ^ 16 ∧ 0 ≤ Γ.m0 ∧ Γ.m0 < 2 ^ 20 ∧ |Γ.halfB2| < 2 ^ 44
  variances : ∀ v ∈ pairs [g.derived.var1, g.derived.var2, g.derived.var0], |v.1| < 2 ^ 50 ∧ |v.2| < 2 ^ 50
  lengths : Γ.pk.length < 2 ^ 30 ∧ Γ.salt < 2 ^ 10
  spare : g.row.t.val ≤ g.row.n.val ∧ g.row.n.val - g.row.t.val ≤ 8
/-- The share and kappa are short. The key check gives |kappa| ≤ 29,524. -/
def Key.Ok (κ : Key) : Prop := (∀ x ∈ κ.share, Small 40 x) ∧ Small 31 κ.kappa
def CoinWords (c : session.Coin) : Prop := ∀ w ∈ c.e :: c.mu.val ++ c.key.val ++ c.macs.val.flatMap (·.val), Canon w

/-- Which values the samplers take from one another. The claims hold for any such sets. -/
structure Ranges where
  fixed : Fixed → Prop
  rotation : Rot → Prop
  latent : Latent → Prop
  theta : ℤ → Prop
/-- What the outside functions give has the lengths and sizes that the steps read, and lies in the ranges. -/
structure Shaped (O : Outside) (Γ : Setting) (ρ : Ranges) : Prop where
  fix : ∀ f i, ∀ x ∈ O.fix f i, ρ.fixed x.1
  fixed : ∀ x, ρ.fixed x → x.a.length = 257 ∧ (∀ v ∈ x.a, |v| < 2 ^ 31) ∧ x.j < 32 ∧ x.j' < 32
  expand : ∀ s i k, ∀ x ∈ O.expand s i k, ρ.rotation x
  rounded : ∀ r, ρ.rotation r → ∀ x ∈ O.rounded r, x.length = 257 * 257
  latent : ∀ x s r f i, ρ.fixed x → ρ.rotation r → ∀ y ∈ O.latent x s r f i, ρ.latent y.1
  radius : ∀ x, ρ.latent x → x.g.length = 257 ∧ |x.rho| < 2 ^ 100
  nonce : ∀ x f i, ρ.latent x → ∀ y ∈ O.nonce (x.g.take 256) f i, y.1.y.length = Γ.l + Γ.k ∧ (∀ v ∈ y.1.y, Small 45 v) ∧
    y.1.cells.length = Γ.cells ∧ ∀ v ∈ y.1.cells, v < 2 ^ Γ.bits
  padded : ∀ kc x, ρ.latent x → (kc.toList.map (· ^ 2)).sum ≤ Γ.b ^ 2 → ρ.theta (O.padded kc x)
  dithered : ∀ θ f i, ρ.theta θ → ∀ y ∈ O.dithered θ f i, |y.1| < 2 ^ 62
  steer : ∀ mu x t, ∀ y ∈ O.steer mu x t, Small 1 y.c
  leaf : ∀ c s x, ∀ y ∈ (O.leaf c s x).join, y.length = 1035
  prove : ∀ st x r s s', ∀ y ∈ (O.prove st x r s s').join, y.length < 2 ^ 30

/-- A result of the prover: a value, or a refusal. -/
def made {α β : Type} (R : α → β → Prop) : core.result.Result α glaze_proof.proof.Fail → Option β → Prop
  | .Ok x, some y => R x y
  | .Err _, none => True
  | _, _ => False

/-- The hashes are cSHAKE256 and SHAKE256, and the calls of samplers, steering and argument compute O, on all values that meet the conditions of the fields below, among them those that
the steps pass them under the group g and the key K. Gives d f i says that the stream d has given the first i bytes of f. -/
structure Computes [Ext] (g : session.Group) (K : session.Key) (O : Outside) (ρ : Ranges) : Prop where
  H : O.H = cshake
  shake : O.shake = Fips204.real.H
  fix : ∀ d f i, Gives d f i → Runs (latent.fix d) (O.fix f i) fun r y => fixedOf r.1 = y.1 ∧ Gives r.2 f y.2
  expand : ∀ (s : Slice U8) (i k : Usize), s.length = 64 →
    Runs (rotation.Rotation.expand s i k) (O.expand (bytes s.val) i.val k.val) fun r y => rotOf r = y
  rounded : ∀ r, ρ.rotation (rotOf r) → Runs (rotation.Rotation.rounded r) (O.rounded (rotOf r)) fun v y => ints v.val = y
  latent : ∀ d f i x (s : latent.Toss) r, Gives d f i → ρ.fixed (fixedOf x) → ρ.rotation (rotOf r) → s.shift.val < 32 →
    s.shift2.val < 32 → Runs (latent.draw d x s r) (O.latent (fixedOf x) (s.shift.val, s.shift2.val) (rotOf r) f i)
      fun r y => latentOf r.1 = y.1 ∧ Gives r.2 f y.2
  nonce : (keyOf K).Fits O (setting g) → ∀ d f i x (g0 : Slice I128), Gives d f i → ρ.latent x → ints g0.val = x.g.take 256 →
    Runs (nonce.build d g.samplers g.public K.tested g0) (O.nonce (x.g.take 256) f i)
      fun r y => nonceOf r.1 = y.1 ∧ Gives r.2 f y.2
  padded : ∀ kc x, ρ.latent (latentOf x) → ((ip kc).toList.map (· ^ 2)).sum ≤ (setting g).b ^ 2 →
    score.padded g.derived kc g.derived.b x ⦃ θ => θ.val = O.padded (ip kc) (latentOf x) ⦄
  dithered : ∀ d f i (θ : I128), Gives d f i → ρ.theta θ.val →
    Runs (score.dithered d θ) (O.dithered θ.val f i) fun r y => r.1.val = y.1 ∧ Gives r.2 f y.2
  steer : ∀ mu (x : Slice (Std.Array U16 256#usize)) (t : Usize), x.length = (setting g).k →
    (∀ v ∈ cellsOf x.val, v < 2 ^ (setting g).bits) → t.val < 2 ^ 16 →
    steer.steer g.steering mu x t ⦃ r => r.map pickOf = O.steer (bytes mu.val) (cellsOf x.val) t.val ⦄
  blockCommit : ∀ (c : Slice U8) s kappa, c.length = 36 → Runs (glaze_proof.proof.block_commit g.proof c s kappa)
    (O.blockCommit (bytes c.val) (bytes s.val) (ints kappa.val)) (made fun r y => bytes r.val = y)
  leaf : ∀ (c : Slice U8) s x, c.length = 36 → BeforeOk x → Runs (glaze_proof.proof.leaf g.proof c s x)
    (O.leaf (bytes c.val) (bytes s.val) (before x)) (made fun r y => Holds r.val y)
  leafDigest : ∀ (c : Slice U8) (k : U64) (x : Slice Fp) (s : Slice U8), c.length = 36 → (∀ w ∈ x.val, Canon w) →
    x.length = 1035 → s.length < 2 ^ 10 → glaze_proof.proof.leaf_digest g.proof c k x s ⦃ r =>
      bytes r.val = O.leafDigest (bytes c.val) k.val (x.val.map fp) (bytes s.val) ⦄
  prove : ∀ st x (r : U32) s s', InputOk st → BeforeOk x → Runs (glaze_proof.proof.prove g.proof st x r s s')
    (O.prove (input st) (before x) r.val (bytes s.val) (bytes s'.val)) (made fun r y => bytes r.val = y)
  verify : ∀ st (π : Slice U8), InputOk st → π.length < 2 ^ 32 → Runs (glaze_proof.proof.verify g.proof st π)
    (O.verify (input st) (bytes π.val)) fun r y => (r = .Ok () ↔ y = true)

/-- All premises on a group, a key and the outside calls. -/
structure Premises [Ext] (g : session.Group) (K : session.Key) (O : Outside) (ρ : Ranges) : Prop where
  words : Words64
  group : (setting g).Ok g
  key : (keyOf K).Ok
  shaped : Shaped O (setting g) ρ
  computes : Computes g K O ρ

/-! ## The calls of a signer -/

abbrev Seed := Std.Array U8 32#usize
/-- The calls on a Signer, with their arguments. -/
inductive Ask
  | takeCoins (c : session.Coins)
  | retire (b : Usize)
  | start (msg : Slice U8) (seed : Seed)
  | echo (msg : Slice U8)
  | toss (msg : Slice U8)
  | link (msg : Slice U8)
  | check (msg : Slice U8) (seed : Seed)
  | settle (msg : Slice U8)
  | ready (msg : Slice U8)
  | commit (msg : Slice U8) (seed : Seed)
  | reveal (msg approved : Slice U8)
  | score (msg : Slice U8) (seed : Seed)
  | prove (msg : Slice U8) (seed : Seed)
  | answer (msg : Slice U8)
def Ask.call : Ask → Call
  | .takeCoins c => .takeCoins (coinsOf c)
  | .retire b => .retire b.val
  | .start m s => .start (bytes m.val) (bytes s.val)
  | .echo m => .echo (bytes m.val)
  | .toss m => .toss (bytes m.val)
  | .link m => .link (bytes m.val)
  | .check m s => .check (bytes m.val) (bytes s.val)
  | .settle m => .settle (bytes m.val)
  | .ready m => .ready (bytes m.val)
  | .commit m s => .commit (bytes m.val) (bytes s.val)
  | .reveal m a => .reveal (bytes m.val) (bytes a.val)
  | .score m s => .score (bytes m.val) (bytes s.val)
  | .prove m s => .prove (bytes m.val) (bytes s.val)
  | .answer m => .answer (bytes m.val)
/-- Coins hold words below P, as all values of Fp do, and a message has under 2^32 bytes. Nothing else is asked of it. -/
def Ask.Ok : Ask → Prop
  | .takeCoins c => ∀ x ∈ c.shares.val, CoinWords x
  | .retire _ => True
  | .start m _ | .echo m | .toss m | .link m | .check m _ | .settle m | .ready m | .commit m _ | .reveal m _ | .score m _
  | .prove m _ | .answer m => m.length < 2 ^ 32
/-- The translated call, with its reply read as bytes. The five calls with a seed are those below the hedge, and Statement/Public
joins the public calls to them. -/
def Ask.run [Ext] (s : session.Signer) : Ask → Result (Except Abort Bytes × session.Signer) :=
  let told (x : Result (core.result.Result (Vec U8) session.Abort × session.Signer)) :=
    do let (r, s') ← x; pure (outcome text r, s')
  let done (x : Result (core.result.Result Unit session.Abort × session.Signer)) :=
    do let (r, s') ← x; pure (outcome (fun _ => ([] : Bytes)) r, s')
  fun
  | .takeCoins c => do let s' ← s.take_coins c; pure (.ok [], s')
  | .retire b => done (s.retire b)
  | .start m x => told (s.pool_start_on m x)
  | .echo m => told (s.pool_echo m)
  | .toss m => told (s.pool_toss m)
  | .link m => told (s.pool_link m)
  | .check m x => told (s.pool_check_on m x)
  | .settle m => told (s.pool_settle m)
  | .ready m => done (s.pool_ready m)
  | .commit m x => told (s.commit_on m x)
  | .reveal m a => told (s.reveal m a)
  | .score m x => told (s.score_on m x)
  | .prove m x => told (s.prove_on m x)
  | .answer m => told (s.answer m)

/-- The signers that calls reach from Signer::new, on any bytes and in any order, with refused calls among them. -/
inductive Reached [Ext] (g : session.Group) (K : session.Key) : session.Signer → Prop
  | new {s} : session.Signer.new ⟨g⟩ K = .ok s → Reached g K s
  | step {s a r s'} : Reached g K s → a.Ok → Ask.run s a = .ok (r, s') → Reached g K s'

/-- **Each call of a signer computes its step.** A new signer holds nothing. At each state that calls reach, each call on
any bytes never panics, ends just if the step has a value, and then gives the step's reply or refusal and its next state. -/
def Refines : Prop := ∀ [Ext] g K O ρ, Premises g K O ρ →
  session.Signer.new ⟨g⟩ K ⦃ s => signerOf s = ⟨none, none, none⟩ ⦄ ∧
  ∀ s, Reached g K s → ∀ a : Ask, a.Ok →
    Runs (a.run s) ((signerOf s).step O (setting g) (keyOf K) a.call) fun r y => r.1 = y.1 ∧ signerOf r.2 = y.2

/-- **The sums and tests of the coordinator**, on any replies. -/
def Sums : Prop := ∀ [Ext] g, Words64 → (setting g).Ok g →
  (∀ x : Slice (Slice U8), session.sum_cells g x ⦃ r => r.map (bytes ·.val) = sumCells (setting g) (parts x.val) ⦄) ∧
  (∀ (n : Usize) (x : Slice (Slice U8)), n.val < 2 ^ 26 →
    session.sum_links n x ⦃ r => r.map (bytes ·.val) = sumLinks n.val (parts x.val) ⦄) ∧
  (∀ id (set : Slice Usize) (b : Usize) (sums : Slice U8) (seeds : Slice Seed), set.length < 2 ^ 16 →
    session.open_sums g id set b sums seeds ⦃ r => r.map (·.val.map fun x => cellsOf x.val) =
      openSums cshake (setting g) (bytes id.val) (nats set.val) b.val (bytes sums.val) (strs seeds.val) ⦄) ∧
  (∀ x : Slice Fp, (∀ w ∈ x.val, Canon w) → session.in_window g x ⦃ r => r = true ↔ InWindow (setting g) (x.val.map fp) ⦄) ∧
  session.group_digest g ⦃ r => bytes r.val = digest cshake "glaze/pool-group" [(setting g).pk] ⦄

end Refine.Glaze
