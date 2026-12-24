import Refine.Ogive.Statement.Public
import Refine.Rime.Abs.Poly
import Rust.Ogive.Funs
/-! # Outside calls, and values of the code as values of the specification

Each claim says that a call returns on all incoming bytes, so it neither panics nor overflows, and it fixes the whole result: the
bytes of the reply, the next state and the kind of a refusal. Rows, groups, signers and finished pools are read by the relations
below. The other states have private fields, so a caller knows them by their calls alone, and the claims say that relations exist
which the first calls set up and each step keeps. -/
noncomputable section
namespace Refine.Ogive
open Classical Aeneas Aeneas.Std Result Rust ogive
open Common hiding fixed
open Refine.Mldsa (Poly SignedPoly IsMatrix IsPublic AllRed AllUnder Gives read)
open AllLive.Tie (word fqs)
open Rime.Tie (Sized pair In vz)

/-! ## Outside calls -/
/-- Rime's laws on outside calls name a row and caps, which no call reads. -/
abbrev idle : Rime.Tie.Caps (⟨1, 1, .uniform, 0, 0, 0, 0, 0, 0, 0, 0⟩ : Rime.Row).n := ⟨∅, 0, 0, 0, 0, 0, 0⟩
abbrev shakes (φ : Fns) : Rime.Tie.Oracles φ.rime idle := ⟨Fips204.Keccak.shake256, Fips204.Keccak.shake128⟩
/-- The calls that start and extend a framed input made f on the input M. -/
inductive Fed [ogive.Ext] : frame.Framed → Bytes → Prop
  | new (form tag : Slice U8) (f) : form.length + tag.length ≤ 64 → frame.Framed.new form tag = ok f →
      Fed f (bytes form.val ++ bytes tag.val ++ zeros (64 - (form.length + tag.length)))
  | part (f M) (x : Slice U8) (f') : Fed f M → frame.Framed.part f x = ok f' → Fed f' (M ++ le 8 x.length ++ bytes x.val)
/-- Draw m of 32 bytes is the first of the stream that is no node of the check. -/
def FirstPoint (x : Stream) (m : ℕ) : Prop :=
  2 ^ 16 ≤ number (read x (32 * m) 32) ∧ ∀ k < m, number (read x (32 * k) 32) < 2 ^ 16
/-- The four words of draw m. -/
def fourWords (x : Stream) (m : ℕ) : List ℕ := upTo 4 fun e => number (read x (32 * m + 8 * e) 8)
/-- The outside calls return and compute the functions φ. These are three calls of frame.rs on the state of a sponge, the calls that leave the crate rime, with
SHAKE itself for the hashes of FIPS 204, the hash in the steering of all-live, and two calls in the check of nunatak. -/
structure Computes [X : ogive.Ext] (φ : Fns) : Prop where
  new : ∀ form tag : Slice U8, form.length + tag.length ≤ 64 → frame.Framed.new form tag ⦃ _ => True ⦄
  part : ∀ f M x, Fed f M → frame.Framed.part f x ⦃ _ => True ⦄
  «open» : ∀ f M, Fed f M → frame.Framed.open f ⦃ s => Gives s (φ.h M) 0 ⦄
  rime : Rime.Tie.Computes (X := X.toRime) φ.rime (shakes φ)
  steer : ∀ a b : Slice U8, all_live.hash.h a b ⦃ v => fixed 256 v.val = fips (bytes a.val ++ bytes b.val) ⦄
  point : ∀ s x m, Gives s x 0 → FirstPoint x m → nunatak.hash.coin_words s ⦃ r => nats r.1.val = fourWords x m ⦄
  weights : ∀ a b (n : Usize), n.val ≤ 2 ^ 24 → nunatak.hash.oracle_words a b n ⦃ r =>
    r.val.map (nats ·.val) = upTo n.val (fourWords (φ.weights (bytes a.val) (bytes b.val))) ⦄

/-! ## Results -/
def why : Abort → Why
  | .Malformed => .malformed | .Coordinator => .coordinator | .Party j => .party j.val | .Nobody => .nobody | .Refused => .refused
  | .KeyCheck => .keyCheck
abbrev Res (α : Type) := core.result.Result α Abort
/-- The call gives a value that stands for the specification's, or refuses for the same reason. -/
def Gave {α β : Type} (R : α → β → Prop) : Res α → Step β → Prop
  | .Ok a, .ok b => R a b
  | .Err e, .error w => why e = w
  | _, _ => False
def Same (v : alloc.vec.Vec U8) (b : Bytes) : Prop := bytes v.val = b
def Sames (v : alloc.vec.Vec (alloc.vec.Vec U8)) (b : List Bytes) : Prop := owned v.val = b
/-- A state and a message. -/
def Sends {σ τ : Type} (R : σ → τ → Prop) (x : σ × alloc.vec.Vec U8) (y : τ × Bytes) : Prop := R x.1 y.1 ∧ Same x.2 y.2
/-- A call that changes its state gives the result and the next state of the step s. -/
def Moves {σ τ α β : Type} (S : σ → τ → Prop) (R : α → β → Prop) (s : τ × Step β) (r : Res α) (x : σ) : Prop := Gave R r s.2 ∧ S x s.1
/-- The cap on the bytes of a List request and of a message, and on the pools, names of pools and free attempts of a coordinator. -/
abbrev cap : ℕ := 2 ^ 30

/-! ## Rows, terms and vectors -/
def form : params.Form → Form | .Three => .three | .Pairs => .pairs | .Slots => .slots
def IsRow (x : params.Row) (ρ : Row) : Prop := ρ ∈ rows ∧ (x.pieces = .Stock ↔ ρ.vp1 = 0) ∧ x.tilt.val = ρ.tilt ∧ ρ =
  ⟨x.number.val, x.n.val, (x.piece.val[0]!).val, (x.piece.val[1]!).val, x.v.val, x.hid.val, x.grid.val, x.g.val, x.bits.val,
    x.a.val, x.bnd.val, x.level.val, x.ln_mz.val, x.nom.val, ρ.tilt, x.off.val, x.nb.val⟩
structure IsTerms (x : describe.Terms) (τ : Terms) : Prop where
  (fit : τ.Fit) (form : form x.form = τ.form) (row : IsRow x.row τ.row) (T : x.t.val = τ.T) (N : x.n.val = τ.N)
  (team : x.team.val = τ.team) (blocks : nats x.blocks.val = τ.blocks)
/-- v holds the vector w mod q. -/
def IsImage (v : List Poly) (w : Vec 6 Fq) : Prop := v.length = 6 ∧ AllRed v 6 ∧ fqs 6 v = w
/-- x holds y, with coefficients of size at most b. -/
def IsVec (b : ℕ) (x : rime.arith.Pair) (y : Pair) : Prop :=
  Sized x ∧ pair x = y ∧ In (-b) (b + 1) x.one.val ∧ In (-b) (b + 1) x.two.val
/-- a holds the transform of A. -/
def IsMat (a : mldsa.ring.Matrix) (A : Mat) : Prop := ∃ B : Vector (Vector Fips204.Rq 5) 6, IsMatrix a B ∧ Fips204.toMat B = A

variable [ogive.Ext] (φ : Fns)
/-! ## Groups and signers -/
/-- The tables of steering that the crate of the form makes from A and the low part of t. -/
def IsSteering (x : group.Steering) (g : Group) : Prop := ∃ a, ∃ t0 : Slice SignedPoly, IsMat a g.A ∧ t0.length = 6 ∧
  vz 6 t0.val = low g.t ∧ match x with
    | .Tight t => g.τ.form = .three ∧ all_live.steer.table a t0 = ok t
    | .Wide t => g.τ.form ≠ .three ∧ rime.steer.table a t0 = ok t
/-- x holds g, and the tables that the crate makes from it. -/
structure IsGroup (x : group.Group) (g : Group) : Prop where
  terms : IsTerms x.terms g.τ
  names : bytes x.did.val = g.did ∧ bytes x.gid.val = g.gid ∧ bytes x.sid.val = g.sid ∧ Same x.pk g.pk ∧ bytes x.tr.val = g.tr
  ids : Sames x.ids g.ids ∧ g.ids.map List.length = g.τ.parties.map g.τ.idsLen
  images : List.Forall₂ (fun v w => IsImage v.val w) x.images.val g.images ∧ g.images.length = g.τ.blocks.length
  matrix : g.rho.length = 32 ∧ ∃ B ∈ Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used g.rho, IsMatrix x.a B ∧ Fips204.toMat B = g.A
  key : x.public.set = .MlDsa65 ∧ IsPublic x.public g.pk
  steering : IsSteering x.steering g
  tables : nonce.Sampler.new x.terms.row = ok x.sampler ∧ score.Scale.new x.terms.row = ok x.scale ∧
    ∃ z : U64, z.val = 64 * g.τ.row.V ∧ rime.parts.trials z = ok x.trials
/-- (V9). -/
def Signer.Checked (s : Signer) : Prop :=
  let ρ := s.g.τ.row
  if s.g.τ.form = .three then ∀ S m, s.g.τ.Serves S → has S s.i → has S m → m ≠ s.i → ρ.Passes (s.triple S m)
  else Rime.keyCheck ρ.nb ρ.nom ρ.tilt ρ.off s.scaled
/-- x holds s, whose pieces have coefficients of size at most 90 and whose shares have passed the key check. -/
structure IsSigner (x : signer.Signer) (s : Signer) : Prop where
  group : IsGroup x.g s.g
  party : x.i.val = s.i ∧ s.i ∈ s.g.τ.parties
  keys : x.keys.val.map (bytes ·.val) = s.g.τ.parties.map s.key
  held : nats x.held.val = s.g.τ.held s.i
  seeds : Same x.seeds ((s.g.τ.held s.i).flatMap s.seed) ∧ ∀ U ∈ s.g.τ.held s.i, (s.seed U).length = 32
  pieces : List.Forall₂ (IsVec 90) x.pieces.val ((s.g.τ.held s.i).map s.piece)
  second : ∀ U ∈ s.g.τ.held s.i, ∀ p, |(s.piece U).2 p| ≤ 17
  checked : s.Checked

/-! ## Finished pools -/
def IsLink (x : link.Link) (G : Link) : Prop :=
  form x.form = G.form ∧ bytes x.key.val = G.key ∧ bytes x.pid.val = G.pid ∧ x.set.val = G.set
def IsKit (x : pool.Kit) (k : Kit) : Prop := nats x.mask.val = [k.mask.1, k.mask.2] ∧ nats x.bits.val = [k.bits.1, k.bits.2]
/-- x holds the pool a, which was made under the terms τ. -/
structure IsPool (τ : Terms) (x : pool.Pool) (a : Pool) : Prop where
  fit : τ.Fit
  names : bytes x.gid.val = a.gid ∧ bytes x.pid.val = a.pid ∧ bytes x.toss.val = a.toss ∧ bytes x.common.val = a.common ∧
    bytes x.taken.val = a.taken
  set : x.i.val = a.i ∧ x.set.val = a.set ∧ τ.Serves a.set
  places : nats x.places.val = a.places ∧ a.places = τ.places a.set ∧ x.at.val = a.p ∧ a.places[a.p]? = some a.i
  links : List.Forall₂ IsLink x.links.val a.links ∧ a.links.length = (if τ.form = .three then 2 else 1) ∧ ∀ G ∈ a.links, G.form = τ.form
  shares : List.Forall₂ (IsVec 512) x.shares.val a.shares ∧ a.shares.length = a.links.length ∧
    (τ.form = .three → ∀ X ∈ a.shares, τ.row.Passes X)
  attempts : x.attempts.val = a.J ∧ x.next.val = a.next ∧ a.next ≤ a.J ∧ a.J ≤ 4096
  kits : List.Forall₂ IsKit x.kits.val a.kits ∧ x.counter.val = a.counter ∧ a.counter ≤ a.kits.length ∧ a.kits.length ≤ 4096
  link : x.link.map (bytes ·.val) = a.link ∧ (τ.form = .three → a.link = none)
/-- x holds the record a of a pool, which was made under the terms τ. -/
structure IsSeen (τ : Terms) (x : seen.Seen) (a : Seen) : Prop where
  names : bytes x.gid.val = a.gid ∧ bytes x.pid.val = a.pid
  set : x.set.val = a.set ∧ τ.Serves a.set ∧ nats x.places.val = a.places ∧ a.places = τ.places a.set
  counts : x.attempts.val = a.J ∧ x.kits.val = a.kits ∧ a.J ≤ 4096 ∧ a.kits ≤ 4096
def IsAsked (x : list.Asked) (a : Asked) : Prop :=
  x.set.val = a.set ∧ x.approvers.val = a.approvers ∧ Same x.ctx a.ctx ∧ Same x.msg a.msg ∧ bytes x.pool.val = a.pool ∧
  x.slots.val = a.slots ∧ x.attempts.val.map (fun y => (bytes y.1.val, y.2.val)) = a.attempts
end Refine.Ogive
