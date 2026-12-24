import Refine.RimeEarned.Statement.Coordinator
import Rust.RimeEarned.Funs
/-! # How the crate's values are read: outside calls, refusals, rows and groups -/
noncomputable section
open Classical Aeneas Aeneas.Std Result Rust rime_earned rime_earned.capped
open Fips204 (Bytes intt)
open Refine.Mldsa (IsMatrix IsPublicOn AllRed vq par)
namespace Refine.RimeEarned
open RimeCapped

/-! ## Outside calls -/
def Same (v : alloc.vec.Vec U8) (b : Bytes) : Prop := bytes v.val = b
section
variable (φ : Fns)
/-- The call gives HW in an array, in a vector of n bytes, or in n blocks. -/
def Fills {N : Usize} (r : Result (Array U8 N)) (tag : String) (parts : List Bytes) : Prop := r ⦃ a => bytes a.val = φ.HW tag parts N.val ⦄
def Streams (r : Result (alloc.vec.Vec U8)) (n : Usize) (tag : String) (parts : List Bytes) : Prop :=
  n.val ≤ 2 ^ 16 → r ⦃ (Same · (φ.HW tag parts n.val)) ⦄
def Blocks (r : Result (alloc.vec.Vec (Array U8 136#usize))) (n : Usize) (tag : String) (parts : List Bytes) : Prop :=
  n.val ≤ 2 ^ 16 → r ⦃ v => v.val.flatMap (bytes ·.val) = φ.HW tag parts (136 * n.val) ⦄
end
/-- The calls of capped/hash.rs, capped/ext.rs and pieces/labels.rs, and of hash.rs of rime-wider, return and compute
the functions φ. Those of ML-KEM do so on keys and ciphertexts of their length (encaps on keys that passed their check), labelled on labels of 1 to 63 bytes,
sign on contexts under 256 bytes, f on at most 2^16 blocks with counters below 2^32, and the calls that take a length on at most 2^16 bytes or blocks. -/
structure Computes [rime_earned.Ext] (φ : Fns) : Prop where
  shake256 : ∀ y out, hash.shake256 y out ⦃ r => bytes r.val = first (φ.shake (bytes y.val)) out.length ⦄
  labelled : ∀ l y out, l.val ≠ [] → l.length < 64 →
    hash.labelled l y out ⦃ r => bytes r.val = first (φ.labelled (bytes l.val) (bytes y.val)) out.length ⦄
  f : ∀ k purpose (start : U32) label out, start.val + out.length ≤ 2 ^ 32 → out.length ≤ 2 ^ 16 → hash.f k purpose start label out ⦃ r =>
    r.val.map (bytes ·.val) = (List.range out.length).map fun m => φ.block (bytes k.val) purpose.val (start.val + m) (bytes label.val) ⦄
  identity : ∀ k, ext.identity k ⦃ r => r.length ≤ 2592 ∧ Same r (φ.identity (bytes k.val)) ⦄
  sign : ∀ k ctx msg rnd, ctx.length < 256 → ext.sign k ctx msg rnd ⦃ r => (∀ s ∈ r, s.length = 4627) ∧
    r.map (bytes ·.val) = φ.sign (bytes k.val) (bytes ctx.val) (bytes msg.val) (bytes rnd.val) ⦄
  verify : ∀ vk ctx msg sig, ext.verify vk ctx msg sig ⦃ r => r = φ.verify (bytes vk.val) (bytes ctx.val) (bytes msg.val) (bytes sig.val) ⦄
  ek : ∀ dz, ext.kem_public dz ⦃ r => r.length = 1568 ∧ Same r (φ.ek (bytes dz.val)) ⦄
  valid : ∀ ek, ek.length = 1568 → ext.kem_valid ek ⦃ r => r = φ.valid (bytes ek.val) ⦄
  enc : ∀ ek coins, ek.length = 1568 → φ.valid (bytes ek.val) → ext.encaps ek coins
    ⦃ ct k => ct.length = 1568 ∧ (bytes ct.val, bytes k.val) = φ.enc (bytes ek.val) (bytes coins.val) ⦄
  dec : ∀ dz ct, ct.length = 1568 → ext.decaps dz ct ⦃ k => bytes k.val = φ.dec (bytes dz.val) (bytes ct.val) ⦄
  group : ∀ x, Fills φ (pieces.ramp.group x) "group" [bytes x.val]
  piece : ∀ x salt m n, Blocks φ (pieces.ramp.piece x salt m n) n "piece" [bytes x.val, bytes salt.val, le 8 m.val]
  groupKey : ∀ G x, Fills φ (pieces.ramp.group_key G x) "group-key" [le 8 G.val, bytes x.val]
  noise : ∀ k salt m n, Blocks φ (pieces.ramp.noise k salt m n) n "noise" [bytes k.val, bytes salt.val, le 8 m.val]
  subSeed : ∀ s x, Fills φ (pieces.ramp.sub_seed s x) "sub-seed" [bytes s.val, bytes x.val]
  subSeed64 : ∀ s x, Fills φ (pieces.ramp.sub_seed64 s x) "sub-seed-64" [bytes s.val, bytes x.val]
  run : ∀ s did fresh, Fills φ (pieces.ramp.run s did fresh) "run" [bytes s.val, bytes did.val, bytes fresh.val]
  draw : ∀ run title x n, Streams φ (pieces.ramp.draw run title x n) n "draw" [bytes run.val, bytes title.val, le 8 x.val]
  coin : ∀ did j cts x, Fills φ (pieces.ramp.coin_commitment did j cts x) "coin-commitment"
    [bytes did.val, le 2 j.val, bytes cts.val, bytes x.val]
  contribution : ∀ did vw j x, Fills φ (pieces.ramp.contribution did vw j x) "contribution"
    [bytes did.val, bytes vw.val, le 2 j.val, bytes x.val]
  mask : ∀ k salt n, Streams φ (pieces.ramp.keygen_mask k salt n) n "keygen-mask" [bytes k.val, bytes salt.val]
  sealing : ∀ k m, Fills φ (pieces.ramp.seal k m) "seal" [bytes k.val, le 8 m.val]
  description : ∀ x, Fills φ (pieces.labels.description x) "description" [bytes x.val]
  entry : ∀ did vw r j x, Fills φ (pieces.labels.entry did vw r j x) "entry"
    [bytes did.val, bytes vw.val, le 1 r.val, le 2 j.val, bytes x.val]
  kid : ∀ did vw rho gid, Fills φ (pieces.labels.key_identifier did vw rho gid) "key-identifier"
    [bytes did.val, bytes vw.val, bytes rho.val, bytes gid.val]
  pair : ∀ did vw i j low high, Fills φ (pieces.labels.pair did vw i j low high) "pair"
    [bytes did.val, bytes vw.val, le 2 i.val, le 2 j.val, bytes low.val, bytes high.val]
  seedDigest : ∀ did vw m x, Fills φ (pieces.labels.seed_digest did vw m x) "seed-digest"
    [bytes did.val, bytes vw.val, le 8 m.val, bytes x.val]
  opening : ∀ x, Fills φ (pieces.labels.opening x) "opening" [bytes x.val]
  salt : ∀ did vw x, Fills φ (pieces.labels.salt did vw x) "salt" [bytes did.val, bytes vw.val, bytes x.val]
  view : ∀ vw r x, Fills φ (pieces.labels.view vw r x) "view" [bytes vw.val, le 1 r.val, bytes x.val]

/-! ## Refusals -/
def why : Abort → Why
  | .Malformed => .malformed | .Coordinator => .coordinator | .Party j => .party j.val | .Nobody => .nobody | .Stale => .stale
  | .Waited => .waited | .Fault => .fault | .Check => .check | .Refused => .refused
abbrev Res (α : Type) := core.result.Result α Abort
/-- The call gives a value that stands for the specification's, or refuses for the same reason. -/
def Gives {α β : Type} (P : α → β → Prop) : Res α → Except Why β → Prop
  | .Ok a, .ok b => P a b
  | .Err e, .error w => why e = w
  | _, _ => False
/-- A state and a message. -/
def Sends {σ τ : Type} (P : σ → τ → Prop) (x : σ × alloc.vec.Vec U8) (y : τ × Bytes) : Prop := P x.1 y.1 ∧ Same x.2 y.2

/-! ## Rows and groups -/
def kind : params.Kind → Kind | .Fixed => .fixed | .Pieces => .pieces | .Groups => .groups
def IsRow (x : params.Row) (ρ : Row) : Prop := ρ ∈ rows ∧ ρ =
  ⟨⟨⟨x.number.val, x.t.val, x.b1.val, x.ba.val, x.bb.val, x.l.val, x.ratio.val, x.fine.val, x.m.val, x.ha.val, x.hb.val, x.ca.val,
    x.cb.val, x.d0.val, x.cap.val, x.s0.val, x.k.val, 0, x.x1.val, x.x2.val, x.nb1.val, x.nb2.val, 0, 0, x.lm.val, 0, 0, 0, 0,
    x.chi.val, x.a1.val, x.a2.val, x.nr.val, x.fm.val, x.fe.val, x.nc.val, x.lv.val, x.dl.val, nats x.counts.val⟩,
    x.n.val, x.bw.val, x.l0.val, x.hw.val, x.cw.val, x.ng.val, x.nk.val⟩, kind x.kind, par x.set, x.h.val, x.listed.val, x.peak.val,
    x.squares.val, x.price.val, x.ceiling.val, x.p1.val, x.p2.val, x.gam.val, ρ.sizes⟩ ∧
  List.Forall₂ (fun y s => y.k.val = s.k ∧ y.v.val = s.v ∧ ints y.w.val = s.w.map (↑)) x.sizes.val ρ.sizes
/-- v holds n polynomials with the coefficients x. -/
def Holds {ty : IScalarTy} (n : ℕ) (v : List (Array (IScalar ty) 256#usize)) (x : ℕ → ℤ) : Prop :=
  v.length = n ∧ ∀ p < 256 * n, ((v[p / 256]!).val[p % 256]!).val = x p
/-- x holds g, whose t0 has coefficients of size at most 2^12, and the tables that the crate makes from the row. Its test on the sum shown passes. -/
structure IsGroup [rime_earned.Ext] (x : group.Group) (g : Group) : Prop where
  (row : IsRow x.row g.ρ)
  (names : bytes x.did.val = g.did ∧ bytes x.gid.val = g.gid ∧ Same x.pk g.pk ∧ bytes x.tr.val = g.tr)
  (matrix : IsMatrix x.a g.A ∧ x.a1.length = g.ρ.k ∧ AllRed x.a1.val g.ρ.k ∧ vq x.a1.val g.ρ.k = g.A.map (intt ·[1]!))
  (key : x.public.set = x.row.set ∧ IsPublicOn x.public g.pk g.A g.tr)
  (low : Holds g.ρ.k x.low.val g.t₀ ∧ ∀ p < g.ρ.nP, |g.t₀ p| ≤ 4096)
  (images : g.images.length = (if g.ρ.kind = .fixed then g.ρ.T else 0) ∧
    List.Forall₂ (fun v t => v.length = g.ρ.k ∧ AllRed v.val g.ρ.k ∧ vq v.val g.ρ.k = t) x.images.val g.images)
  (tables : (params.Row.wide x.row >>= round.Grid.coarse) = ok x.wide ∧ round.Grid.coarse x.row = ok x.coarse ∧
    round.Grid.fine x.row = ok x.fine ∧ spectrum.Tables.new = ok x.tables ∧ admit.Admit.new x.row = ok x.admit ∧
    (params.Row.l1 x.row >>= gauss.Planes.new (1099511627776#u64, x.row.b1)) = ok x.first ∧ pick.moves x.row.listed = ok x.moves)
  (sealed : x.sound = ok true)
end Refine.RimeEarned
