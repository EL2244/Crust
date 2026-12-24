import Rust.MoulinLines.Funs
import Refine.MoulinCore.Statement.Signing
import MoulinTracked.Statement.Rejection
import Moulin.Statement.Field
/-! # The linear maps of moulin-lines compute the nonce of the rejection theorem

A claim on a translated call says that it returns, so that it neither panics nor overflows, and what it returns. The main claims are Nonce, Played and Carried.
On any weighted sharing of the secret signs, the factors of the lines and the mixer give
the nonce of onCode, which reads bytes and signs as the code does, once the parties hold shares of the products. The outer
signs may have a sharing of their own, so the calls of both batches are covered. Played says that the calls give onCode and
no other distribution. Carried reads no call. It moves each bound of MoulinTracked.Rejection to onCode, for uniform bytes that the
environment sees and uniform secret signs. No claim here joins the maps and the suites to a model of majority Moulin on lines.
Expands and Hashes take the hash function from X : Ext, so they hold for a random oracle and for cSHAKE256 alike. They hold
for a constant function too, and no claim joins expand to uniform bytes.
Some claims say on which inputs a call does not return. The code panics there, and these claims do not tell a panic from a
loop that does not end.
Rust/Std/Bytes holds bytes, fixed, le, nats, ints and Below, Rust/MoulinCore/Models/Hash holds encoded, and
MoulinTracked/Statement/Lines holds profiles, points, weights and the mixer.

*Premises.* Words have 64 bits. A profile is one of the two that the crate names, places lie in their ranges, vectors have
their lengths, and values mod P are least residues. The order of a mixer is a prime plus
one, which the code does not test, and orders and counts of bytes are at most 2^30.
*Outside.* Both batches and their coordinator. They form the products in MPC, make the secret signs uniform, and bind and open
the coin, under which a random oracle makes the public bytes uniform, fresh and independent of the signs. The bounds are
those of the game of MoulinTracked.Rejection. It has one distribution for all blocks, so a key that also serves another nonce is
outside. The specification opens such a batch after a failed set, which a cheater can force. No claim here plays the game of
the protocol on the code, or reads the online phase of moulin-majority at these suites.
The sealed layer with the module host, the test build, and the derived == and clone. As in Refine.MoulinCore, which joins the model of a stream to
the translated Keccak call by call, for parts shorter than 2^61 bytes: the compiler, the translators and the models of Rust's
library, the success of allocation, time, and wiping. -/
noncomputable section
namespace Refine.MoulinLines
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection
open Common (Bytes)
open _root_.Moulin (P Fp sign)

/-! ## Readings -/
/-- Each word is a least residue mod P. vals reads word number i as a value, and held reads a secret vector. -/
def Reduced (x : List U64) : Prop := ∀ w ∈ x, w.val < P
def vals (x : List U64) (i : ℕ) : Fp := (x.getD i 0#u64).val
def held {T : Type} (v : moulin_core.secret.Secret (alloc.vec.Vec T)) : List T := (show alloc.vec.Vec T from v).val
/-- Bit number n of bytes, from the low end of each byte. -/
def bitOf (y : Bytes) (n : ℕ) : Bool := (y.getD (n / 8) 0).val.testBit (n % 8)
/-- The first n bytes of G on a label and encoded parts. -/
def oracle (X : moulin_core.Ext) (label : String) (parts : List Bytes) (n : ℕ) : Bytes :=
  (X.g (label.toList.map fun c => .ofNat 256 c.toNat) (moulin_core.encoded parts)).first n

section
variable (M : Profile)
/-- The directions, the points, and the place of the outer signs, which follow the points and two own signs of each line. -/
def directions : ℕ := (M.lines + M.skip.2) / M.q ^ 2
def pointCount : ℕ := M.length * M.q ^ 2
def outerAt : ℕ := pointCount M + 2 * M.lines
/-- The number of a point, and the place of a line in the list of all lines. -/
def pointNo (p : M.Point) : ℕ := (M.q * p.1 + p.2.1) * M.q + p.2.2
def listed (l : M.Line) : ℕ := if l < M.skip.1 then l else l + M.skip.2
/-- The bytes of a row, of a direction and of all public signs, and the first byte of the row of a, k and b. -/
def rowBytes : ℕ := (M.q + 7) / 8
def directionBytes : ℕ := M.length * M.q * rowBytes M
def publicBytes : ℕ := directions M * directionBytes M
def rowAt (a k b : ℕ) : ℕ := directionBytes M * a + rowBytes M * (M.q * k + b)
/-- The bit that gives the public sign of line l on level k. A set bit gives -1. -/
def bitNo (l : M.Line) (k : Fin M.length) : ℕ :=
  let m := listed M l; 8 * rowAt M (m / M.q ^ 2) k (m % M.q ^ 2 / M.q) + m % M.q ^ 2 % M.q
def publicOf (y : Bytes) : M.Public := fun l k => !bitOf y (bitNo M l k)
/-- The secret signs of a block in the order of the code, and as the model takes them. The model has an outer sign for each
line, and reads none past the coordinates. -/
abbrev Signs := Fin (outerAt M + 2816 * M.attempts) → Bool
def secretOf (σ : Signs M) : M.Secret :=
  let «at» (t : ℕ) : Bool := if h : t < outerAt M + 2816 * M.attempts then σ ⟨t, h⟩ else true
  (fun p => «at» (pointNo M p), fun l => «at» (pointCount M + l), fun l => «at» (pointCount M + M.lines + l),
    fun v => «at» (outerAt M + v))
/-- The nonce distribution N on the code's own inputs: the bytes of the public signs, and the list of secret signs. -/
def onCode (N : Source M.Public M.Secret M.attempts) : Source (Fin (publicBytes M) → Fin 256) (Signs M) M.attempts :=
  ⟨fun y σ => N.nonce (publicOf M (.ofFn y)) (secretOf M σ), N.variance, N.split⟩
/-- The two factors of a line, on any values e in place of the secret signs. -/
def read (A : M.Public) (e : ℕ → Fp) (l : M.Line) (k : Fin M.length) : Fp := sign (A l k) * e (pointNo M (M.point l k))
def short (A : M.Public) (e : ℕ → Fp) (l : M.Line) : Fp :=
  4⁻¹ * (40 * e (pointCount M + l) + ∑ k : Fin M.length with k.val < 4, read M A e l k)
def long (A : M.Public) (e : ℕ → Fp) (l : M.Line) : Fp :=
  M.own * e (pointCount M + M.lines + l) + ∑ k : Fin M.length with 4 ≤ k.val, M.weight l k * read M A e l k
variable (first : Fin 3 → M.Line)
/-- The class of the line at place m of the list, where class c starts at line first c. A line left out has class 3. -/
def classAt (m : ℕ) : ℕ :=
  if m < first 1 then 0 else if m < first 2 then 1 else if M.skip.1 ≤ m ∧ m < M.skip.1 + M.skip.2 then 3 else 2
/-- The weight of level k in class c. It is 1 on the levels of the first sum and past the last level, and 0 in class 3. -/
def levelWeight (c k : ℕ) : ℤ :=
  if h : c < 3 then if 4 ≤ k ∧ k < M.length then M.weight (first ⟨c, h⟩) k else 1 else 0
end

/-! ## Claims on a profile -/
section
variable (D : profile.Profile) (M : Profile) (first : Fin 3 → M.Line) (N : Source M.Public M.Secret M.attempts)
open layout signs
/-- The numbers, sizes and places of a profile. Distinct points have distinct places among the secret signs, and distinct
lines or levels read distinct public bits. -/
structure Layout : Prop where
  numbers : nats [D.prime, D.levels, D.directions, D.attempts] = [M.q, M.length, directions M, M.attempts] ∧
    D.own_short.val = 40 ∧ D.own_long.val = M.own ∧ D.variance.val = N.variance ∧ D.noise.val = N.split
  sizes : [Profile.plane D, Profile.points D, Profile.dropped D, layout.Profile.lines D, Profile.coordinates D, Profile.second D,
      Profile.outer D, Profile.signs D, Profile.row_bytes D, Profile.direction_bytes D, Profile.public_bytes D].map
      (fun r => (·.val) <$> r) = List.map ok [M.q ^ 2, pointCount M, M.skip.2, M.lines, 2816 * M.attempts, pointCount M + M.lines,
      outerAt M, outerAt M + 2816 * M.attempts, rowBytes M, directionBytes M, publicBytes M]
  point : ∀ (p : M.Point) (k y z : Usize), k.val = p.1 → y.val = p.2.1 → z.val = p.2.2 →
    layout.Profile.point D k y z ⦃ r => r.val = pointNo M p ⦄
  meets : ∀ (k : Fin M.length) (a b c j : Usize), a.val < directions M → b.val < M.q → c.val < M.q → j.val = k →
    Profile.meets D a b c j ⦃ r => r.val = pointNo M (k, .ofNat _ (b.val + a.val * k), .ofNat _ (c.val + a.val ^ 2 * k)) ∧
      ∀ l, listed M l = M.q ^ 2 * a.val + M.q * b.val + c.val → r.val = pointNo M (M.point l k) ⦄
  kind : ∀ a i : Usize, a.val < directions M → i.val < M.q ^ 2 →
    Profile.kind D a i ⦃ r => r.val = classAt M first (M.q ^ 2 * a.val + i.val) ⦄
  place : ∀ a i : Usize, a.val < directions M → i.val < M.q ^ 2 → Profile.place D a i ⦃ r =>
    (∀ l, listed M l = M.q ^ 2 * a.val + i.val → r.val = l) ∧ ((∀ l, listed M l ≠ M.q ^ 2 * a.val + i.val) → r.val = M.q ^ 2 * a.val + i.val) ⦄
  weight : ∀ c k : Usize, layout.Profile.weight D c k ⦃ r => r.val = levelWeight M first c.val k.val ⦄
  weights : Profile.level_weights D ⦃ r =>
    (nats r.val).map Nat.cast = (List.range (4 * M.length)).map fun i => levelWeight M first (i % 4) (i / 4) ⦄
  row : ∀ a k b : Usize, a.val < directions M → k.val < M.length → b.val < M.q →
    Profile.row D a k b ⦃ r => r.val = rowAt M a.val k.val b.val ⦄
  points_apart : Function.Injective (pointNo M) ∧ ∀ p, pointNo M p < pointCount M
  bits_apart : Function.Injective (Function.uncurry (bitNo M)) ∧ ∀ l k, bitNo M l k < 8 * publicBytes M

/-- expand joins the streams of all directions. Two sessions, two coins or two directions give distinct inputs of the hash
function. -/
def Expands : Prop := (∀ (X : moulin_majority.Ext) session coin, signs.expand D session coin ⦃ r => bytes r.val =
  (List.range (directions M)).flatMap fun a =>
    oracle X.toExt "moulin-lines/signs" [bytes session.val, bytes coin.val, le 2 a] (directionBytes M) ⦄) ∧
  ∀ (s c s' c' : Bytes) (a a' : Fin (directions M)), (∀ p ∈ [s, c, s', c'], p.length < 2 ^ 61) →
    moulin_core.encoded [s, c, le 2 a] = moulin_core.encoded [s', c', le 2 a'] → s = s' ∧ c = c' ∧ a = a'

/-- factors gives the two factors of each line, and does not return on public bytes of another length or on too few signs. -/
def Factors : Prop := ∀ (y : Slice U8) (e : Slice U64),
  (y.length = publicBytes M → outerAt M ≤ e.length → Reduced e.val → sums.factors D y e ⦃ r =>
    Below P (held r.1) (short M (publicOf M (bytes y.val)) (vals e.val)) ∧
    Below P (held r.2) (long M (publicOf M (bytes y.val)) (vals e.val)) ⦄) ∧
  (y.length ≠ publicBytes M ∨ e.length < outerAt M → ∀ r, sums.factors D y e ≠ ok r)

/-- The value at place t that the vectors x of n parties share under the weights w. -/
def joined {n : ℕ} (w : Fin n → Fp) (x : Fin n → List U64) (t : ℕ) : Fp := ∑ i, w i * vals (x i) t
/-- **The nonce.** Parties hold shares e of the secret signs σ before the outer ones, and each calls factors on the public bytes
y. Parties then hold shares u of the product of the two shared factors of each line, and each applies the mixer. The shared
result times the outer sign, as the integer of least size, is the nonce. out holds the values of the outer signs, which the
plain batch shares in e after the own signs and the packed batch, whose parties' side is not translated, apart. One party with weight 1 is the case in the clear. -/
def Nonce : Prop := ∀ (y : Slice U8) (σ : Signs M) (n : ℕ) (w : Fin n → Fp) (e : Fin n → Slice U64) (out : ℕ → Fp),
  y.length = publicBytes M → (∀ i, outerAt M ≤ (e i).length ∧ Reduced (e i).val) →
  (∀ t : Fin _, t.val < outerAt M → joined w (fun i => (e i).val) t = sign (σ t)) →
  (∀ t : Fin _, outerAt M ≤ t.val → out (t - outerAt M) = sign (σ t)) →
  ∃ (f : Fin n → _) (U : _), (∀ i, sums.factors D y (e i) = ok (f i)) ∧ (layout.Profile.lines D >>= paley.Paley.new) = ok U ∧
    ∀ (m : ℕ) (v : Fin m → Fp) (u : Fin m → Slice U64), (∀ i, (u i).length = M.lines ∧ Reduced (u i).val) →
    (∀ l < M.lines, joined v (fun i => (u i).val) l = joined w (fun i => held (f i).1) l * joined w (fun i => held (f i).2) l) →
    ∃ z : Fin m → _, (∀ i, paley.Paley.apply U (u i) = ok (z i)) ∧ ∀ j : Fin M.attempts,
      let x (t : ℕ) : ℤ := (out t * joined v (fun i => held (z i)) t).valMinAbs
      (onCode M N).nonce (fixed _ y.val) σ j = (fun k => x (2816 * j + k.val), fun k => x (2816 * j + 1280 + k.val))
/-- The calls give the distribution S. Its variance and its split are two fields of the code's profile, which these calls do not
read. For all public bytes and
secret signs, one party that holds all signs and is given the products gets the nonces of S from factors and the mixer. -/
def Gives (S : Source (Fin (publicBytes M) → Fin 256) (Signs M) M.attempts) : Prop :=
  S.variance = D.variance.val ∧ S.split = D.noise.val ∧ ∀ b σ, ∃ (y : Slice U8) (e u : Slice U64) (f U z : _),
    bytes y.val = .ofFn b ∧ outerAt M ≤ e.length ∧ Reduced e.val ∧ (∀ t : Fin _, vals e.val t = sign (σ t)) ∧
    sums.factors D y e = ok f ∧ u.length = M.lines ∧ Reduced u.val ∧
    (∀ l < M.lines, vals u.val l = vals (held f.1) l * vals (held f.2) l) ∧
    (layout.Profile.lines D >>= paley.Paley.new) = ok U ∧ paley.Paley.apply U u = ok z ∧ ∀ j : Fin M.attempts,
      let x (t : ℕ) : ℤ := (vals e.val (outerAt M + t) * vals (held z) t).valMinAbs
      S.nonce b σ j = (fun k => x (2816 * j + k.val), fun k => x (2816 * j + 1280 + k.val))
/-- **The distribution.** The calls give onCode and no other. -/
def Played : Prop := ∀ S, Gives D M S ↔ S = onCode M N
/-- **The bound.** Each bound on the game with N holds on the game with uniform bytes and a uniform list of signs. -/
def Carried : Prop := ∀ B₀ size bound cap, Bounded N B₀ size bound cap → Bounded (onCode M N) B₀ size bound cap
end

/-! ## Claims on the transform and the mixer -/
/-- A root of unity of order 2^n, and the low n bits of u in reverse order. -/
def root (n : ℕ) : Fp := 7 ^ ((P - 1) / 2 ^ n)
def reversed : ℕ → ℕ → ℕ | 0, _ => 0 | n + 1, u => 2 ^ n * (u % 2) + reversed n (u / 2)
open transform in
/-- forward evaluates a polynomial of 2^n coefficients at the powers of the root in reversed order, and backward applies
the transposed matrix of inverses, which is 2^n times the inverse map. On other lengths the calls do not return. -/
structure Transforms : Prop where
  maps : ∀ (n : ℕ) (len : Usize), 1 ≤ n → n ≤ 17 → len.val = 2 ^ n → Transform.new len ⦃ t => Transform.length t = ok len ∧
    ∀ x : Slice U64, x.length = 2 ^ n → Reduced x.val →
      Transform.forward t x ⦃ r => Below P r.val fun u : Fin (2 ^ n) =>
        ∑ j : Fin (2 ^ n), vals x.val j * root n ^ (reversed n u * j) ⦄ ∧
      Transform.backward t x ⦃ r => Below P r.val fun j : Fin (2 ^ n) =>
        ∑ u : Fin (2 ^ n), vals x.val u * (root n)⁻¹ ^ (reversed n u * j) ⦄ ⦄
  order : ∀ n ≤ 17, IsPrimitiveRoot (root n) (2 ^ n)
  new_stops : ∀ (len : Usize) t, Transform.new len = ok t → ∃ n, 1 ≤ n ∧ n ≤ 17 ∧ len.val = 2 ^ n
  maps_stop : ∀ (t : Transform) (x : Slice U64) r, Transform.forward t x = ok r ∨ Transform.backward t x = ok r →
    x.length = 2 * t.roots.length

/-- U has the order of the mixer of M, and multiplies by it. -/
def Mixes (M : Profile) (U : paley.Paley) : Prop := U.order.val = M.lines ∧
  ∀ x : Slice U64, x.length = M.lines → Reduced x.val →
    paley.Paley.apply U x ⦃ r => Below P (held r) fun i : M.Line => ∑ j : M.Line, M.mixer i j * vals x.val j ⦄
open paley in
/-- The character modulo an odd prime below 2^32, the product at each order up to 2^30 that is a multiple of 4 and a prime plus
one, and the arguments outside which the calls do not return. -/
structure Mixer : Prop where
  character : ∀ p : Usize, p.val.Prime → p.val ≠ 2 → p.val < 2 ^ 32 →
    character p ⦃ r => ints r.val = (List.range p.val).map fun a : ℕ => jacobiSym a p.val ⦄
  made : ∀ (M : Profile) (order : Usize), order.val = M.lines → (M.lines - 1).Prime → M.lines % 4 = 0 → M.lines ≤ 2 ^ 30 →
    Paley.new order ⦃ Mixes M ⦄ ∧ ∀ n ≤ 16, ∀ piece : Usize, piece.val = 2 ^ n → Paley.with_piece order piece ⦃ Mixes M ⦄
  made_stops : ∀ (order piece : Usize) U, (Paley.new order = ok U → 4 ≤ order.val ∧ order.val % 4 = 0) ∧
    (Paley.with_piece order piece = ok U → 4 ≤ order.val ∧ order.val % 4 = 0 ∧ ∃ n ≤ 16, piece.val = 2 ^ n)
  apply_stops : ∀ (U : Paley) (x : Slice U64) r, Paley.apply U x = ok r → x.length = U.order.val

/-! ## Hashes and constants -/
/-- The three hashes of the coin, and the reading of one public bit. -/
structure Hashes (X : moulin_majority.Ext) : Prop where
  piece : ∀ session seeds, hash.piece session seeds ⦃ r =>
    bytes (held r) = oracle X.toExt "moulin-lines/piece" [bytes session.val, bytes seeds.val] 64 ⦄
  bind : ∀ session number piece, hash.bind session number piece ⦃ r =>
    bytes r.val = oracle X.toExt "moulin-lines/bind" [bytes session.val, bytes number.val, bytes piece.val] 192 ⦄
  signs : ∀ session coin a count, count.val ≤ 2 ^ 30 → hash.signs session coin a count ⦃ r =>
    bytes r.val = oracle X.toExt "moulin-lines/signs" [bytes session.val, bytes coin.val, le 2 a.val] count.val ⦄
  bit : ∀ (y : Slice U8) (row c : Usize), row.val + c.val / 8 < y.length →
    moulin_lines.signs.bit y row c ⦃ r => r.val = (bitOf (bytes y.val) (8 * row.val + c.val)).toNat ⦄

open suite in
/-- The constants, and the two suites: profile, parameters in the order of MoulinCore.numbers, and thresholds. The suites
serve majority Moulin, which takes the scales and lifts of the row for up to 40 signers at every size. Its model holds no
count of signers and no widths, and its code only compares them. So the count 128 and the two widths after the lifts are
pinned as the code has them. The rest follows the specification. -/
structure Constants : Prop where
  counts : nats [profile.SHORT, profile.KINDS, profile.RUNS, hash.PIECE_BYTES, hash.BIND_BYTES] = [4, 3, 6, 64, 192] ∧
    profile.DIVISOR.val = 4 ∧ paley.PIECE = ok 32768#usize ∧ transform.LONGEST = ok 131072#usize
  suites : [SUITE_18, SUITE_35].map (fun r => (fun s => (s.profile, MoulinCore.numbers s.params, nats s.thresholds.val)) <$> r) =
    List.map ok [
    (profile.D18, (.Fips204, [18, 128, 5, 20, 196608, 49152, 129339, 20477, 181888, 3184000000, 1348691429588, 10692616742653,
      122, 20, 715 * 2 ^ 44, 19, 925 * 2 ^ 41]), [35171180431874, 35157988778625, 35131605498088, 35078839144703,
      34973308099424, 34762259299995, 34340268004762, 33497135030854, 31817640115096, 28512002006738, 22302893581649,
      14593915081228, 2585452528077]),
    (profile.D35, (.Fips204, [35, 128, 5, 20, 196608, 49152, 172539, 41236, 181888, 3184000000, 1288059903825, 10805795590743,
      122, 20, 506 * 2 ^ 45, 19, 505 * 2 ^ 43]), [35169901046125, 35155430008313, 35126487966962, 35068604158426,
      34952838734651, 34721325432219, 34258439147933, 33333787853718, 31493414357675, 27882808206866, 21184173587000,
      12685793914977, 1985080093353])]
  accepted : Of18.Insts.Moulin_linesSuiteAccepted.SUITE = SUITE_18 ∧ Of35.Insts.Moulin_linesSuiteAccepted.SUITE = SUITE_35

structure OnProfile (D : profile.Profile) (M : Profile) (first : Fin 3 → M.Line) (N : Source M.Public M.Secret M.attempts) :
    Prop where
  layout : Layout D M first N
  expand : Expands D M
  factors : Factors D M
  mixes : (moulin_lines.layout.Profile.lines D >>= paley.Paley.new) ⦃ Mixes M ⦄
  nonce : Nonce D M N
  played : Played D M N
  carried : Carried M N

/-- The first lines of the three classes. At 35 directions class 1 is empty. -/
def first18 : Fin 3 → p18.Line := ![⟨0, by decide⟩, ⟨422512, by decide⟩, ⟨445897, by decide⟩]
def first35 : Fin 3 → p35.Line := ![⟨0, by decide⟩, ⟨407345, by decide⟩, ⟨407345, by decide⟩]

def Claim : Prop := System.Platform.numBits = 64 →
  OnProfile profile.D18 p18 first18 source18 ∧ OnProfile profile.D35 p35 first35 source35 ∧
  Transforms ∧ Mixer ∧ (∀ X, Hashes X) ∧ Constants
end Refine.MoulinLines
