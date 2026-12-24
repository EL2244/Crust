import Refine.GraupelKeygen.Statement.Public
import Refine.MoulinUnaided.Statement.Forms
import Rust.GraupelKeygen.Funs
/-! # What the claims ask of the calls that leave the crate

The functions of src/ext.rs, the last six of src/hash.rs and the hashes of graupel and graupel-reshare are fields of the class
Ext. The laws say that these calls return, on the inputs that key generation gives them, what the functions of U give, in
vectors of the right lengths and ranges. They fix nothing else of U. In f x ⦃ r => P r ⦄ the call f x returns some r for
which P r holds, so it neither panics nor runs forever. -/
noncomputable section
namespace Refine.GraupelKeygen
open Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel_keygen Refine.MoulinUnaided.Wire
open _root_.Graupel (chainPrimes)
open _root_.Graupel.Keygen.Checks (prime)
open Refine.GraupelFhe (Limbs)

def RowIs (r : graupel_fhe.table.Row) (s : Shape) : Prop :=
  r.kind = s.kind ∧ r.number.val = s.number ∧ nats r.primes.val = s.primes ∧ r.count.val = s.count
/-- n integers of size below 2^b. -/
def Sized (n b : ℕ) (x : Slice I64) : Prop := x.val.length = n ∧ ∀ a ∈ x.val, |a.val| < 2 ^ b
/-- One half of the row s: its limbs in a row, each below its prime. -/
def Formed (s : Shape) (v : List ℕ) : Prop :=
  v.length = s.primes.length * s.count ∧ ∀ i < s.primes.length, ∀ k < s.count, v.getD (s.count * i + k) 0 < s.primes.getD i 0
def halvesOf (h : Option (Array (alloc.vec.Vec U32) 2#usize)) : Halves := h.map fun a => (nats a.val[0]!.val, nats a.val[1]!.val)

variable [X : Ext] (U : Outside)
structure Kems : Prop where
  pub : ∀ s, graupel_reshare.ext.public_key s ⦃ v => bytes v.val = U.pub (bytes s.val) ⦄
  valid : ∀ k, ext.valid_key k ⦃ b => (b ↔ U.valid (bytes k.val)) ⦄
  enc : ∀ k r, ext.encapsulate k r ⦃ o => o.map (fun x => (bytes x.1.val, bytes x.2.val.val)) = U.enc (bytes k.val) (bytes r.val) ⦄
  dec : ∀ s c, ext.decapsulate s c ⦃ o => o.map (bytes ·.val.val) = U.dec (bytes s.val) (bytes c.val) ⦄
  sizes : (∀ k, U.valid k → k.length = 1568) ∧ ∀ k r, ∀ x ∈ U.enc k r, x.1.length = 1568

structure Hashes : Prop where
  committee : ∀ t o (keys : Slice _), keys.val.length ≤ 128 → (∀ k ∈ keys.val, k.val.length = 1568) →
    graupel_reshare.hash.committee t o keys ⦃ d => bytes d.val = U.committee t.val o.val (owned keys.val) ⦄
  pairHalf : ∀ (s : Slice U8) (a b : Usize) c (low high : Slice U8), s.val.length = 32 → a.val ≤ 128 → b.val ≤ 128 →
    low.val.length = 1568 → high.val.length = 1568 → hash.pair_key_half s a b c low high ⦃ v =>
      bytes v.val.val = U.pairHalf (bytes s.val) a.val b.val (bytes c.val) (bytes low.val) (bytes high.val) ⦄
  matrix : ∀ ρ, graupel.hash.matrix ρ ⦃ m => Refine.Graupel.IsMat m (U.matrix (fixed 32 ρ.val)) ⦄
  half : ∀ (seed kind : Slice U8) (n : Usize) (p : U64) (count : Usize), seed.val.length = 32 → kind.val.length ≤ 32 → n.val < 20 →
    p.val ∈ chainPrimes → count.val ≤ 61440 → hash.half seed kind n p count ⦃ v =>
      nats v.val.val = upTo count.val fun k => (U.half (bytes seed.val) (bytes kind.val) n.val p.val k).val ⦄
  projection : ∀ sid (coin : Slice U64) (x : List Moulin.Fp) (k n : Usize), Holding coin.val x → x.length = 12 → k.val < 512 → n.val = 15360 →
    hash.projection_row sid coin k n ⦃ v => bytes v.val = (U.projection (bytes sid.val) x k.val).first 15360 ⦄
  claim : ∀ sid (coin : Slice U64) (x : List Moulin.Fp) (c count : Usize) (p : U64), Holding coin.val x → x.length = 12 → c.val < 248 →
    count.val ≤ 15360 → p.val ∈ q :: chainPrimes → hash.claim_weights sid coin c count p ⦃ v =>
      nats v.val.val = upTo count.val fun i => (U.claim (bytes sid.val) x c.val p.val i).val ⦄
  forms : ∀ sid (coin : Slice U64) (x : List Moulin.Fp) (count : Usize), Holding coin.val x → x.length = 12 → count.val = 3 * 5390 →
    hash.form_weights sid coin count ⦃ v => Holding v.val.val (upTo count.val (U.forms (bytes sid.val) x)) ⦄
  keyId : ∀ x : Slice U8, x.val.length = 2082 → graupel.hash.key_id x ⦃ d => bytes d.val = U.keyId (bytes x.val) ⦄
  storedKey : ∀ (key : Slice U8) sid (low high : Usize), key.val.length = 32 → low.val ≤ 128 → high.val ≤ 128 →
    graupel_reshare.hash.stored_pair_key key sid low high ⦃ v => bytes v.val = U.storedKey (bytes key.val) (bytes sid.val) low.val high.val ⦄
  record : ∀ x keys : Slice U8, x.val.length = 322560 → keys.val.length ≤ 4096 →
    graupel_reshare.hash.record x keys ⦃ d => bytes d.val = U.record (bytes x.val) (bytes keys.val) ⦄
  coinKey : ∀ (hk : Slice U8) handle record, hk.val.length = 64 → graupel_reshare.hash.reshare_coin_key hk handle record ⦃ v =>
    bytes v.val.val = U.coinKey (bytes hk.val) (bytes handle.val) (bytes record.val) ⦄

/-- The streams of dealt points and of their pads. -/
def Points : Prop := ∀ (word key : Slice U8) sid (i j : Usize) dg (count : Usize) (pad : Bool),
  bytes word.val = ascii (if pad then "graupel/keygen/encrypt" else "graupel/keygen/point") → key.val.length = 32 →
  i.val ≤ 128 → j.val ≤ 128 → count.val = 15420 → hash.point word key sid i j dg count ⦃ v =>
    Limbs 15420 v.val.val (U.point pad (bytes key.val) (bytes sid.val) i.val j.val (bytes dg.val)) ⦄

/-- The calls into graupel-fhe and the core. -/
structure Forms : Prop where
  rows : ext.rows_in_order ⦃ v => List.Forall₂ RowIs v.val shapes ⦄
  label : ∀ k, ext.label k ⦃ v => bytes v.val = ascii (label k) ⦄
  lock : ∀ row s ok g gok (c₁ : Slice U32), RowIs row s → s ∈ shapes → s.kind = .Lock → Sized 15360 52 ok → Sized 960 52 g →
    Sized 15360 52 gok → Formed s (nats c₁.val) → ext.lock_row row ok g gok c₁ ⦃ v =>
      nats v.val = U.lockRow s (ints ok.val) (ints g.val) (ints gok.val) (nats c₁.val) ∧ Formed s (nats v.val) ⦄
  main : ∀ sk sk2 ok s γ, Sized 61440 52 sk → Sized 61440 52 sk2 → Sized 15360 52 ok → Sized 2816 52 s → Sized 128 52 γ →
    ext.dealer sk sk2 ok s γ ⦃ D => ∀ row r (c₁ : Slice U32) e, RowIs row r → r ∈ shapes.drop 24 → Formed r (nats c₁.val) →
      Sized 61440 14 e → ext.main_row D row c₁ e ⦃ v => nats v.val = U.mainRow (ints sk.val) (ints sk2.val) (ints ok.val)
        (ints s.val) (ints γ.val) r (nats c₁.val) (ints e.val) ∧ Formed r (nats v.val) ⦄ ⦄
  pull : ext.adjoint ⦃ A => ∀ (l : Fin 34) (p : U64) (eta alpha : Slice U64) (rows : Slice _) (groups : Slice (Array Usize 2#usize))
    (halves : Slice _) η α, p.val = prime l → Below (prime l) eta.val η → Below (prime l) alpha.val α → List.Forall₂ RowIs rows.val shapes →
    groups.val.map (nats ·.val) = upTo 72 (fun r => [offset r / 61440, offset r % 61440 / 15360]) →
    List.Forall₂ (fun h s => match halvesOf h with
      | none => prime l ∉ s.primes
      | some x => prime l ∈ s.primes ∧ ∀ y ∈ [x.1, x.2], y.length = s.count ∧ ∀ a ∈ y, a < prime l) halves.val shapes →
    ext.pull_back A p eta rows groups halves alpha ⦃ w => let x := U.pull (prime l) η (halves.val.map halvesOf) α
      let parts := [w.main, w.square, w.opening, w.lock_keys, w.lock_products, w.signing].map (·.val)
      parts.map List.length = [61440, 61440, 15360, 4800, 76800, 2816] ∧ Below (prime l) parts.flatten x.secrets ∧
        Below (prime l) w.gamma.val x.gamma ∧ w.constant.val = x.constant.val ⦄ ⦄
  trial : ∀ y : Slice U8, Fits (.bytes 32 :: limbForms) (bytes y.val) → ext.trial y ⦃ r => match r, U.load (bytes y.val) with
    | .Ok x, .ok z => bytes x.1.val = z.1 ∧ bytes x.2.val = z.2
    | .Err a, .error b => a = b
    | _, _ => False ⦄

/-- All laws, on a machine with words of 64 bits. -/
def Lawful : Prop := Wide ∧ Kems U ∧ Hashes U ∧ Points U ∧ Forms U
end Refine.GraupelKeygen
