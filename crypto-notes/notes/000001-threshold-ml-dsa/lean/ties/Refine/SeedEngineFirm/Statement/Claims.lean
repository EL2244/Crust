import Refine.SeedEngine.Statement.Bytes
import Refine.Mldsa.Statement.Listed
import Rust.SeedEngineSpot.Funs
/-! # Signed claims

The paragraph on claims in section 2 of specs/exact-robust.md. Signatures are those of ML-DSA-87 in FIPS 204, with the bounds on loops that
the crate mldsa keeps. -/
noncomputable section
namespace Refine.SeedEngineFirm
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine Refine.SeedEngine
open seed_engine.firm.claims (Tag Signer Roster)
open Common (Bytes)
open Fips204 (ml87 real)
open Refine.Mldsa (read used IsPublic IsSigning)

def tagNo : Tag → ℕ
  | .Summary => 0 | .Value => 1 | .Claim => 2 | .Point => 3 | .Sketch => 4
/-- What holder j signs. -/
def claimText (kid : Bytes) (tag : Tag) (j : ℕ) (on values : Bytes) : Bytes := kid ++ le 1 (tagNo tag) ++ le 1 j ++ on ++ values
/-- The name of a key, the keys for claims of all holders, and the context of their signatures. -/
structure Board where
  kid : Bytes
  keys : List Bytes
  context : Bytes
/-- Holder j has signed these values. -/
def Signs (b : Board) (tag : Tag) (j : ℕ) (on values sig : Bytes) : Prop := j < b.keys.length ∧
  Fips204.verify ml87 real used b.keys[j]! (claimText b.kid tag j on values) sig b.context = some (some true)
/-- r holds the expansions of these keys. -/
def IsRoster (r : Roster) (b : Board) : Prop := bytes r.kid.val = b.kid ∧ bytes r.context.val = b.context ∧
  List.Forall₂ (fun key pk => key.set = .MlDsa87 ∧ IsPublic key pk) r.keys.val b.keys
/-- A key has its length, its matrix exists, and it is not blank. -/
def WellFormed (pk : Bytes) : Prop := pk.length = ml87.pkLen ∧ (Fips204.expandA ml87 real used (Fips204.part pk 0 32)).isSome ∧
  Refine.Mldsa.Filled ml87 pk

/-- What a signer holds: its number, its key, its context, k and k', and the count of uses. -/
structure Pen where
  me : ℕ
  key : Bytes
  context : Bytes
  coins : Bytes × Bytes
  uses : ℕ
def IsSigner (s : Signer) (p : Pen) : Prop := s.me.val = p.me ∧ (s.key.set = .MlDsa87 ∧ IsSigning s.key p.key) ∧
  bytes s.context.val = p.context ∧ (bytes s.coins.val.val, bytes s.more.val.val) = p.coins ∧ s.used.val = p.uses
/-- The 64 bytes of draw number n, and the signature that use number n gives, if any. -/
def Pen.draw (p : Pen) (n : ℕ) : Bytes := read (prf p.coins.1 "seed-engine/firm-draw" (p.coins.2 ++ le 8 n)) 0 64
def Pen.attempt (p : Pen) (text : Bytes) (n : ℕ) : Option Bytes :=
  (Fips204.sign ml87 real used p.key text p.context (short p.coins.1 "seed-engine/firm-hedge" (p.coins.2 ++ le 8 n))).join
/-- Use number n is the first after the present ones that gives a signature, which is sig. -/
def Pen.Gives (p : Pen) (text : Bytes) (n : ℕ) (sig : Bytes) : Prop :=
  p.uses < n ∧ n < 2 ^ 64 ∧ p.attempt text n = some sig ∧ ∀ m, p.uses < m → m < n → p.attempt text m = none
def firmContext : Bytes := text "seed-engine/firm-claim"

/-- **Rosters.** new takes exactly the lists of distinct and well-formed keys, and holds tests a signature on all bytes. -/
def Rosters : Prop := Words64 →
  (∀ (kid : Array U8 64#usize) (keys : Slice (alloc.vec.Vec U8)), let pks := keys.val.map (bytes ·.val)
    firm.claims.Roster.new kid keys ⦃ r => (r.isSome ↔ pks.Nodup ∧ ∀ pk ∈ pks, WellFormed pk) ∧
      ∀ x ∈ r, IsRoster x ⟨bytes kid.val, pks, firmContext⟩ ⦄) ∧
  (∀ a b : Array U8 64#usize, firm.claims.holders a b ⦃ r => bytes r.val = digest "seed-engine/firm-holders" (bytes a.val ++ bytes b.val) ⦄) ∧
  ∀ r b, IsRoster r b → firm.claims.Roster.impl.kid r ⦃ x => bytes x.val = b.kid ⦄ ∧
    (∀ c : Slice U8, c.val.length < 256 → firm.claims.Roster.under r c ⦃ r' => IsRoster r' { b with context := bytes c.val } ⦄) ∧
    ∀ tag (j : Usize) (on : Array U8 64#usize) (values sig : Slice U8), values.val.length < 2 ^ 60 →
      firm.claims.Roster.holds r tag j on values sig ⦃ x => (x = true ↔ Signs b tag j.val (bytes on.val) (bytes values.val) (bytes sig.val)) ⦄

/-- **Signers.** new refuses fresh bytes that are all zero, and else expands the key of the seed and draws k and k'. sign returns if some later use gives a signature. -/
def Signers : Prop := Words64 →
  (∀ (me : Usize) (seed : Array U8 32#usize) (fresh : Array U8 64#usize),
    let own := oracle "seed-engine/firm-own" (bytes seed.val ++ bytes fresh.val)
    firm.claims.Signer.new seed me fresh ⦃ r => if bytes fresh.val = List.replicate 64 0 then r = none else
      match Fips204.keyGen ml87 real used (bytes seed.val) with
      | some (pk, sk) => ∃ s v, r = some (s, v) ∧ bytes v.val = pk ∧ IsSigner s ⟨me.val, sk, firmContext, (read own 0 32, read own 32 32), 0⟩
      | none => r = none ⦄) ∧
  ∀ s p, IsSigner s p →
    (∀ c : Slice U8, c.val.length < 256 → firm.claims.Signer.under s c ⦃ s' => IsSigner s' { p with context := bytes c.val } ⦄) ∧
    firm.claims.Signer.lasting s ⦃ r => bytes r.val = p.draw 0 ⦄ ∧
    (p.uses + 1 < 2 ^ 64 → firm.claims.Signer.impl.coins s ⦃ r s' => bytes r.val = p.draw (p.uses + 1) ∧ IsSigner s' { p with uses := p.uses + 1 } ⦄) ∧
    ∀ (kid on : Array U8 64#usize) tag (values : Slice U8) n sig, values.val.length < 2 ^ 60 →
      p.Gives (claimText (bytes kid.val) tag p.me (bytes on.val) (bytes values.val)) n sig →
      firm.claims.Signer.sign s kid tag on values ⦃ r s' => bytes r.val = sig ∧ IsSigner s' { p with uses := n } ⦄

end Refine.SeedEngineFirm
