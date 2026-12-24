import Refine.Pingo.Statement.Keys
/-! # Rounds 3 to 5 of several runs

These claims speak of the text of Statement.Keys alone. A commitment hashes sd and binds no byte of a contribution: a party signs on any
well-formed contributions at other places. It binds sd, up to a collision. An honest owner's padded entry is held by (G6) and
the digest of the list. The step from entries to contributions is not claimed, no claim reads the signatures or takes an honest run to a
key that loads, and no witness meets the premise that round 3 passes. -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (ofFn range replicate)
open Coin (Row)

/-- Two runs that form one record have one sid, and the entry that passed (G6) at its owner stands in both lists, or the lists collide. -/
def OneList : Prop := ∀ (C : Crypto) (ρ : Row) (a b : Run ρ) m m' r st sg st' sg' t t', (a.certify C m).run = some (.ok ((r, st, sg), t)) →
  (b.certify C m').run = some (.ok ((r, st', sg'), t')) → a.k.sid.length = 64 ∧ a.k.salt.length = 64 ∧ a.rho.length = 32 →
  b.k.sid.length = 64 ∧ b.k.salt.length = 64 ∧ b.rho.length = 32 → slice b.listed 8000 b.k.i = b.own ++ b.part →
  a.k.sid = b.k.sid ∧ (slice a.listed 8000 b.k.i = b.own ++ b.part ∨ (a.listed ≠ b.listed ∧
    hashed "pingo/key-list" (a.k.sid ++ a.listed) 64 = hashed "pingo/key-list" (a.k.sid ++ b.listed) 64))

/-- A run that passes round 5 on an entry whose head is the commitment to sd reads sd there, or two strings collide on 64 bytes. -/
def BindsSd : Prop := ∀ (C : Crypto) (ρ : Row) (a : Run ρ) m r, (a.certify C m).run = some (.ok r) → ∀ j < ρ.N, ∀ sd,
  (slice a.listed 8000 j).take 64 = read (a.sealing j sd) 0 64 →
  slice m 64 j = sd ∨ (slice m 64 j ≠ sd ∧ read (a.sealing j (slice m 64 j)) 0 64 = read (a.sealing j sd) 0 64)

/-- The runs s of all parties, on one name, description and list of coins, pass round 3 with the results y. -/
def Passed {ρ : Row} (s : ℕ → Run ρ) (m : ℕ → Bytes) (y : ℕ → (Run ρ × Bytes) × Bytes) (sid desc coins : Bytes) : Prop :=
  ∀ j < ρ.N, ((s j).k.i : ℕ) = j ∧ (s j).k.sid = sid ∧ (s j).desc = desc ∧ (m j).take (64 * ρ.N) = coins ∧ ((s j).commit (m j)).run = some (.ok (y j))
/-- The one call of round 5 that signs gives a value on the record x. -/
def Run.Signs {ρ : Row} (C : Crypto) (s : Run ρ) (x : Bytes) : Prop := let kid := hashed "pingo/key-id" x 64
  (C.sign (hashed "pingo/enrol-identity" s.lasting 32) context (kid ++ two s.k.i) (s.drawOn 4 kid 32)).isSome
/-- Such runs pass round 4 on the relayed messages, and round 5 with one record, unless signing on it gives no value. -/
def Finishes : Prop := ∀ (C : Crypto) (ρ : Row) s m y sid desc coins, Passed (ρ := ρ) s m y sid desc coins →
  ∃ record, ∀ j < ρ.N, let l := (range ρ.N).flatMap fun j => (y j).1.2
    let r : Run ρ := { (y j).1.1 with listed := l }
    let o := (r.certify C ((range ρ.N).flatMap fun j => (y j).1.1.sd)).run
    ((y j).1.1.open l).run = some (.ok ((r, (y j).1.1.sd), [])) ∧
    ((∃ st sg, o = some (.ok ((record, st, sg), []))) ∨ o = some (.error .Own) ∧ ¬ r.Signs C record)
/-- The sum of the pieces that a party dealt. -/
def Run.carried {ρ : Row} (s : Run ρ) : Common.Pair := ∑ V with dealer ρ (word V.1ᶜ) = s.k.i, s.k.draw.piece V
/-- With equal roots of pairs the masks cancel: the fraction is the sum of the dealt pieces modulo 2^10, and t the sum of their images
less the image of the fraction. The ranges fix how the record is read. -/
def Cancels : Prop := ∀ (C : Crypto) (ρ : Row) s m y sid desc coins, Passed (ρ := ρ) s m y sid desc coins →
  (∀ i < ρ.N, ∀ j < ρ.N, (y i).1.1.pairRoot j = (y j).1.1.pairRoot i) →
  ∀ j < ρ.N, ∀ r, (({ (y j).1.1 with listed := (range ρ.N).flatMap fun j => (y j).1.2 } : Run ρ).certify C
      ((range ρ.N).flatMap fun j => (y j).1.1.sd)).run = some (.ok r) → ∃ x : Record, r.1.1 = x.bytes ∧
    (x.rho = (y j).1.1.rho ∧ (x.steps.length = 2816 ∧ ∀ v ∈ x.steps, v < 2 ^ 10) ∧ x.t.length = 1536 ∧ ∀ v ∈ x.t, v < Common.q) ∧
    (∀ c < 2816, ((x.steps[c]! : ℕ) : ZMod 1024) = ((((range ρ.N).map fun j => (Run.coeffs (y j).1.1.carried)[c]!).sum : ℤ) : ZMod 1024)) ∧
    ∀ c, ((x.t[c.val]! : ℕ) : Fq) = ((range ρ.N).map fun j => Run.imageOf (y j).1.1.rho (y j).1.1.carried c).sum -
      Run.imageOf x.rho (fun c => (x.steps[c.val]! : ℕ), fun c => (x.steps[1280 + c.val]! : ℕ)) c

end Refine.Pingo
