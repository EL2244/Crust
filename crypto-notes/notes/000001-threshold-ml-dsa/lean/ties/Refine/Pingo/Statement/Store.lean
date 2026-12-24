import Refine.Mldsa.Statement.Samplers
import Refine.Pingo.Statement.Shape
import Refine.Pingo.Statement.Calls
/-! # The record, the store and the key of a signer

Pieces and noises are read from streams of cSHAKE256 by Rime's sampler, and shares and rests are those of the model's dealer on a ramp.
No claim joins t, the fraction or the public key of a record to the pieces that a store holds. -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Coin (Row)
open Common (Pair)
open Mldsa (AllRed)
open List (ofFn)

/-- The sets of c among the listed parties, one bit for each party, in lexicographic order. -/
def lex : List ℕ → ℕ → List ℕ
  | _, 0 => [0]
  | [], _ + 1 => []
  | p :: l, c + 1 => (lex l c).map (2 ^ p + ·) ++ lex l (c + 1)
def holderSets (ρ : Row) : List ℕ := lex (List.range ρ.N) (Ramp.holders ρ)
def hashed (l : String) (x : Bytes) (n : ℕ) : Bytes := read (cshake l x) 0 n

/-- What a party stores: the names of the key, and a seed for each set of holders. -/
structure Keyed (ρ : Row) where
  (sid salt kid : Bytes) (i : Fin ρ.N) (seed : ℕ → Bytes)
namespace Keyed
variable {ρ : Row} (k : Keyed ρ)
def held : List ℕ := (holderSets ρ).filter (·.testBit k.i)
/-- The root of a group hashes the seeds that all its members hold. -/
def root (G : ℕ) : Bytes := hashed "pingo/key-root" (k.sid ++ le 8 G ++ ((holderSets ρ).filter fun H => H &&& G = G).flatMap k.seed) 64
def sigma (G : ℕ) : Bytes := hashed "pingo/key-sigma" (k.kid ++ le 8 G ++ k.root G) 32
def sample (v : ℕ × ℕ) (l : String) (set : ℕ) (root : Bytes) : Option Pair :=
  Rime.gaussianSample (v.1, 1) (v.2, 1) fun n => fix 136 (read (cshake l (k.salt ++ le 8 set ++ root)) (136 * n) 136)
def piece (V : Sets ρ.N (ρ.active - 1)) : Option Pair := k.sample (rampOf ρ).piece "pingo/key-piece" (word V.1) (k.root (word V.1ᶜ))
def noise (G : Sets ρ.N (rampOf ρ).s) : Option Pair := k.sample (rampOf ρ).noise "pingo/key-noise" (word G.1) (k.root (word G.1))
/-- No draw of the party fails. -/
def Good : Prop := (∀ V, k.i ∉ V.1 → (k.piece V).isSome) ∧ ∀ G, k.i ∈ G.1 → (k.noise G).isSome
/-- The model's draw, one for all parties with these seeds. A party reads only the pieces and noises that it holds. -/
def draw : (rampOf ρ).Draw ρ :=
  ⟨fun V => (k.piece V).getD 0, fun G => (k.noise G).getD 0 + ∑ V with Disjoint V.1 G.1, (k.piece V).getD 0⟩
def part (A : Finset (Fin ρ.N)) : Part := k.draw.part (Ramp.program ρ (scaleOf ρ)) k.i A
def Passes (A : Finset (Fin ρ.N)) : Prop := (checked ρ (k.draw.rest k.i A)).isOk
end Keyed
/-- The signer at place j of the set S. -/
def signerOf {Γ : Family} (k : Keyed Γ.row) (tr : Bytes) (S : Place Γ ↪ Party Γ) (j : Place Γ) : Signer Γ :=
  ⟨S, j, k.kid, tr, fun U => k.sigma (word (Seeds.group S U)), fun p => k.sigma (word {S j, S p}),
    fun n => if Γ.Active n j then let x := k.part ((Γ.actives n).map S); some (x.share, x.kappa) else none, 0, 0⟩

/-- The record of a key. steps is 2^10 times the fraction. -/
structure Record where
  (did sid lst salt rho : Bytes) (steps t : List ℕ)
def Record.bytes (x : Record) : Bytes :=
  x.did ++ x.sid ++ x.lst ++ x.salt ++ x.rho ++ putBits (.replicate 2816 10) x.steps ++ putBits (.replicate 1536 23) x.t
def image' : P (List ℕ) := do
  let t ← orElse .Malformed (getBits (.replicate 1536 23) (← take 4416))
  need (∀ v ∈ t, v < Common.q) .Malformed
  pure t
def record' : P Record := do
  let x : Record := ⟨← take 64, ← take 64, ← take 64, ← take 64, ← take 32,
    ← orElse .Malformed (getBits (.replicate 2816 10) (← take 3520)), ← image'⟩
  done
  pure x
def matrix (rho : Bytes) : Vector (Vector Fips204.Rq 5) 6 := Mldsa.matrixOf Fips204.ml65 Fips204.real Mldsa.used rho
def Record.high (x : Record) (c : ℕ) : ℤ × ℤ := Fips204.power2Round (x.t[c]! : ℕ)
def Record.pk (x : Record) : Bytes := Fips204.pkEncode Fips204.ml65 x.rho (.ofFn fun j => .ofFn fun i => (x.high (256 * j + i)).1)
/-- g is the group of the record x on the row ρ. -/
structure IsRecord (g : key.Group) (ρ : Row) (x : Record) : Prop where
  row : OnRow g.d ρ ∧ ramp.Ramp.new g.d.row = .ok (some g.ramp)
  names : bytes g.sid.val = x.sid ∧ bytes g.salt.val = x.salt ∧ bytes g.kid.val = hashed "pingo/key-id" x.bytes 64
  group : IsGroup g (matrix x.rho)
  key : bytes g.public.pk.val = x.pk ∧ bytes g.public.tr.val = Fips204.real.h x.pk 64 ∧
    g.public.t0.val.flatMap (ints ·.val) = (List.range 1536).map fun c => (x.high c).2
  fraction : g.fraction.length = 5 ∧ AllRed g.fraction.val 5 ∧ flat g.fraction.val = fun c => ((x.steps[c.val]! : ℕ) : Fq) * (1024 : Fq)⁻¹
  more : steer.Table.new g.public g.d.row.dev2 = .ok g.steering ∧ bytes g.public.rho.val = x.rho ∧
    (g.public.t1.val.flatMap (nats ·.val)).map Nat.cast = (List.range 1536).map fun c => (x.high c).1
  did : bytes g.did.val = x.did
/-- s holds the seeds of k for the group of x. -/
def IsStore (s : key.Store) (ρ : Row) (x : Record) (k : Keyed ρ) : Prop :=
  IsRecord s.group.val ρ x ∧ k.sid = x.sid ∧ k.salt = x.salt ∧ k.kid = bytes s.group.val.kid.val ∧ s.party.val = k.i ∧
  nats s.held.val = k.held ∧ bytes s.seeds.val = k.held.flatMap k.seed ∧ ∀ H ∈ k.held, (k.seed H).length = 32
/-- The table of the steering can be built. -/
def Tabulates : Prop := ∀ p dev (A : Vector (Vector Fips204.Rq 5) 6), Mldsa.IsMatrix p.a A → p.t0.length = 6 → (∀ v ∈ p.t0.val, ∀ y ∈ v.val, |y.val| ≤ 2 ^ 12) → 0 < dev.val → dev.val ≤ 50000 →
  ∃ t, steer.Table.new p dev = .ok t

/-- read takes any bytes, and gives the group of a record on the trusted description or a refusal. -/
def Records : Prop := Words64 → Tabulates → ∀ d ρ, OnRow d ρ → d.row ∈ params.ROWS.val → ∀ (did : Digest) (b : Slice U8), key.Group.read d.row did b ⦃ y =>
  match (record' (bytes b.val)).run with
  | some (.ok x) => if x.1.did = bytes did.val then ∃ g, y = .Ok g ∧ IsRecord g ρ x.1 else y = .Err .Refused
  | _ => y = .Err .Malformed ⦄

/-- With an allocator that never refuses, key refuses a list that is not a signer set with the party. Else it refuses if a draw fails or a rest
fails the key check, and else it gives a key that meets the premises on key and shape, with the parts of the model's dealer at this draw. -/
def Stores : Prop := Words64 → ∀ (Γ : Family) s x (k : Keyed Γ.row) (set : Slice Usize), Counts Γ.places → IsStore s Γ.row x k →
  ((¬ ∃ (S : Place Γ ↪o Party Γ) (j : Place Γ), nats set.val = ofFn (S · |>.val) ∧ S j = k.i) → key.Store.key s set = .ok (.Err .Refused)) ∧
  ∀ (S : Place Γ ↪o Party Γ) j, nats set.val = ofFn (S · |>.val) → S j = k.i → let A (n : ℕ) := (Γ.actives n).map S.toEmbedding
    key.Store.key s set ⦃ y => if k.Good ∧ ∀ n, Γ.Active n j → k.Passes (A n) then
      ∃ key, y = .Ok key ∧ key.group = s.group ∧ IsKey key (signerOf k (bytes s.group.val.public.tr.val) S.toEmbedding j) ∧
        ∀ (n : ℕ) t, key.turns.val[n]? = some (some t) →
          IsShape t.shape Γ.row (shapeOf Γ.row (Scores.scaledRest (scaleOf Γ.row) (k.part (A n))) (k.part (A n)).kappa)
      else y = .Err .Own ⦄

def Stored : Prop := Tabulates ∧ Records ∧ Stores

end Refine.Pingo
