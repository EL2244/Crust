import Refine.Stateless.Statement.Bodies
/-!
# The tables of the game and the streams of KMAC

The game on the code reads pieces, lasting keys and masks of tags from tables, with one uniform and independent entry for each
cell. The crate reads them from KMAC under a seed. These claims say why a random function in place of KMAC gives such tables: each
value is a reading of one stream, distinct cells have distinct inputs, no other purpose of a seed or a pair key in signing has such an input, and each
reading gives a uniform value on a stream whose start is uniform, up to 2^-319. The values are those of realOracles, which Bodies
ties to src/oracle.rs. That the list of other purposes is complete for signing, and that one cell has one input, is by reading.
Key generation's purposes are outside. No claim joins these claims to the game, so no term for KMAC as a PRF on the seeds enters its bound.
-/
noncomputable section
namespace Refine.Stateless
open Common Rust _root_.Stateless _root_.Stateless.Sessions Classical
open Fips204.Keccak (kmacXof256)
open Refine.Nunatak (Flow Rule nonceOfFlow)

/-- What names a value: a nonce piece, an attempt piece, a lasting key, or the mask of a tag. -/
inductive Source
  | nonce (l : Dig) (ν : Index) | attempt (l : Dig) (i : Item) | lasting (w : Party) | mask (l : Dig) (i : Item) (p : Poly) (w : Party)
/-- The input of KMAC, under the key's digest d and the version v of the key tags. -/
def Source.input (d : Bytes) (v : ℕ) : Source → Bytes
  | .nonce l ν => framed 1 (ascii "nonce") (d ++ .ofFn l ++ le 4 ν)
  | .attempt l i => framed 1 (ascii "attempt") (d ++ .ofFn l ++ le 4 i.1 ++ le 4 i.2)
  | .lasting w => framed v (ascii "tag-key") (d ++ le 4 w)
  | .mask l i p w => framed 1 (ascii "tag-mask") (d ++ .ofFn l ++ str8 (itemCode i p) ++ le 4 (place p) ++ le 4 w)
/-- The cell of the game's tables: the attempts of a nonce share the masks on ξ. -/
def Source.cell : Source → Source | .mask l i p w => .mask l (maskAt i p) p w | x => x
def Source.flow (k d : Bytes) (v : ℕ) (x : Source) : Flow := kmacXof256 k (x.input d v) (ascii "nunatak-stateless/prf")
/-- The readings of a lasting key and of a mask. -/
def lastingOfFlow (f : Flow) : (Poly → Fin 9 → Fin 256 → Fq) × (Poly → Fin 256 → Tag) :=
  (fun p r j => Rule.modq.kept f 0 (2816 * r + 256 * place p + j), fun p j r => Rule.modq.kept f 0 (25344 + 9 * (256 * place p + j) + r))
def maskOfFlow (f : Flow) : Tag := fun r => Rule.modq.kept f 0 r
/-- On a stream whose first L bytes are uniform, whatever follows, each event of the reading has at most its chance under a
uniform value, plus 2^-319. -/
def Even {β : Type} [Fintype β] [Nonempty β] (L : ℕ) (read : Flow → β) : Prop :=
  ∀ (rest : (Fin L → Fin 256) → Flow) (E : β → Prop),
    Env.closed.Pr ((fun x => E (read fun i => if h : i < L then x ⟨i, h⟩ else rest x i)) <$> sample (unif (Fin L → Fin 256))) ≤
      Env.closed.Pr (E <$> sample (unif β)) + 1 / 2 ^ 319

set_option synthInstance.maxSize 2048 in
/-- **The claims.** -/
structure Sources : Prop where
  reads : ∀ k d v l (i : Item) p (w : Party), realOracles.nonce k d (.ofFn l) i.1 = nonceOfFlow (Source.flow k d v (.nonce l i.1)) ∧
    realOracles.attempt k d (.ofFn l) i.1 i.2 = attemptOfFlow (Source.flow k d v (.attempt l i)) ∧
    realOracles.lasting k d v w = lastingOfFlow (Source.flow k d v (.lasting w)) ∧
    realOracles.mask k d (.ofFn l) (itemCode i p) (place p) w = maskOfFlow (Source.flow k d v (.mask l i p w))
  apart : ∀ d v (x y : Source), d.length = 64 → x.input d v = y.input d v → x.cell = y.cell
  others : ∀ d v (x : Source) y, ∀ p ∈ ["adder", "eta-mac", "proof-v1", "proof-v2", "proof-salt", "pad", "dealing"],
    x.input d v ≠ framed 1 (ascii p) y
  even : Even 17600 nonceOfFlow ∧ Even 25344 attemptOfFlow ∧ Even 609216 lastingOfFlow ∧ Even 1068 maskOfFlow

end Refine.Stateless
