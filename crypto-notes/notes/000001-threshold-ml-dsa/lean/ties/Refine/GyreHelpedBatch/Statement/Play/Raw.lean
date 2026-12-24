import Refine.GyreHelpedBatch.Statement.Play.Oracle
import Refine.GyreHelped.Statement.Hash
import Gyre.Standard.Statement
/-! # The game on the code under one random function of bytes

`Statement/Play/Hashed` takes a digest, a MAC and a stream of field elements at one input as three independent values. In `hash.rs`
they are three readings of one stream of bytes. Here the random function gives one block of bytes for each label and parts, and the
forger reads the bytes. The crate's calls get the three readings of a block (`read`), which are those of `hash.rs` on cSHAKE256
(`Real`), up to `2^30` values. As in `Hashed.game`, a stream gives zero after these. The bounds of `Hashed.Lifts` and
`Hashed.ToStandard` hold with no new term. The proof needs that the calls of this game read each label in one way and that the
sampler gives uniform values.

A block has `3 · 2^31` bytes. Under the seven labels of streams it is uniform among the blocks that hold `2^30` triples below `q`, and
under other labels it is uniform. A triple is refused with chance under `2^-10`, so a uniform block holds fewer with chance under
`2^(-2^31)` (arithmetic outside Lean). For each new input that the forger reads, `plain` draws a whole block and writes into it the
value that the function of `Hashed.game` has there. That is about `2^164` bits at `2^128` calls, and no claim counts them. All else
is as in `Statement/Play/Hashed`, and round 1 is the private call. -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play.Hashed.Raw
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage Point Inp Query Table chance liftCost Lifts look chain Names signers act UnforgeableRO
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
open Common.Regularity
open Gyre.Standard (forging Requests)
open scoped BigOperators ENNReal
variable {c : Scene}

/-! ## Blocks -/
section Blocks
variable {m n : ℕ}
/-- `n` triples of bytes. -/
abbrev Block (n : ℕ) := Fin (3 * n) → Fin 256
/-- The block as a stream, with zeros after its end. -/
def spread (f : Block n) (i : ℕ) : Fin 256 := if h : i < 3 * n then f ⟨i, h⟩ else 0
/-- The sampler finds `m` values in the block. -/
def Full (m : ℕ) (f : Block n) : Prop := m ≤ (Mldsa.accepted (spread f) n).length
/-- The number of 23 bits in triple `i`, and the count of triples below `q` before it. -/
def triple (x : ℕ → Fin 256) (i : ℕ) : ℕ := (x (3 * i)).val + 256 * (x (3 * i + 1)).val + 65536 * ((x (3 * i + 2)).val % 128)
def before (x : ℕ → Fin 256) (i : ℕ) : ℕ := Nat.count (triple x · < q) i
/-- The values `v` in the place of the first triples below `q`. The top bit of each triple and all other bytes stay. -/
def put (v : Fin m → Fq) (f : Block n) : Block n := fun j => let i := j.val / 3; let k := before (spread f) i
  if h : triple (spread f) i < q ∧ k < m then .ofNat 256 (((v ⟨k, h.2⟩).val + 2 ^ 23 * ((spread f (3 * i + 2)).val / 128)) / 256 ^ (j.val % 3))
  else f j
/-- The bytes `v` in the place of the first bytes. -/
def front (v : Fin m → Fin 256) (f : Block n) : Block n := fun j => if h : j.val < m then v ⟨j, h⟩ else f j
end Blocks

/-- The three readings of a block: its first 64 bytes, its first 32 bytes, and the values that the sampler keeps. -/
def readAt : (z : Point) → Block (2 ^ 31) → z.V
  | .dig _, f => fun i => spread f i
  | .mac _, f => fun i => spread f i
  | .val _, f => fun k => (Mldsa.accepted (spread f) (2 ^ 31)).getD k 0
/-- What the crate's calls read from the blocks `r`. -/
def read (r : Inp → Block (2 ^ 31)) : (z : Point) → z.V
  | .dig z => readAt (.dig z) (r z) | .mac z => readAt (.mac z) (r z) | .val z => readAt (.val z) (r z)
/-- A digest, a MAC or a list of values. -/
inductive Kind | dig | mac | val
/-- The way in which the calls of this game read a label. Labels that they do not use count as digests. -/
def kind (l : Bytes) : Kind :=
  if l ∈ ["deal", "hand-off", "pad", "draw", "lock", "coin", "degree"].map label then .val
  else if l ∈ ["echo", "mac"].map label then .mac else .dig
abbrev Kind.at : Kind → Inp → Point | .dig, z => .dig z | .mac, z => .mac z | .val, z => .val z
/-- The blocks for a kind of label. -/
abbrev Cell (k : Kind) := {f : Block (2 ^ 31) // k = .val → Full (2 ^ 30) f}
theorem full_zero {m n : ℕ} (h : m ≤ n) : Full m (0 : Block n) := by
  have e (i) : spread (0 : Block n) i = 0 := by unfold spread; split <;> rfl
  have z : Fips204.coeffFromThreeBytes 0 0 0 = some 0 := by decide +kernel
  simpa [Full, Mldsa.accepted, e, z] using h
instance (k : Kind) : Nonempty (Cell k) := ⟨⟨0, fun _ => full_zero (Nat.pow_le_pow_right (by decide) (by decide))⟩⟩
def Cell.law (k : Kind) : PMF (Cell k) := unif _
/-- The block with its reading of this kind replaced by `v`. -/
def mend {z : Inp} : (k : Kind) → (k.at z).V → Block (2 ^ 31) → Block (2 ^ 31)
  | .dig, v, f => front v f | .mac, v, f => front v f | .val, v, f => put v f

/-! ## The game -/
/-- What is drawn: a block for each label and parts, and a key for each run and pair of parties. -/
abbrev Seat (c : Scene) := Inp ⊕ Run c.p × ℕ × ℕ
abbrev Seat.V : Seat c → Type | .inl z => Cell (kind z.1) | .inr _ => Fin 32 → Fin 256
def Seat.law : (z : Seat c) → PMF z.V | .inl _ => Cell.law _ | .inr _ => unif _
instance (z : Seat c) : MeasurableSpace z.V := ⊤
/-- A request as in `Hashed.game`, or a call for the bytes at an input. -/
abbrev Query (c : Scene) := {a : Ask c // ∀ mv, a = .model mv → Keyed mv.1} ⊕ Inp
abbrev Query.Reply : Query c → Type | .inl a => a.1.Reply | .inr _ => Block (2 ^ 31)
abbrev Forger (c : Scene) := Prog (Query c) Query.Reply (Run c.p × Bytes × Bytes)
/-- One request, on the blocks `r`. -/
def host (key : Keys c) (r : Inp → Block (2 ^ 31)) (ω : Table c.p lock) :
    (x : Query c) → State c → Act c.p lock W.Q W.R (x.Reply × State c)
  | .inl a, st => Hashed.host key (read r) ω (.inl a) st
  | .inr z, st => pure (r z, st)
/-- **The game** under one draw, as `Hashed.game`. -/
def game (named : Keys c) (count n : ℕ) (B : Forger c) (ρ : (z : Seat c) → z.V) : W.Prog Prop := do
  let ω ← sample (tables c.p lock)
  let ((r, m, sig), st) ← aside Oracle.law (B.serve (host (keysOf named fun x y r => ρ (.inr (r, x, y))) (fun z => (ρ (.inl z)).1) ω)
    ⟨.empty, ⟨fun _ => none, fun _ _ => none⟩, 0, 0, [], [], False, False⟩)
  let pk := keyOf GyreHelped.expand ω st.record r
  pure (¬ st.void ∧ (st.failed ∨ (∃ pub, IsPublic pub (c.setting r (pk.1.1, pk.2)) ∧ ∃ u v : Slice U8, bytes u.val = m ∧ bytes v.val = sig ∧
      mldsa.verify.verify_internal .MlDsa65 pub.pk.deref u v = ok true) ∧ r ∈ st.record.born ∧ ¬ st.Signed r m ∧
    st.record.born.length ≤ count ∧ ∀ r' ∈ st.record.born, #(st.lanes r') ≤ n))
/-- The chance over the draw, as `Hashed.chance`. -/
def chance (run : ((z : Seat c) → z.V) → W.Prog Prop) : ℝ :=
  (⨅ (F : ((z : Seat c) → z.V) → ℝ≥0∞) (_ : Measurable F) (_ : ∀ ρ, W.env.law (run ρ) True ≤ F ρ),
    ∫⁻ ρ, F ρ ∂MeasureTheory.Measure.infinitePi fun z => (Seat.law z).toMeasure).toReal
/-- A call for bytes asks for the digest, MAC or values at that input, by its label, and for a private block. -/
def relay : (x : Query c) → Prog (Hashed.Query c ⊕ Inp) (Two Hashed.Query.Reply fun z => Cell (kind z.1)) x.Reply
  | .inl a => call (R := Two Hashed.Query.Reply fun z : Inp => Cell (kind z.1)) (.inl (.inl a))
  | .inr z => do
    let v ← call (R := Two Hashed.Query.Reply fun z : Inp => Cell (kind z.1)) (.inl (.inr ((kind z.1).at z)))
    (mend (kind z.1) v ·.1) <$> call (R := Two Hashed.Query.Reply fun z : Inp => Cell (kind z.1)) (.inr z)
/-- The forger of `Hashed.game`. It draws each private block when it first reads it. -/
def plain (B : Forger c) : Hashed.Forger c := aside (fun _ => Cell.law _) (B.via relay)
/-- The counts of `Hashed.Bounds`, where `Q` counts the calls for bytes. -/
structure Bounds (B : Forger c) (Q Qc Qb Rk E a : ℕ) : Prop where
  hash : B.Calls Sum.isRight Q
  coin : B.Calls (fun | .inl ⟨.model ⟨.coin _, _⟩, _⟩ => true | _ => false) Qc
  start : B.Calls (fun | .inl ⟨.start j .., _⟩ => decide (j ∈ c.p.first) | _ => false) Qb
  keygen : B.Calls (fun | .inl ⟨.model ⟨.keygen (.inl j) _, _⟩, _⟩ => decide (j ∈ c.p.first) | _ => false) Rk
  enrol : B.Calls (fun | .inl ⟨.enrol .., _⟩ => true | _ => false) E
  code : B.Calls (fun | .inl ⟨.model _, _⟩ | .inr _ => false | _ => true) a

/-! ## The claims -/
/-- The next `n` calls of the sampler on a stream give the first values of `f`. -/
def Upto : ℕ → gyre_helped_hash.hash.Stream → (ℕ → Fq) → Prop
  | 0, _, _ => True
  | n + 1, s, f => gyre_helped_hash.hash.uniform s ⦃ v s' => v.val = (f 0).val ∧ Upto n s' fun i => f (i + 1) ⦄
/-- **The calls of `hash.rs` give the three readings** of a block that is the start of the stream of cSHAKE256. For values, the block
must hold `2^30` of them, and the claim covers both the call for a list and the sampler on a stream. -/
def Real : Prop := Wide → ∀ (r : Inp → Block (2 ^ 31)) l p, Input l p →
  (∀ i, r (bytes l.val, parts p.val) i = stream (bytes l.val) (parts p.val) i) →
  let O := oraclesOf (read r)
  GyreHelped.real.hash_digest l p ⦃ v => bytes v.val = ofFn (O.digest (bytes l.val) (parts p.val)) ⦄ ∧
  GyreHelped.real.hash_short l p ⦃ v => bytes v.val = ofFn (O.short (bytes l.val) (parts p.val)) ⦄ ∧
  (Full (2 ^ 30) (r (bytes l.val, parts p.val)) → (∀ n : Usize, n.val ≤ 2 ^ 30 →
    GyreHelped.real.hash_values l p n ⦃ v => Holds v.val ((List.range n.val).map (O.values (bytes l.val) (parts p.val))) ⦄) ∧
    gyre_helped_hash.hash.stream l p ⦃ s => ∀ n ≤ 2 ^ 30, Upto n s (O.values (bytes l.val) (parts p.val)) ⦄)
/-- **The game on bytes reduces to the model's game**, at the cost and the counts of `Hashed.Lifts`. -/
def Lifts : Prop := Wide → ∀ (c : Scene) (named : Keys c) (B : Forger c) count n Q Qc Qb Rk E a, Bounds B Q Qc Qb Rk E a →
  chance (game named count n B) ≤ W.Pr (Engine.game H GyreHelped.expand slots count n (toModel named (plain B))) + liftCost c.runs Q a ∧
  Bounded (toModel named (plain B)) (Qc + 2 * Q + a) Q (Qb + E) Rk
/-- **The bound on bytes**, down to FIPS 204 as written (`Gyre.Standard.forging`, with `k` probes that find `t₀`). -/
def ToStandard : Prop := Wide → ∀ (c : Scene) (named : Keys c) (B : Forger c) (count n Q Qc Qb Rk E a k : ℕ) pre S,
  Bounds B Q Qc Qb Rk E a →
  let x := GyreHelped.expand
  let B₁ (g : ℕ) := Layer.toOnline H x c.T (Bare.toLayer H x lock c.Cs (Lazy.toBare H x slots g n (toModel named (plain B))))
  let B₂ (g : ℕ) := Online.toWrapped H x (B₁ g)
  chance (game named count n B) ≤ ∑ g ∈ range count, (forging Fips204.real Mldsa.used pre S k false (prep.toStock H x 1000 (B₂ g)) n +
      ∑ τ ∈ range n, (W.mlwe65 (Ladder.widenM widening (Online.lieTest H x true (B₁ g) τ)) -
        W.mlwe65 (Ladder.widenM widening (Online.lieTest H x false (B₁ g) τ)) +
        W.mlwe65 (Ladder.widenM widening (prep.test H x 1000 (B₂ g) τ))) +
      n * (𝔼 rho, min 1 (7 / 4 * fine (x rho))) + n / 2 ^ 299 + 2 * Q / q ^ 11) + luck c.p (Qc + 2 * Q + a) (Qb + E) Rk + liftCost c.runs Q a ∧
  ∀ g, Requests Fips204.real Mldsa.used pre S k (prep.toStock H x 1000 (B₂ g)) n
end Refine.GyreHelpedBatch.Play.Hashed.Raw
