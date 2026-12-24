import Refine.Pingo.Statement.Calls
import Pingo.Engine.Statement.Coin
import Pingo.Engine.Statement.Game
/-! # The engine computes the model's engine

The model Pingo.Engine is set on a field with a basis of bits, on the circuit for the coin, and on bytes for replies. Its
table of streams and its hash are read from cSHAKE256. Then the engine's messages, tests and output are the model's advance, send,
toward and shownCoins. No bound of the model is carried.

**Departures.**
* The setting has no corrupt party and reads no name, since the test of the name is a step of the pool. Statement.EngineOwn maps four
  of its functions to the setting of the design's game.
* There is a table for each signer and layout, and no claim joins them. A table also answers for groups without the signer, for
  the signer alone and at places that overlap, where no step reads it.
* One step takes the replies to rounds and to Verdict, and a refusal has a kind. The allocator never refuses.
* The coordinator's part and the builds for tests are outside. -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit coinCircuit blocks Setting)
open Engine.Setting (View last advance send toward shownCoins group pair)
open List (ofFn)

/-- The element with the bits of n: bit 32 c + a is the coefficient of z^c Z^a. -/
def valueOf {E : Type} [Field E] (z Z : E) (n : ℕ) : E := ∑ i ∈ Finset.range 256, (n.testBit i).toNat * z ^ (i / 32) * Z ^ (i % 32)
/-- A field of 2^256 elements with the two roots of the code, and the map that reads the coefficient of 1. -/
structure Tower where
  E : Type
  [field : Field E] [fin : Fintype E] [char : CharP E 2]
  (z Z : E)
  small : z ^ 8 = z ^ 4 + z ^ 3 + z + 1
  wide : Z ^ 32 = Z ^ 3 + z * Z + z ^ 2
  basis : Set.BijOn (valueOf z Z) (Set.Iio (2 ^ 256)) Set.univ
  bit : E →+ Bit
  low : ∀ n, bit (valueOf z Z n) = n
attribute [instance] Tower.field Tower.fin Tower.char
namespace Tower
variable (τ : Tower)
/-- The element of the small field with the bits of a byte. -/
def byte (n : ℕ) : τ.E := ∑ c ∈ Finset.range 8, (n.testBit c).toNat * τ.z ^ c
def get (b : Bytes) : τ.E := valueOf τ.z τ.Z (number b)
def put (x : τ.E) : Bytes := le 32 (Function.invFunOn (valueOf τ.z τ.Z) (Set.Iio (2 ^ 256)) x)
end Tower

/-- A signer, the field, and the points 1, 2 and so on of the small field. -/
structure Rig (Γ : Family) where
  (K : Signer Γ) (τ : Tower) (π : Places Γ.row.T τ.E)
  counts : ∀ j, π.x j = τ.byte (j + 1)
variable {Γ : Family}
namespace Rig
variable (R : Rig Γ)

abbrev circuit (Γ : Family) := coinCircuit Γ.row.active Γ.row.nE Γ.row.far
abbrev Att := Fin (2 ^ 16)
/-- The places of round r, the length of the batch for n attempts, and the bits of a message. -/
def sentIn (Γ : Family) (r : ℕ) : List (circuit Γ).P := (circuit Γ).order.filter fun p => (circuit Γ).round p = r
def batch (Γ : Family) (n : ℕ) : ℕ := (circuit Γ).products.length * n + 1
def shown (Γ : Family) (n i : ℕ) : ℕ := 2 * blocks (batch Γ n) i - 2
def width (Γ : Family) (n r : ℕ) : ℕ :=
  if r ≤ 25 then (sentIn Γ r).length * n else if r ≤ 25 + Engine.levels (batch Γ n) then 256 * shown Γ n (r - 25) else 256
/-- A message holds one bit for each place of its round and each attempt, or elements of 32 bytes. -/
def decode (n r : ℕ) (s : Bytes) : Engine.Message (circuit Γ).P Att R.τ.E :=
  (fun p a => ((number s).testBit ((sentIn Γ r).idxOf p * n + a)).toNat, fun k => R.τ.get ((s.drop (32 * k)).take 32))
def encode (n r : ℕ) (m : Engine.Message (circuit Γ).P Att R.τ.E) : Bytes :=
  if r ≤ 25 then putBits (.replicate (width Γ n r) 1) ((sentIn Γ r).flatMap fun p => (List.range n).map fun a => (m.1 p (.ofNat _ a)).val)
  else (List.range (width Γ n r / 256)).flatMap fun k => R.τ.put (Engine.entry m.2 k)

/-- The model's setting. Attempts are numbered through the pool. -/
@[reducible] def G : Setting where
  Party := Party Γ
  Att := Att
  Nonce := Salt
  Dg := Dig
  Name := Bytes
  Str := Bytes
  Pos := Fin (2 ^ 32)
  F := R.τ.E
  T := Γ.row.T
  f := Γ.row.f
  T' := Γ.row.active
  place := R.π
  node := R.τ.byte
  bit := R.τ.bit
  circ := circuit Γ
  corrupt := ∅
  parse _ := none
  read L r s := let n := L.atts.length
    if s.length = (width Γ n r + 7) / 8 ∧ number s < 2 ^ width Γ n r then some (R.decode n r s) else none
  spot L p a := .ofNat _ ((circuit Γ).order.idxOf p * L.atts.length + L.atts.idxOf a)
  first := 0
/-- The layout of the pool of K. -/
def Lays (L : R.G.Lay) : Prop := L.S = R.K.S ∧ L.atts.map (·.val) = List.range (R.K.blocks * R.K.size) ∧
  ∀ n ∈ L.atts, ∀ a, L.act n a = Γ.seat R.K.j (n / R.K.size) a

variable (L : R.G.Lay)
def ofGroup (l : String) (x : Bytes) (A : R.G.Group) : Flow := if h : ∃ U, group L U = A then R.K.ofSet l x h.choose else 0
def ofTwo (l : String) (x : Bytes) (A : R.G.Group) : Flow := if h : ∃ p, pair L R.K.j p = A then R.K.ofPair l x h.choose else 0
def fairAt : (circuit Γ).Fair → ℕ | .inl (t, .inl b) => 47 * t + b | .inl (t, .inr s) => 47 * t + 4 + s | .inr s => 94 + s
def maskedPlaces (Γ : Family) : List (circuit Γ).P := (circuit Γ).order.filter fun p => ¬ (circuit Γ).Open p
/-- The stream coin-draw holds a row of whole words for each fair bit and each masked place, and then 32 bytes for each element. -/
def drawn (f : Flow) : R.G.Draw :=
  let n := L.atts.length
  let row (i : ℕ) (a : Att) : Bit := (bitsOf f (64 * ((n + 63) / 64) * i + a)).toNat
  let elt (i m : ℕ) := R.τ.get (read f (8 * ((n + 63) / 64) * (94 + Γ.row.nE + (maskedPlaces Γ).length) +
    32 * (∑ k ∈ Finset.range i, shown Γ n (k + 1) + m)) 32)
  ⟨fun a i => row (fairAt i) a, fun a p => row (94 + Γ.row.nE + (maskedPlaces Γ).idxOf p) a, fun i m => elt i m, elt (Engine.levels (batch Γ n)) 0⟩
def table : R.G.Table where
  draw pid A := R.drawn L (R.ofGroup L "pingo/coin-draw" (ofFn pid) A)
  bits pid A a s l := bitsOf (R.ofGroup L "pingo/bit" (input (ofFn pid) [a / R.K.size]) A) (16 * (a % R.K.size * Γ.row.active + s) + l)
  blind g A v := R.τ.get (read (R.ofGroup L "pingo/coin-blind" (ofFn g) A) (32 * v) 32)
  pad r g A := R.decode L.atts.length r (read (R.ofTwo L "pingo/coin-pad" (two r ++ ofFn g) A) 0 ((width Γ L.atts.length r + 7) / 8))
  verdict g A v := R.τ.get (read (R.ofTwo L "pingo/coin-verdict" (ofFn g ++ two v) A) 0 32)
/-- The chain gives a digest and then coins of 32 bytes. -/
def chain : (z : R.G.Hash) → Setting.Hash.Ans R.G z
  | .name x => fix 64 x
  | .chain r g e => let f := stream cshake "pingo/coin-chain" [two r, ofFn g, e]
    (fix 64 (read f 0 64), fun p => R.τ.get (read f (64 + 32 * p.val) 32))

/-- What the model's signer sends on a view, as bytes. -/
def said (v : R.G.View) : Bytes := match send L R.K.j v (R.table L) with
  | .round m => R.encode L.atts.length (v.len + 1) m
  | .verdict m => ((List.finRange _).filter (· ≠ R.K.j)).flatMap fun w => R.τ.put (m w)
  | .stop => []
/-- Its step on a reply: the next view with its message, or at Verdict the masked coins and the digest. -/
def stepOn (v : R.G.View) (e : Bytes) : Except Abort (R.G.View × Bytes ⊕ List ℕ × Bytes) :=
  if v.len < last L then match sure (Common.fixed R.chain (advance Common.call L v e)) with
    | some v' => .ok (.inl (v', R.said L v'))
    | none => .error (if R.G.read L (v.len + 1) e = none then .Malformed else .Test)
  else if e.length ≠ 32 then .error .Malformed
  else if R.τ.get e = toward L v (R.table L) R.K.j R.K.j then .ok (.inr (L.atts.map (shownCoins v.seen · |>.val), ofFn v.now))
  else .error .Test
end Rig

/-- start gives the message of round 1, and step, on any bytes and with no panic, the model's refusal, next message or output. Holds
says which view an engine holds: start makes it true and step keeps it. A layout has at most 2^16 attempts. -/
def Engines : Prop := Words64 → ∀ (Γ : Family) (R : Rig Γ) (key : key.Key) (L : R.G.Lay), IsKey key R.K → R.Lays L →
  0 < R.K.blocks * R.K.size → ∃ Holds : engine.Engine → R.G.View → Prop,
    (∀ (pid : Digest) (ℓ : engine.Layout), ℓ.blocks.val = R.K.blocks → ℓ.attempts.val = R.K.size →
      engine.Engine.start key pid ℓ ⦃ e out => Holds e ⟨dig pid, []⟩ ∧ bytes out.val = R.said L ⟨dig pid, []⟩ ⦄) ∧
    ∀ e v, Holds e v → engine.Engine.at_verdict e = .ok (decide (last L ≤ v.len)) ∧ ∀ x : Slice U8,
      engine.Engine.step e key x ⦃ r => Res (fun
        | .Send e' out, .inl y => Holds e' y.1 ∧ bytes out.val = y.2
        | .Pass c, .inr y => nats c.masked.val = y.1 ∧ bytes c.digest.val = y.2
        | _, _ => False) r (R.stepOn L v (bytes x.val)) ⦄

/-- The step is that of the model's real engine on a live run. -/
def AsModel : Prop := ∀ (Γ : Family) (R : Rig Γ) L v e i ν (s : R.G.Real), s.hid = R.table L → s.runs i ν = .live L R.K.j v →
  let next (r : R.G.Run) := { s with runs := s.runs.set i ν r }
  (v.len < last L → Common.fixed R.chain (Setting.engine (.reply i ν e) s) = pure (match R.stepOn L v e with
    | .ok (.inl y) => (send L R.K.j y.1 (R.table L), next (.live L R.K.j y.1))
    | _ => (.stop, next .stopped))) ∧
  (last L ≤ v.len → e.length = 32 → Common.fixed R.chain (Setting.engine (.verdict i ν (R.τ.get e)) s) = pure ((),
    next (if (R.stepOn L v e).isOk then .passed v.pid (shownCoins v.seen, v.now) else .stopped)))

/-- Such a field exists, each key and layout has a rig, and the setting meets the model's premises on sizes and maps. -/
def Towers : Prop := Nonempty Tower ∧ ∀ (Γ : Family) (key : key.Key) (K : Signer Γ) (τ : Tower), IsKey key K →
  K.blocks * K.size ≤ 2 ^ 16 → ∃ (R : Rig Γ) (L : R.G.Lay), R.K = K ∧ R.τ = τ ∧ R.Lays L ∧ R.G.Ok

/-- The code's own engine meets the premises of Refines on the engine. It always ends, and its coins lie below 2^13. -/
def OwnEngine : Prop := Words64 → ∀ (Γ : Family) (key : key.Key) (K : Signer Γ), IsKey key K → ∃ start step verdict live,
  (∀ O : Outside, MeetsEngine key { O with start, step, verdict } live) ∧
  (∀ pid b s, (pid.length = 64 → 0 < b * s → b * s ≤ 2 ^ 16 → (start pid b s).isSome) ∧ ∀ y ∈ start pid b s, live y.1 (b * s)) ∧
  ∀ e n x, live e n → ∃ r ∈ step e x, match r with
    | .ok (.inl y) => live y.1 n
    | .ok (.inr c) => c.1.length = n ∧ (∀ d ∈ c.1, d < 2 ^ 13) ∧ c.2.length = 64
    | .error _ => True

end Refine.Pingo
