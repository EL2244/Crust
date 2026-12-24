import Gyre.Prf.Bytes.Statement
/-! # A written code of points

Each point of a private oracle is written as bytes. A number goes in base 128, low digit first, and the top bit of a byte says that more follows. A list marks each
entry and its end, and a choice among constructors takes one byte. No string is the start of another, and each entry adds a few bytes. -/
noncomputable section
namespace Gyre.Prf.Words
open Common Classical Gyre.Keyed Gyre.Keyed.Typed Gyre.Keyed.Typed.Lifted
open Gyre.Engine (Setup Party)

class Writes (α : Type) where write : α → Bytes
export Writes (write)
/-- No written value is the start of another. -/
def Apart (α : Type) [Writes α] : Prop := ∀ (a b : α) (s t : Bytes), write a ++ s = write b ++ t → a = b
def number (n : ℕ) : Bytes := if n < 128 then [Fin.ofNat 256 n] else Fin.ofNat 256 (128 + n % 128) :: number (n / 128)
decreasing_by omega
variable {α β : Type} [Writes α] [Writes β] {n : ℕ} {p : Setup} {π : Primitives}
def entries : List α → Bytes | [] => [0] | a :: l => 1 :: (write a ++ entries l)
instance : Writes ℕ := ⟨number⟩
instance : Writes (Fin n) := ⟨fun i => number i⟩
instance : Writes (ZMod n) := ⟨fun i => number i.val⟩
instance : Writes Bool := ⟨fun b => [if b then 1 else 0]⟩
instance : Writes (α × β) := ⟨fun x => write x.1 ++ write x.2⟩
instance : Writes (α ⊕ β) := ⟨fun | .inl a => 0 :: write a | .inr b => 1 :: write b⟩
instance : Writes (Option α) := ⟨fun | none => [0] | some a => 1 :: write a⟩
instance : Writes (List α) := ⟨entries⟩
instance : Writes (Fin n → α) := ⟨fun v => write (List.ofFn v)⟩
instance : Writes (Finset (Fin n)) := ⟨fun s => write fun i => decide (i ∈ s)⟩
instance : Writes (Finset (Fin n × Fin n)) := ⟨fun s => write fun i j => decide ((i, j) ∈ s)⟩

/-! ## The points of the engine on ideal links -/
instance : Writes (Engine.Header p) := ⟨fun h => write (h.points, h.sigma, h.gamma, h.rows)⟩
instance : Writes (Engine.Event p) := ⟨fun
  | .dealt D h => 0 :: write (D, h) | .sums o => 1 :: write o | .coin r => 2 :: write r | .echoed => [3] | .shown o => 4 :: write o
  | .told => [5] | .message m => 6 :: write m⟩
instance : Writes (Engine.Name p) := ⟨fun x => write (x.members, x.view, x.rho, x.t)⟩
instance : Writes (Engine.Task p) := ⟨fun | .keygen => [0] | .sign a w B => 1 :: write (a, w, B)⟩
instance : Writes (Reshare.Committee p) := ⟨fun c => write (c.members, c.point, c.T, c.f)⟩
def history : Reshare.Name p → Bytes
  | .born c r M V rho t => 0 :: write (c, r, M, V, rho, t)
  | .moved old c r M V => 1 :: (history old ++ write (c, r, M, V))
instance : Writes (Reshare.Name p) := ⟨history⟩
instance : Writes (Reshare.Kind p) := ⟨fun | .keygen c => 0 :: write c | .sign a w B => 1 :: write (a, w, B) | .reshare a c => 2 :: write (a, c)⟩
instance : Writes (Reshare.Task p) := ⟨fun x => write (x.kind, x.rows)⟩

/-! ## The points of the typed party, given codes for keys and ciphertexts -/
variable [Writes π.kem.EK] [Writes π.kem.CT] [Writes π.sig.PK]
instance : Writes (Parcel π) := ⟨fun w => write (w.ct, w.c, w.kappa, w.item)⟩
instance : Writes (Typed.Head p) := ⟨fun h => write (h.digests, h.sums)⟩
instance : Writes Typed.Job := ⟨fun | .keygen => [0] | .sign a w B => 1 :: write (a, w, B)⟩
instance : Writes (Node p π) := ⟨fun
  | .link a b => 0 :: write (a, b) | .key a b => 1 :: write (a, b) | .name a b c => 2 :: write (a, b, c) | .task a b c => 3 :: write (a, b, c)
  | .matrix a => 4 :: write a | .objection a b => 5 :: write (a, b) | .hello a b c d => 6 :: write (a, b, c, d)
  | .list a b c => 7 :: write (a, b, c) | .head a b c => 8 :: write (a, b, c) | .gamma a b c => 9 :: write (a, b, c) | .parcel a => 10 :: write a
  | .statement a b c d => 11 :: write (a, b, c, d) | .group a b => 12 :: write (a, b) | .body a => 13 :: write a | .message a => 14 :: write a
  | .approval a b => 15 :: write (a, b) | .first a b c d => 16 :: write (a, b, c, d) | .next a b => 17 :: write (a, b)⟩
instance : Writes (Typed.In p π) := ⟨fun
  | .mask a b c d e f g => 0 :: write (a, b, c, d, e, f, g) | .kappa a b c d => 1 :: write (a, b, c, d) | .stream a b c d => 2 :: write (a, b, c, d)
  | .half a b c d => 3 :: write (a, b, c, d) | .tagKey a b c d => 4 :: write (a, b, c, d) | .tag a b c d e => 5 :: write (a, b, c, d, e)
  | .pad a b c d e f => 6 :: write (a, b, c, d, e, f) | .coin a => 7 :: write a | .hash a => 8 :: write a | .nonce a b c d => 9 :: write (a, b, c, d)⟩
instance : Writes (Late.In (kinds p π)) := ⟨fun
  | .hash a => 0 :: write (α := Node p π) a | .kappa a b c d => 1 :: write (α := Key × Digest × Party p × Party p) (a, b, c, d)
  | .challenge a => 2 :: write (α := Digest) a | .stream a b c d => 3 :: write (α := Key × Digest × Party p × Party p) (a, b, c, d)
  | .pad a b c d e f => 4 :: write (α := Option Key × Digest × Digest × (Fin (p.N + 1) × Fin (2 ^ 25)) × Party p × Party p) (a, b, c, d, e, f)⟩

/-! ## The points on bytes -/
instance : Writes Party.Label := ⟨fun l => number l.ctorIdx⟩
instance : Writes Party.Input := ⟨fun x => write x.1⟩
instance (κ : Party.Fixed) : Writes (Party.Bridge.prims κ).kem.EK := inferInstanceAs (Writes Bytes)
instance (κ : Party.Fixed) : Writes (Party.Bridge.prims κ).kem.CT := inferInstanceAs (Writes Bytes)
instance (κ : Party.Fixed) : Writes (Party.Bridge.prims κ).sig.PK := inferInstanceAs (Writes Bytes)
end Gyre.Prf.Words
