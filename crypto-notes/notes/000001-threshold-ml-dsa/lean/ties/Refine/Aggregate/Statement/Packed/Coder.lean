
/-! # The range coder of the packed lists -/

namespace Refine.Aggregate.Packed.Dec
/-- n steps from place i on. -/
@[specialize] def iter {τ : Type} (f : Nat → τ → τ) : Nat → Nat → τ → τ
  | 0, _, t => t
  | n + 1, i, t => iter f n (i + 1) (f i t)
/-- The state of the range decoder. -/
structure Cd where
  body : Array Nat
  (pos code range : Nat)
  probs : Array Nat
def Cd.refill (s : Cd) : Cd :=
  if s.range < 2 ^ 24 then
    { s with pos := s.pos + 1, range := s.range * 256 % 2 ^ 32,
             code := s.code * 256 % 2 ^ 32 ||| s.body.getD s.pos 0 }
  else s
/-- One bit under the probability at place a, after the refill. -/
def Cd.pick (s : Cd) (a : Nat) : Nat × Cd :=
  let ⟨body, pos, code, range, probs⟩ := s
  let p := probs.getD a 0
  let bound := range / 2048 * p
  if code < bound then (0, ⟨body, pos, code, bound, probs.setIfInBounds a (p + (2048 - p) / 32)⟩)
  else (1, ⟨body, pos, code - bound, range - bound, probs.setIfInBounds a (p - p / 32)⟩)
def Cd.bit (s : Cd) (a : Nat) : Nat × Cd := s.refill.pick a
/-- One step of the walk down the tree of probabilities that starts at base. -/
def bitStep (base : Nat) (_ : Nat) (t : Nat × Cd) : Nat × Cd :=
  let ⟨m, s⟩ := t
  let r := s.bit (base + m)
  (2 * m + r.1, r.2)
def Cd.byte (s : Cd) (ch place : Nat) : Nat × Cd :=
  let r := iter (bitStep (256 * (3 * ch + min place 2))) 8 0 (1, s)
  ((r.1 - 256) % 256, r.2)
/-- A varint from byte k on, with n bytes left at most and the value x so far. -/
@[specialize] def varint {σ : Type} (byte : σ → Nat → Nat → Nat × σ) (ch : Nat) : Nat → Nat → Nat → σ → Nat × σ
  | 0, _, x, s => (x, s)
  | n + 1, k, x, s =>
    let r := byte s ch k
    let y := x ||| (r.1 % 128) * 2 ^ (7 * k) % 2 ^ 64
    if r.1 < 128 then (y, r.2) else varint byte ch n (k + 1) y r.2
/-- A number on channel ch. -/
def v (ch : Nat) (s : Cd) : Nat × Cd := varint Cd.byte ch 10 0 0 s
/-- A number with a sign on channel ch. -/
def z (ch : Nat) (s : Cd) : Int × Cd :=
  let r := v ch s
  (if r.1 % 2 = 0 then (r.1 / 2 : Nat) else -((r.1 / 2 : Nat) : Int) - 1, r.2)
/-- The state after the header of the coded form. -/
def coded (b : Array Nat) : Cd :=
  let r := varint (fun i _ _ => (b.getD i 0, i + 1)) 0 10 0 0 4
  let body := b.extract r.2 b.size
  ⟨body, 5, body.getD 1 0 * 2 ^ 24 ||| body.getD 2 0 * 2 ^ 16 ||| body.getD 3 0 * 2 ^ 8 ||| body.getD 4 0,
    2 ^ 32 - 1, Array.replicate 26112 1024⟩
/-- n items, each appended to the array. -/
@[specialize] def many {α : Type} (f : Cd → α × Cd) (n : Nat) (s : Cd) : Array α × Cd :=
  iter (fun _ t => let ⟨a, s⟩ := t; let r := f s; (a.push r.1, r.2)) n 0 (#[], s)
/-- A count on channel ch, then that many items. -/
@[specialize] def counted {α : Type} (ch : Nat) (f : Cd → α × Cd) (s : Cd) : Array α × Cd :=
  let r := v ch s
  many f r.1 r.2
end Refine.Aggregate.Packed.Dec
