import NistP.Cert.Inv.NeonDefs
/-! # Steps of the rule of period three with the counter in a byte, as word functions (x86-64: bzhi, cmp on bytes, cmov) -/
namespace NistP.Cert.Inv.Byte
open Isa
open NistP.Cert.Inv.Neon (B op mk bits chained nodes num)

def bzhi (a i : Atom) : B Atom := do op .and a (← op .sub (← op .shl (.c 1) (← bits i 0 8)) (.c 1))

/-- Step k on A, the index word, the halved word, the counter and its complement. -/
def step (k : Nat) (a i h y n : Atom) : B (List Atom) := do
  let t ← bzhi a i
  let n ← if k = 1 then pure n else op .xor y (num (-1))
  let y' ← if k = 2 then pure y else op .add y (num (-1))
  let g ← op (if k = 2 then .add else .sub) h t
  if k = 0 then let keep ← op (.borrow 8) i y; pure [← op .mux keep a h, g, ← op .mux keep y' n, n]
  else let swap ← op (.borrow 8) y i; pure [← op .mux swap h a, g, ← op .mux swap n y', n]

def next (k : Nat) : Fn := mk 4 fun x => do step k (x 0) (x 1) (← op .sar (x 1) (.c 1)) (x 2) (x 3)
def first (k : Nat) : Fn := mk 4 fun x => step k (x 0) (x 1) (x 2) (x 3) (.c 0)

/-- The byte y with the rest r, cut to a size of 64: the sign mask, the cut size and the new rest. -/
def cut (y r : Atom) : B (Atom × Atom × Atom) := do
  let y ← op (.sext 8) y (.c 0)
  let n ← op .sar y (.c 63)
  let z ← op .add r (← op .xor y n)
  let less ← op .xor (← op (.ovfSub 64) z (.c 64)) (← bits (← op .sub z (.c 64)) 63 1)
  let c ← op .mux less (.c 64) z
  pure (n, c, ← op .sub z c)

/-- After a batch of divsteps: the counter and the rest. -/
def clamp : Fn := mk 2 fun x => do let (n, c, r) ← cut (x 0) (x 1); pure [← op .xor c n, r]

/-- The last step of a batch together with the cut: A, G, the counter, the rest. -/
def last : Fn := mk 4 fun x => do
  let h ← op .sar (x 1) (.c 1)
  let swap ← op (.borrow 8) (x 2) (x 1)
  let (n, c, r) ← cut (x 2) (x 3)
  pure [← op .mux swap h (x 0), ← op .add (← bzhi (x 0) (x 1)) h, ← op .xor (← op .xor n (← op .sbb (.c 0) (.c 0) swap)) c, r]

/-- The function f, then t steps from number k on; functions 0 to 2 are next 0 to 2. -/
def steps (f k t : Nat) : Fn := ⟨4, chained 4 (f :: (List.range' k t).map (· % 3)) 4 (nodes 0 4), nodes (4 + 4 * t) 4⟩

end NistP.Cert.Inv.Byte
