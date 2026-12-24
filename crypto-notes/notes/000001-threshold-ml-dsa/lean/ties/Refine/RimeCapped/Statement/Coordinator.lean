import Refine.RimeCapped.Statement.Keys
/-! # The coordinator of a session (section 9)

It holds no secret of the key, and no party relies on it. This file has its steps on bare strings, without the secret seed of a session, cues and echoes. The
search for offsets is written out in one form, since the
specification leaves it open. -/
noncomputable section
namespace Refine.RimeCapped
open Classical Finset Rust Fips204
variable (φ : Fns) (g : Group)

/-! ## The search for an offset -/
namespace Group
/-- The place of x inside its cell, in units of 2^-16 cells. -/
def phase (x : ℕ) : ℕ := (x * 65536 + G / 2) / G % 65536
/-- The score at a place, from phases. -/
def rough (base : List ℕ) (e p : ℕ) : ℕ := let ρ := g.ρ; let row := g.A[p / 256]!
  let x := (base[p]! % ρ.L * 65536 + ρ.L / 2) / ρ.L + phase (rot (intt row[1]) (e / 512) (p % 256)).val +
    phase (rot (intt row[0]) (e % 512) (p % 256)).val
  min ((((Int.bmod x 65536).natAbs + 32768 / ρ.L) * ρ.L / 65536 - ρ.d0) ^ 3) ρ.cap
/-- The bound of the screen after r rows. -/
def screen (r : ℕ) : ℕ := let ρ := g.ρ; let s (b : ℕ) := min ((min b (ρ.L - b) - ρ.d0) ^ 3) ρ.cap
  let one := ∑ b ∈ range ρ.L, s b; let two := ∑ b ∈ range ρ.L, s b ^ 2
  r * ρ.S0 / 6 + 5 * (256 * r * (6 - r) * (two * ρ.L - one ^ 2) / (6 * ρ.L ^ 2)).sqrt / 2 + 3 * ρ.cap
/-- The first offset of least score among those that pass the screen and (C4). -/
def steer (base : List ℕ) : Option ℕ := ((List.range 65536).filter fun e =>
  (∀ r ∈ Icc 1 6, ∑ p ∈ range (256 * r), g.rough base e p ≤ g.screen r) ∧ g.score base e ≤ g.ρ.S0).argmin (g.score base)
end Group

/-! ## Steps -/
inductive Stage | «open» | refine | ready | reveal | sign | ask | respond
/-- An attempt in play: its offset, its places, the sum S' and its challenge. -/
structure Attempt where (e : ℕ) (I S' : List ℕ) (challenge : Option Challenge)
/-- S holds the sums, and after Open the sums less the pads p. -/
structure Desk where
  (stage : Stage) (list : Bytes) (commits : List Bytes) (vw : Bytes) (S : List ℕ) (low high : Bytes)
  (attempts : ℕ → Option Attempt) (ctx msg : Bytes) (asked : ℕ)
namespace Desk
variable (t : Desk)
/-- The request to each party: its digest cm, then the body. -/
def requests (body : Bytes) : List Bytes := (List.range g.ρ.T).map fun l => part t.list (128 * l) 64 ++ body
def playing : List Bool := (List.range g.ρ.K).map (t.attempts · |>.isSome)
/-- The call comes in its turn with one reply for each party, and a reply that fails names its sender. -/
def takes (s : Stage) (v : List Bytes) (fine : Bytes → Prop) : Except Why Unit := do
  need (t.stage = s ∧ v.length = g.ρ.T) .refused; blame g.ρ.T fun l => fine v[l - 1]!
def start (v : List Bytes) : Except Why (Desk × List Bytes) := do
  let ρ := g.ρ; need (v.length = ρ.T) .refused
  blame ρ.T fun l => v[l - 1]!.length = 128 + ρ.K * ρ.lenA
  blame ρ.T fun l => (g.sums (v[l - 1]!.drop 128)).isSome
  let S := (List.range (1536 * ρ.K)).map fun p => (v.map fun b => ((g.sums (b.drop 128)).getD [])[p]!).sum % (16 * ρ.L)
  let list := v.flatMap (·.take 128); let sent := (List.range ρ.K).flatMap fun j => ρ.encA (part S (1536 * j) 1536)
  let t : Desk := ⟨.open, list, v, φ.H "view" [g.gid, list, sent], S, [], [], fun _ => none, [], [], 0⟩
  pure (t, t.requests g (list ++ sent))
def opened (v : List Bytes) : Except Why (Desk × List Bytes) := do
  t.takes g .open v (·.length = 48)
  let low := v.flatten; let S ← g.unpadded φ t.list low t.S
  let named (j : ℕ) : Option Attempt := do
    let base := part S (1536 * j) 1536; let e ← g.steer base
    pure ⟨e, ← g.places φ t.vw low j base e, List.replicate (6 * g.ρ.m) 0, none⟩
  let t := { t with stage := .refine, low := low, S := S, attempts := named }
  pure (t, t.requests g (low ++ bitsToBytes (t.playing g) ++ (List.range g.ρ.K).flatMap fun j => (named j).elim [] (le 2 ·.e)))
def refined (v : List Bytes) : Except Why Desk := do
  let ρ := g.ρ; let head := bitsLen ρ.K; let kept (b : Bytes) := takeBits ρ.K (b.take head)
  let values (b : Bytes) (j : ℕ) := ρ.decB (part b (head + ρ.lenB * (((kept b).getD []).take j).count true) ρ.lenB)
  t.takes g .refine v fun b => ∃ x ∈ kept b, b.length = head + ρ.lenB * x.count true ∧
    ∀ j < ρ.K, x[j]! → (t.attempts j).isSome ∧ (values b j).isSome
  pure { t with stage := .ready, attempts := fun j => if ∀ b ∈ v, ((kept b).getD [])[j]! then (t.attempts j).map fun x =>
    { x with S' := (List.range (6 * ρ.m)).map fun i => (v.map fun b => ((values b j).getD [])[i]!).sum % ρ.L'' } else none }
def reveal (ctx msg : Bytes) : Except Why (Desk × List Bytes) := do
  need (t.stage = .ready ∧ ctx.length ≤ 255) .refused
  pure ({ t with stage := .reveal, ctx := ctx, msg := msg }, t.requests g (bitsToBytes (t.playing g) ++
    (List.range g.ρ.K).flatMap (fun j => (t.attempts j).elim [] (g.ρ.encB ·.S')) ++ le 1 ctx.length ++ ctx ++ msg))
def revealed (v : List Bytes) : Except Why (Desk × List Bytes) := do
  t.takes g .reveal v (·.length = 48)
  let high := v.flatten; let pads ← g.highs φ t.list high
  let next (j : ℕ) : Option Attempt := do
    let x ← t.attempts j; pure ⟨x.e, x.I, [], some (← g.challenge φ (g.mu φ t.ctx t.msg) t.S pads j x.e x.I x.S')⟩
  pure ({ t with stage := .sign, high := high, attempts := next }, t.requests g high)
def flagged (v : List Bytes) : Except Why Desk := do
  t.takes g .sign v fun b => ∃ x ∈ takeBits g.ρ.K b, ∀ j < g.ρ.K, x[j]! → (t.attempts j).isSome
  pure { t with stage := .ask, attempts := fun j => if ∀ b ∈ v, ((takeBits g.ρ.K b).getD [])[j]! then t.attempts j else none }
def ask : Option (Desk × List Bytes) := if t.stage ≠ .ask then none else do
  let j ← (List.range g.ρ.K).find? fun j => ∃ x ∈ t.attempts j, ∃ y ∈ x.challenge, Passes y.c ∧ Admits g.ρ x.I y.c
  pure ({ t with stage := .respond, asked := j }, t.requests g (le 2 j))
/-- The response in a reply. -/
def response (b : Bytes) (p : ℕ) : ℤ := unpacked 19 (b.drop 1) p - 2 ^ 18
/-- Combine on the offset and the responses, if all of them fit and the signature verifies. -/
def combined (e : ℕ) (y : Challenge) (v : List Bytes) : Option Bytes := if ∃ b ∈ v, b.length ≠ 3041 then none else
  let monomial (e i : ℕ) : ℤ := if i = e % 256 then (if e < 256 then 1 else -1) else 0
  let u (p : ℕ) : ℤ := if p < 256 then monomial (e % 512) p else if p < 512 then monomial (e / 512) (p - 256) else 0
  (Mldsa.assembleOn ml65 g.A y.c g.pk y.ctilde (modq (polys 5 fun p => u p + (v.map (response · p)).sum)) (polys 6 y.w₁)).filter
    (φ.stock g.pk t.ctx t.msg)
/-- A z - c t of party l lies near its coarse point at each place. -/
def Near (l : ℕ) (c : R) (b : Bytes) : Prop := let ρ := g.ρ; let j := t.asked
  ∃ sent ∈ ρ.decA (part t.commits[l - 1]! (128 + ρ.lenA * j) ρ.lenA), ∃ low ∈ g.low φ l (part t.low (48 * (l - 1)) 48),
  ∃ high ∈ g.high φ l (part t.high (48 * (l - 1)) 48),
  let w := sub (g.A.times (response b)) (g.images[l - 1]!.map (ringProduct (toRq c)))
  ∀ p < 1536, let point := (nth sent p - nth low.2 (1536 * j + p) - ρ.L * high.2.1 (1536 * j + p)) % (16 * ρ.L) * ρ.dA
    |modpm (entries w p - point) q| ≤ ρ.hA * ρ.dA + 1 + 49 * 2 ^ (ρ.nb2 - 10)
def responded (v : List Bytes) : Except Why (Desk × Option Bytes) := do
  t.takes g .respond v fun b => (b.length = 3041 ∧ b.take 1 = [1]) ∨ b = [0]
  let sig ← match t.attempts t.asked with
    | some ⟨e, _, _, some y⟩ => do
      let sig := t.combined φ g e y v
      blame g.ρ.T fun l => sig = none → v[l - 1]!.length = 3041 → t.Near φ g l y.c v[l - 1]!
      pure sig
    | _ => pure none
  pure ({ t with stage := .ask, attempts := fun j => if j % g.ρ.ns = t.asked % g.ρ.ns then none else t.attempts j }, sig)
end Desk
end Refine.RimeCapped
