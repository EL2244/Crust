import Refine.Serac.Statement.Keys
import Refine.NunatakCores.Statement.View
import MoulinCores.Statement.Vault
import Rust.Serac.Funs.View
/-! # What an attempt has shown, and the tests on it

Algorithm 7 of specs/serac.md, as far as signers and the coordinator compute alike. Coefficient j of polynomial i is place
256 i + j. The filter on challenges is the model's, and Windows shows that the window is. -/
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Aeneas.Std.WP Rust serac Refine.SeedEngine Classical
open serac.profile (Profile)
open Refine.NunatakCores (block atCore runs slotOf pairs byPlace)
open seed_engine (Abort)
open Common (Bytes)
open Common.Negacyclic (mul conj)
open Fips204 (R Rq ml65 real w1Encode toRq sampleInBall)
open Refine.Mldsa (vi rq centre1 norm1 AllUnder used ballLoop)
open _root_.MoulinCores (Chal Admitted)

/-- The constants under the profile p: the range of each place of a stage, and the places of each slot. -/
structure IsLimits (L : view.Limits) (p : Profile) : Prop where
  profile : L.profile = p
  window : L.window.val.map (fun x => (x.1.val, x.2.val)) = (List.range (block p.cores)).map fun l => (atCore p.cores l).block
  slots : L.slots.val.length = slots p
  slot : ∀ s (h : s < L.slots.val.length), pairs L.slots.val[s].1 = runs p.cores (block p.cores) s ∧
    ∀ l < 1536, bit L.slots.val[s].2.val l = decide (slotOf p.cores (block p.cores) (l % block p.cores) = s)
  without : L.without.val = 0

/-- At a party of the sealed form the constants name the key. -/
def NamesKey (L : view.Limits) (g : key.Group) : Prop := L.kid.map (bytes ·.val) = sealedKid g
/-- Signers seal the top and the stages of the second kind, and the bytes of the tags that end such a message. -/
def SealsAt (p : Profile) (step : ℕ) : Prop := p.sealed ∧ p.kind = .Second ∧ step ≤ stages p
def sealBytes (p : Profile) (step : ℕ) : ℕ := if SealsAt p step then 32 * (T p - 1) else 0

/-- Bytes of the top of a block in all stages, of the common part of the reply to a step, and of what signer j sends in it. After the last
stage this is the release of the second kind. -/
def topBytes (p : Profile) (x : Part) : ℕ := (4 * stages p * x.2.1 + 7) / 8
def replyBytes (p : Profile) (parts : List Part) (step : ℕ) : ℕ :=
  if step = 0 then (parts.map (topBytes p)).sum else (block p.cores * 23 + 7) / 8 + if step = stages p then 7 else 0
def sentBytes (p : Profile) (parts : List Part) (step j : ℕ) : ℕ := sealBytes p step +
  if step = 0 then ((parts.filter (·.2.2.testBit j)).map (topBytes p)).sum
  else if step ≤ stages p then (opened parts j * 23 + 7) / 8 + if step = stages p then 7 + (if p.kind = .First then 64 * f p else 0) else 0
  else 133 * (f p + 1) + 3680

/-- μ, J' and the blocks; the four digits of the reply to the top, digit by digit; w₁, the commitment hash with zeros up to 64 bytes, c and
the first half of c c*; the sums of the blocks; and D. -/
@[ext] structure Shown where
  mu : Bytes
  difference : List ℕ
  parts : List Part
  top : ℕ
  w1 : Vector R 6
  ct : Bytes
  c : Rq
  square : List ℤ
  low : List ℕ
  d : ℕ
def shown (v : view.View) : Shown := ⟨bytes v.mu.val, nats v.difference.val, v.parts.val.map part, wide v.top.val, vi v.w1.val 6,
  bytes v.c_tilde.val, rq v.c, ints v.square.val, nats v.low.val, v.d.val⟩
/-- The lengths and ranges that a view under the signers S keeps. -/
structure FitView (p : Profile) (S : ℕ) (v : view.View) : Prop where
  difference : v.difference.val.length = 1536
  parts : v.parts.val.map part = blocks p S
  top : v.top.val.length = 96
  w1 : AllUnder 16 v.w1.val 6
  c : Mldsa.Red v.c ∧ norm1 (centre1 (rq v.c)) ≤ 1 ∧ ∑ j : Fin 256, (centre1 (rq v.c))[j].natAbs ≤ 49
  low : v.low.val.length = 1536 ∧ Red v.low.val
  d : v.d.val < wideP
/-- The view at the start. -/
def opening (p : Profile) (S : ℕ) (difference : List ℕ) (mu : Bytes) : Shown :=
  ⟨mu, difference, blocks p S, 0, byPlace 6 0, List.replicate 64 0, .replicate 256 0, List.replicate 128 0, List.replicate 1536 0, 0⟩
/-- A challenge by its signed coefficients. -/
def chal (c : Rq) : Chal := fun i => (centre1 c)[i]

section
variable (p : Profile) (s : Shown)
/-- The bits of each block in the reply to the top, unless a fill bit is set. -/
def tops : List Part → Bytes → Option (List ℕ)
  | [], _ => some []
  | x :: rest, b => (unpackBits (4 * stages p * x.2.1) (b.take (topBytes p x))).bind fun n => (tops rest (b.drop (topBytes p x))).map (n :: ·)
/-- Bit i of the top lies in run number i / n of its block, for stages of n places: digit by digit, and within a digit stage by stage. -/
def topOf (parts : List Part) (bits : List ℕ) : ℕ := Nat.ofBits fun i : Fin 6144 =>
  let l := i.val % block p.cores
  let b := parts.findIdx fun x => l < x.1 + x.2.1
  bits[b]!.testBit (i.val / block p.cores * parts[b]!.2.1 + (l - parts[b]!.1))
/-- w₁ = W* + ⌊J' / 2^(r₂ - 4)⌋ modulo 16, the commitment hash, c and c c*. -/
def afterTop (top : ℕ) : Shown :=
  let w1 : Vector R 6 := byPlace 6 fun l =>
    ((s.difference[l]! / 2 ^ (kept p - 4) + ∑ e ∈ Finset.range 4, 2 ^ e * (top.testBit (1536 * e + l)).toNat) % 16 : ℕ)
  let ct := real.h (s.mu ++ w1Encode ml65 w1) 48
  let c := toRq (ballLoop real used 49 ct).1
  { s with top, w1, ct := ct ++ List.replicate 16 0, c, square := List.ofFn fun i : Fin 128 => mul (chal c) (conj (chal c)) (i.castLE (by omega)) }
/-- The sum at place l plus 16 ⌊(q - 1) / 2^r₂⌋ J', and the window there. -/
def lowPart (l : ℕ) : ℕ := (s.low[l]! + 16 * ((q - 1) / 2 ^ kept p) * s.difference[l]!) % q
def InWindow (l v : ℕ) : Prop := (atCore p.cores l).block.2 + 16 * 196 ≤ v ∧ v < q - (atCore p.cores l).block.1 - 16 * 196
/-- The common part of the reply to the top or to a stage: the new view, and whether the attempt goes on. -/
def take (step : ℕ) (reply : Bytes) : Except Abort (Shown × Bool) :=
  if stages p < step ∨ reply.length ≠ replyBytes p s.parts step then .error .Malformed
  else if step = 0 then (orElse .Malformed (tops p s.parts reply)).map fun bits =>
    let s' := afterTop p s (topOf p s.parts bits)
    (s', decide ((sampleInBall ml65 real used (s'.ct.take 48)).isSome ∧ Admitted (chal s'.c)))
  else orElse .Malformed do
    let n := block p.cores
    let sums ← unpackQ n (reply.take ((n * 23 + 7) / 8))
    let d ← if step = stages p then (unpackP 1 (reply.drop ((n * 23 + 7) / 8))).map (·[0]!) else some s.d
    let s' := { s with low := s.low.take ((step - 1) * n) ++ sums ++ s.low.drop (step * n), d }
    pure (s', decide (∀ l, (step - 1) * n ≤ l → l < step * n → InWindow p l (lowPart p s' l)))
end

/-- **The constants under a key.** All rules are in force. new names no key, and of names the key of a sealed group. -/
def OnLimits : Prop := Words64 →
  (∀ p, Row p → view.Limits.new p ⦃ L => IsLimits L p ∧ L.kid = none ⦄) ∧
  (∀ L g, sealed.Limits.of L g ⦃ L' => L' = { L with kid := L'.kid } ∧ NamesKey L' g ⦄) ∧ (∀ L rule, view.Limits.holds L rule ⦃ r => r = true ⦄) ∧
  ∀ L p S (parts : Slice (Usize × Usize × U32)), Row p → IsLimits L p → Chosen p S → parts.val.map part = blocks p S →
    (∀ x ∈ parts.val, view.Limits.top_bytes L x ⦃ r => r.val = topBytes p (part x) ⦄) ∧ ∀ step : Usize,
    view.Limits.reply_bytes L parts step ⦃ r => r.val = replyBytes p (blocks p S) step.val ⦄ ∧
    ∀ j : Usize, j.val < 32 → view.Limits.sent_bytes L parts step j ⦃ r => r.val = sentBytes p (blocks p S) step.val j.val ⦄

/-- **Views.** new takes any words, and take any step and any bytes. A refusal leaves the view as it was. The reading loses nothing. -/
def OnViews : Prop := Words64 → ∀ L p (S : U32), Row p → IsLimits L p → Chosen p S.val →
  (∀ (difference : Slice U32) (mu : Array U8 64#usize), difference.val.length = 1536 →
    view.View.new L difference mu S ⦃ v => FitView p S.val v ∧ shown v = opening p S.val (nats difference.val) (bytes mu.val) ⦄) ∧
  (∀ v, FitView p S.val v → ∀ (step : Usize) (reply : Slice U8), view.View.take v L step reply ⦃ r v' => FitView p S.val v' ∧
    match take p (shown v) step.val (bytes reply.val) with
    | .ok (s, b) => r = .Ok b ∧ shown v' = s
    | .error e => r = .Err e ∧ v' = v ⦄) ∧
  ∀ v v', FitView p S.val v → FitView p S.val v' → shown v = shown v' → v = v'

/-- **The window is the model's.** The ranges are not negative. Under a profile π of the model with these ranges and cells, and for J on its
grid, the low part is ψ' and the window is Inside. -/
def Windows : Prop := ∀ p, Row p → (∀ l, 0 ≤ (atCore p.cores l).block.1 ∧ 0 ≤ (atCore p.cores l).block.2) ∧
  ∀ (π : MoulinCores.Profile) (s : Shown) (J : Fin (6 * 256) → ℕ) (i : Fin (6 * 256)), π.r = p.cores.cell_bits.val →
    ((π.below i : ℤ), (π.above i : ℤ)) = (atCore p.cores i.val).block → J i = 2 ^ (π.r - kept p) * s.difference[i.val]! →
    (InWindow p i.val (lowPart p s i.val) ↔ π.Inside i ((s.low[i.val]! : ℕ) + 16 * π.moved J i))

end Refine.Serac
