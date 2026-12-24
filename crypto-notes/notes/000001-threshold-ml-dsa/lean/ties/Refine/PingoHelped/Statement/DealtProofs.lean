import Refine.PingoHelped.Statement.DealtFields
/-! # Folding, rows, relation and link on dealt masks

Sections 7 and 8 of specs/glaze-helped-dealt.md. none stands for a stream that gives no further value. -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open AdjoinRoot (of)
open Glaze (Runs firstKept)
open Finset (range)
open _root_.Pingo.Relation (spin whole adjoint)
open dealt

/-! ## Fold and Point -/

structure Claim where (x y : List K) (z : K)
/-- The call of level n: the next digest and the coin. -/
def level (l : String) (n : ℕ) (h : Bytes) (lo hi : K) : Option (Bytes × K) :=
  let f := stream cshake l [le 1 (n + 1), h, putK lo, putK hi]; (drawK f 64).map fun c => (read f 0 64, c.1)
def folded (l : String) (μ : List Fp) : ℕ → ℕ → (ℕ → K) → (ℕ → K) → Bytes → Option (List K)
  | 0, _, X, _, _ => some [X 0]
  | r + 1, n, X, Y, h => do
    let m := 2 ^ r
    let lo := ∑ i ∈ range m, X i * Y i - kAt μ (6 * n)
    let hi := ∑ i ∈ range m, (2 * X (m + i) - X i) * (2 * Y (m + i) - Y i) - kAt μ (6 * n + 3)
    let t ← level l n h lo hi
    pure (lo :: hi :: (← folded l μ r (n + 1) (fun i => X i + t.2 * (X (m + i) - X i)) (fun i => Y i + t.2 * (Y (m + i) - Y i)) t.1))
def foldProve (l : String) (levels : ℕ) (c : Claim) (h : Bytes) (μ : List Fp) : Option (List K) :=
  folded l μ levels 0 (c.x.getD · 0) (c.y.getD · 0) h
def foldPoint (l : String) (levels : ℕ) (c : Claim) (h : Bytes) (sent : List K) (μ : List Fp) : Option K := do
  let s ← (List.range levels).foldlM (fun (s : Bytes × K × List K) n => do
    let t ← level l n s.1 sent[2 * n]! sent[2 * n + 1]!
    let (u, a, b) := (t.2, sent[2 * n]! + kAt μ (6 * n), sent[2 * n + 1]! + kAt μ (6 * n + 3))
    pure (t.1, ((u - 1) * (u - 2) * a + u * (u - 1) * b) * of _ (((p + 1) / 2 : ℕ) : Fp) - u * (u - 2) * (s.2.1 - a), s.2.2 ++ [u])) (h, c.z, [])
  let w (i : ℕ) : K := ∏ n ∈ range levels, if i.testBit (levels - 1 - n) then s.2.2[n]! else 1 - s.2.2[n]!
  let shown := sent[2 * levels]!
  let γ ← drawK (stream cshake l [le 1 (levels + 1), s.1, putK shown]) 0
  pure (γ.1 * (∑ i ∈ range c.x.length, w i * c.x[i]! - shown) + shown * ∑ i ∈ range c.y.length, w i * c.y[i]! - s.2.1)
/-- A claim from its places, the last value and Z, and the same less weighted gaps. -/
def Claim.on (places : List (Fp × K)) (last z : K) : Claim := ⟨places.map (of _ ·.1) ++ [last], places.map (·.2) ++ [0], z⟩
def Claim.less (c : Claim) (γ : List K) (g : List Fp) : Claim := { c with z := c.z - (List.zipWith (· * of _ ·) γ g).sum }
def bitPlaces (γ : List K) (e : List Fp) : List (Fp × K) := List.zipWith (fun u v => (v, u * of _ v)) γ e

/-! ## Rows -/

structure Scale where (b0 : ℤ) (bits : ℕ)
def rowOf (f : Flow) (n : ℕ) : Dr (List ℤ) := (List.range n).mapM fun _ =>
  (firstKept 1 (fun b => if number b < 255 then some (((number b % 5 : ℕ) : ℤ) - 2) else none) f : Dr ℤ)
def dot {R : Type} [Ring R] (r : List ℤ) (x : List R) : R := (List.zipWith (fun (a : ℤ) b => (a : R) * b) r x).sum
def maskOf (s : Scale) (d : Flow) : Dr ℤ :=
  firstKept 4 (fun b => let y : ℤ := (number b % 2 ^ s.bits : ℕ); if y ≤ 48 * s.b0 then some (y - 24 * s.b0) else none) d
/-- The sums, row by row up to the first that is too long. -/
def sumsOf (s : Scale) (f : Flow) (x y : List ℤ) : Dr (Option (List ℤ)) := y.foldlM (fun a v => match a with
  | none => pure none
  | some z => do let w := v + dot (← rowOf f x.length) x; pure (if |w| ≤ 23 * s.b0 then some (z ++ [w]) else none)) (some [])
/-- Rows: the masked row masks, the packed sums and h_0, or nothing after the last try. -/
def rowsOf (s : Scale) (l : String) (parts : List Bytes) (x : List ℤ) (zero : List Fp) (d : Flow) : ℕ → Dr (Option (Bytes × Bytes × Bytes))
  | 0 => pure none
  | n + 1 => do
    let y ← (List.range 96).mapM fun _ => maskOf s d
    let masked := (List.range 96).flatMap fun t => putFp ((y.map Int.cast)[t]! - zero[t]!)
    let f := stream cshake l (parts ++ [masked])
    match (← StateT.lift (sumsOf s f x y 64)).1 with
    | some z => pure (some (masked, putBits (.replicate 96 s.bits) (z.map fun v => (v + 23 * s.b0).toNat), read f 0 64))
    | none => rowsOf s l parts x zero d n
/-- For a checker: h_0 and its points of y + R x - z. -/
def gaps (l : String) (parts : List Bytes) (masked : Bytes) (x y : List Fp) (z : List ℤ) : Option (Bytes × List Fp) :=
  let f := stream cshake l (parts ++ [masked])
  ((List.range 96).mapM (fun t => do let v : ℤ := z[t]!; pure (y[t]! + dot (← rowOf f x.length) x - v) : ℕ → Dr Fp) 64).map fun r => (read f 0 64, r.1)
def weights (l : String) (h sums : Bytes) (n : ℕ) : Option (Bytes × List K) := let f := stream cshake l [h, sums]
  ((List.range n).mapM (fun _ => drawK f) 64).map fun r => (read f 0 64, r.1)

/-! ## Bodies -/

structure Body where (bytes : Bytes) (masked : List Fp) (sums : List ℤ) (folding : List K)
def residues (n : ℕ) : P (List Fp) := do orElse .Malformed (getAll n (← take (10 * n)))
/-- Reads a whole body after a head of some bytes: lengths, residues below p and sums of at most 23 b0. -/
def body (s : Scale) (head entries folds : ℕ) : P Body := do
  let all ← get
  let _ ← take head
  let masked ← residues entries
  let sums ← take (12 * s.bits)
  let v ← residues (3 * folds)
  done
  let z ← orElse .Malformed (getBits (.replicate 96 s.bits) sums)
  need (∀ x ∈ z, (x : ℤ) ≤ 46 * s.b0) .Test
  pure ⟨all, masked, z.map fun x : ℕ => (x : ℤ) - 23 * s.b0, (List.range folds).map fun i => kAt v (3 * i)⟩

/-! ## The relation -/

structure Numbers where (b half theta : ℤ)
structure Public where (nm : Bytes) (c : Fin 256 → ℤ) (rot : Fin 257 → Fin 257 → ℤ) (shifts : Fin 2 → ℕ) (sent chi : ℕ)
structure Secret where (a : Fin 257 → ℤ) (u : Fin 2 → ℕ) (shell : ℕ) (radius : ℤ) (κ : Fin 128 → ℤ) (score : ℤ) (mask twins : ℕ)
def proofScale : Scale := ⟨2 ^ 24, 30⟩
def proofBody : P Body := body proofScale 0 405 19
/-- The limit of limb t in shell l. -/
def limit (t : Fin 2) (l : ℕ) : ℤ := if l ≤ 12 then (if t = 0 then Scores.start l / 2 ^ 15 else 2 ^ 17) else if t = 0 then 2 else [2 ^ 16, 2 ^ 10, 2][l - 13]!
def centre (i : ℕ) : ℤ := if i ∈ [257, 258, 259, 262] then 2 ^ 16 else if i = 263 then 2 ^ 18 else 0
variable (n : Numbers) (A : Public)
/-- Table 4 and Z of specs/glaze-helped-dealt.md, without the rows. -/
def claimOf (γ : List K) (x κ tw : List Fp) (last : K) : Claim :=
  let s (g : K) (v : Fp) : K := g * of _ v
  let kc := spin A.c (whole fun t => κ[t.val]!)
  let k (i : Fin 257) : Fp := if h : i.val < 256 then kc ⟨i, h⟩ else x[260]!
  let f := spin (adjoint A.c) kc
  let e (l : ℕ) : Fp := if l = 0 then 1 - ∑ j ∈ range 15, x[293 + j]! else x[292 + l]!
  let bits := bitPlaces (γ.drop 10) ((List.range 16).map e ++ [x[291]!, x[292]!, x[308]!])
  let most (M : ℕ → ℤ) : Fp := ∑ l ∈ range 16, e l * M l
  let r (t : Fin 2) : Fp := x[257 + t.val]! + A.shifts t - 2 ^ 17 * x[291 + t.val]!
  let η : Fp := 2 ^ 25 * (A.sent + ∑ l ∈ range 13, 2 ^ l * (if A.chi.testBit l then 1 - tw[l]! else tw[l]!) - 2 ^ 13 * x[308]! - 2 ^ 12) + n.half
  let pads := 4 * (γ[4]! + γ[5]!)
  .on ((List.ofFn fun i : Fin 257 => (x[i.val]!, s (4 * γ[0]!) x[i.val]! + s γ[6]! (∑ j, k j * A.rot j i))) ++
    (List.ofFn fun t : Fin 128 => (κ[t.val]!, s pads ((if t = 0 then 1 else 2) * f (t.castLE (by omega))))) ++ [(x[260]!, s pads x[260]!)] ++
    ((List.range 27).map fun i => let g := i / 3
      (x[264 + i]!, s ((if g = 0 ∨ g = 4 then 1 else -1) * γ[if g < 6 then g else g + 1]!) x[264 + i]!)) ++ bits ++
    (List.ofFn fun t : Fin 2 => (r t, s γ[1 + t.val]! (4 * (most (limit t · - 1) - r t)))) ++
    [(x[259]!, s γ[3]! (4 * (most (Scores.ends ·) - x[259]!)) + s (γ[9]! - γ[8]!) (4 * x[261]!)), (x[262]!, s γ[7]! (4 * (2 ^ 17 - 1 - x[262]!)))])
    last (s γ[0]! (4 * 8200 ^ 2 + 1) - γ[1]! - γ[2]! - γ[3]! - γ[7]! + s γ[4]! (4 * n.b ^ 2 + 1) + s γ[5]! (4 * n.b ^ 2 - 8 * x[260]! - 1) +
      s γ[6]! (2 ^ 36 * x[261]! + 2 ^ 19 * x[262]! + x[263]! - 2 ^ 35) + s γ[8]! (4 * η - 4 * n.theta - 1) - s γ[9]! (4 * η + 4 * n.theta + 1) +
      (bits.map (·.2)).sum)
def opening (masked : Bytes) : List Bytes := [A.nm, two A.sent, two A.chi, masked]
/-- A checker's point of the check value, from its points of the masks, of kappa and of the twins. -/
def pointOf (y : Body) (μ κ tw : List Fp) : Option K := do
  let x := List.zipWith (· + ·) y.masked μ
  let g ← gaps "pingo/dealt-rows" (opening A (y.bytes.take 3090)) ((y.bytes.drop 3090).take 960)
    ((List.range 291).map fun i => x[i]! - centre i) (x.drop 309) y.sums
  let w ← weights "pingo/dealt-sums" g.1 ((y.bytes.drop 4050).take 360) 125
  foldPoint "pingo/dealt-fold" 9 ((claimOf n A w.2 x κ tw (kAt μ 459)).less (w.2.drop 29) g.2) w.1 y.folding (μ.drop 405)
/-- A sum of gaps in B under weights in L. -/
def weighed (f : Flow) (g : List B) : Dr L := g.foldlM (fun a v => do pure (a + (← drawL f) * of _ v)) 0
def smallOf (chi : ℕ) (mask tw : List ℕ) (f : Flow) : Dr L :=
  weighed f ((List.range 13).map fun l => ofB mask[l]! + ofB tw[l]! + if chi.testBit l then 1 else 0)
/-- Entries, in the order of Table 3 of specs/glaze-helped-dealt.md, if test (E) holds. -/
def entriesOf (w : Secret) : Option (List ℤ) :=
  let kc := spin A.c (whole w.κ)
  let room := n.b ^ 2 - ∑ i, kc i ^ 2
  let pad : ℤ := Nat.sqrt room.toNat
  let y := ∑ i : Fin 257, (if h : i.val < 256 then kc ⟨i, h⟩ else pad) * ∑ j, A.rot i j * w.a j + 2 ^ 35
  let (ψ, high) := (y / 2 ^ 36, y / 2 ^ 19 % 2 ^ 17)
  let η := 2 ^ 25 * w.score + n.half + w.radius * ψ
  let carry : ℤ := A.sent + w.mask - w.score - 2 ^ 12
  let r (t : Fin 2) : ℤ := (w.u t + A.shifts t) % 2 ^ 17
  let ranges : List (ℤ × ℕ × ℕ) := [(8200 ^ 2 - ∑ i, w.a i ^ 2, 20, 32), (r 0 * (limit 0 w.shell - 1 - r 0), 34, 51),
    (r 1 * (limit 1 w.shell - 1 - r 1), 34, 51), (w.radius * (Scores.ends w.shell - w.radius), 34, 34), (room - pad ^ 2, 24, 43),
    (2 * pad - (room - pad ^ 2), 24, 43), (high * (2 ^ 17 - 1 - high), 34, 51), (n.theta - η, 30, 71), (n.theta + η, 30, 71)]
  let roots (g : ℤ × ℕ × ℕ) := Squares.scan (4 * g.1 + 1) g.2.1 g.2.2
  if 0 ≤ room ∧ (carry = 0 ∨ carry = 2 ^ 13) ∧ w.mask ^^^ w.twins = A.chi ∧ w.shell < 16 ∧
    ∀ g ∈ ranges, 0 ≤ g.1 ∧ g.1 < 2 ^ (g.2.1 - 2) ∧ ∑ i, roots g i ^ 2 = 4 * g.1 + 1 then
    some (List.ofFn w.a ++ [(w.u 0 : ℤ), w.u 1, w.radius, pad, ψ, high, y % 2 ^ 19] ++ ranges.flatMap (List.ofFn <| roots ·) ++
      (List.ofFn fun t => ((w.u t + A.shifts t) / 2 ^ 17 : ℕ)).map Nat.cast ++ ((List.range 15).map fun l => if l + 1 = w.shell then 1 else 0) ++ [carry / 2 ^ 13])
  else none
def bitsOf (x count : ℕ) : List Fp := (List.range count).map fun l => if x.testBit l then 1 else 0
def masking (x zero : List Fp) : Bytes := (List.zipWith (· - ·) x zero).flatMap putFp
/-- The body of a proof, under the values zero of the masks at 0. -/
def proveOf (w : Secret) (zero : List Fp) (d : Flow) : Dr (Except Abort Bytes) := do
  let some v := entriesOf n A w | pure (.error .Own)
  let masked := masking (v.map Int.cast) zero
  let some r ← rowsOf proofScale "pingo/dealt-rows" (opening A masked) ((List.range 291).map fun i => v[i]! - centre i) (zero.drop 309) d (2 ^ 13)
    | pure (.error .Own)
  let γ ← StateT.lift (weights "pingo/dealt-sums" r.2.2 r.2.1 125)
  let y ← StateT.lift (foldProve "pingo/dealt-fold" 9 (claimOf n A γ.2 (v.map Int.cast) (List.ofFn fun t => w.κ t) (bitsOf w.twins 13) (kAt zero 459))
    γ.1 (zero.drop 405))
  pure (.ok (masked ++ r.1 ++ r.2.1 ++ y.flatMap putK))

/-! ## The link, for m twins of blocks -/

structure Link where (tr : Bytes) (party : ℕ) (root pool : Bytes)
def linkScale : Scale := ⟨1100000, 26⟩
def width (m : ℕ) : ℕ := Nat.clog 2 (m + 2) - 1
def tested (m : ℕ) : ℕ := m + 160 + 160 * width m
def levels (m : ℕ) : ℕ := Nat.clog 2 (tested m + 1)
def entries (m : ℕ) : ℕ := 160 * width m + 96
def sharings (m : ℕ) : ℕ := entries m + 3 * (2 * levels m + 1)
def linkBody (m : ℕ) : P Body := body linkScale 20 (entries m) (2 * levels m + 1)
/-- The twins that test t reads. -/
def picked (tr : Bytes) (party m t : ℕ) : Finset ℕ :=
  {s ∈ range m | (number (read (stream cshake "pingo/dealt-tests" [tr, two party]) (t * ((m + 7) / 8)) ((m + 7) / 8))).testBit s}
def parity (y : Body) (t : ℕ) : Bool := (number (y.bytes.take 20)).testBit t
variable (S : Link) (m : ℕ)
def linkOpening (parities halves : Bytes) : List Bytes := [S.tr, two S.party, S.root, S.pool, parities, halves]
def linkClaim (γ : List K) (tw halves : List Fp) (last : K) : Claim := let b := bitPlaces γ (tw ++ halves); .on b last (b.map (·.2)).sum
def linkPoint (y : Body) (μ κ tw : List Fp) : Option K := do
  let (x, h) := (List.zipWith (· + ·) y.masked μ, 160 * width m)
  let g ← gaps "pingo/dealt-link-rows" (linkOpening S (y.bytes.take 20) ((y.bytes.drop 20).take (10 * h))) ((y.bytes.drop (20 + 10 * h)).take 960)
    κ (x.drop h) y.sums
  let w ← weights "pingo/dealt-link-sums" g.1 ((y.bytes.drop (20 + 10 * entries m)).take 312) (tested m + 256)
  let odd := (List.range 160).map fun t => tw[m + t]! + ∑ s ∈ picked S.tr S.party m t, tw[s]! - (if parity y t then 1 else 0) -
    ∑ u ∈ range (width m), 2 ^ (u + 1) * x[t * width m + u]!
  foldPoint "pingo/dealt-link-fold" (levels m) (((linkClaim w.2 tw (x.take h) (kAt μ (sharings m - 3))).less (w.2.drop (tested m)) odd).less
    (w.2.drop (tested m + 160)) g.2) w.1 y.folding (μ.drop (entries m))
def linkSmall (tr : Bytes) (party m : ℕ) (y : Body) (tw : List ℕ) (f : Flow) : Dr L := weighed f ((List.range 160).map fun t =>
  ofB tw[m + t]! + ∑ s ∈ picked tr party m t, ofB tw[s]! + if parity y t then 1 else 0)
/-- The body of a link, for the bits b and then nu. -/
def linkProve (κ : Fin 128 → ℤ) (bits : List ℕ) (zero : List Fp) (d : Flow) : Dr (Except Abort Bytes) := do
  let sum (t : ℕ) := bits[m + t]! + ∑ s ∈ picked S.tr S.party m t, bits[s]!
  let parities := putBits (.replicate 160 1) ((List.range 160).map (sum · % 2))
  let halves := (List.range 160).flatMap fun t => bitsOf (sum t / 2) (width m)
  let masked := masking halves zero
  let some r ← rowsOf linkScale "pingo/dealt-link-rows" (linkOpening S parities masked) (List.ofFn κ) (zero.drop (160 * width m)) d (2 ^ 13)
    | pure (.error .Own)
  let γ ← StateT.lift (weights "pingo/dealt-link-sums" r.2.2 r.2.1 (tested m + 256))
  let y ← StateT.lift (foldProve "pingo/dealt-link-fold" (levels m) (linkClaim γ.2 (bits.map Nat.cast) halves (kAt zero (sharings m - 3)))
    γ.1 (zero.drop (entries m)))
  pure (.ok (parities ++ masked ++ r.1 ++ r.2.1 ++ y.flatMap putK))

/-! ## The code holds these values -/

def IsClaim (c : fold.Claim) (y : Claim) : Prop := AreK c.x.val y.x ∧ AreK c.y.val y.y ∧ IsK c.z y.z
def IsBody (b : relation.Body) (y : Body) : Prop := bytes b.bytes.val = y.bytes ∧ AreFp b.masked.val y.masked ∧ ints b.sums.val = y.sums ∧
  AreK b.folding.val y.folding ∧ (proofBody y.bytes).run = some (.ok (y, []))
def IsLinkBody (b : link.Body) (y : Body) : Prop := b.m.val = m ∧ bytes b.bytes.val = y.bytes ∧ AreFp b.masked.val y.masked ∧
  ints b.sums.val = y.sums ∧ AreK b.folding.val y.folding ∧ (linkBody m y.bytes).run = some (.ok (y, []))
def IsNumbers (x : relation.Numbers) : Prop := x.b.val = n.b ∧ x.half.val = n.half ∧ x.theta.val = n.theta ∧
  0 ≤ n.b ∧ n.b < 2 ^ 20 ∧ |n.half| < 2 ^ 30 ∧ |n.theta| < 2 ^ 30
def IsPublic (x : relation.Statement) : Prop := bytes x.«name».val = A.nm ∧ Short x.«name» ∧ IntsAre x.c.val A.c ∧ (∀ i, |A.c i| ≤ 1) ∧
  ints x.rotation.val = (List.ofFn fun i => List.ofFn (A.rot i)).flatten ∧ (∀ i j, |A.rot i j| < 2 ^ 25) ∧
  nats x.shifts.val = List.ofFn A.shifts ∧ (∀ t, A.shifts t < 2 ^ 17) ∧ x.sent.val = A.sent ∧ x.chi.val = A.chi
def IsSecret (x : relation.Witness) (w : Secret) : Prop := IntsAre x.a.val w.a ∧ nats x.u.val = List.ofFn w.u ∧ x.shell.val = w.shell ∧
  x.radius.val = w.radius ∧ IntsAre x.kappa.val w.κ ∧ x.score.val = w.score ∧ x.mask.val = w.mask ∧ x.twins.val = w.twins ∧
  (∀ i, |w.a i| < 2 ^ 20) ∧ (∀ t, w.u t < 2 ^ 17) ∧ w.shell < 2 ^ 32 ∧ |w.radius| < 2 ^ 20 ∧ (∀ t, |w.κ t| < 2 ^ 20) ∧ |w.score| < 2 ^ 40
def IsLink (x : link.Statement) : Prop := bytes x.tr.val = S.tr ∧ x.party.val = S.party ∧ bytes x.root.val = S.root ∧ bytes x.pool.val = S.pool ∧ Short x.pool
/-- A prover gave the body or its refusal, and left its draws at the next place. -/
def Sent (f : Flow) (x : core.result.Result (alloc.vec.Vec U8) Abort × glaze.draw.Draw) (y : Except Abort Bytes × ℕ) : Prop :=
  Res (fun a b => bytes a.val = b) x.1 y.1 ∧ Gives x.2 f y.2

/-! ## Claims -/

/-- prove and point of the folding, for up to 24 levels, and point only on claims whose X holds residues but at the last place, where Y is zero. -/
def Folds : Prop := Words64 → ∀ s l, Named s l → ∀ (k : Usize) c y (h : Digest) (μ : Slice fp.Fp) w, k.val ≤ 24 → IsClaim c y → AreFp μ.val w →
  6 * k.val ≤ w.length → y.x.length ≤ 2 ^ k.val → y.y.length ≤ 2 ^ k.val →
  Runs (fold.prove s k c h μ) (foldProve l k.val y (bytes h.val) w) (fun r v => AreK r.val v) ∧
  ∀ (sent : Slice fp.Ext) v places last z, AreK sent.val v → 2 * k.val < v.length → y = .on places last z →
    Runs (fold.point s k c h sent μ) (foldPoint l k.val y (bytes h.val) v w) IsK

/-- Both readers take any bytes, for a proof and for a link on under 2^20 twins. -/
def Bodies : Prop := Words64 → ∀ x : Slice U8,
  Runs (relation.read x) (proofBody (bytes x.val)).run (Res fun a y => IsBody a y.1) ∧
  ∀ m : Usize, m.val < 2 ^ 20 → Runs (link.read m x) (linkBody m.val (bytes x.val)).run (Res fun a y => IsLinkBody m.val a y.1)

/-- A checker's points, on each body that was read. -/
def Points : Prop := Words64 → ∀ (μ κ tw : Slice fp.Fp) u k t, AreFp μ.val u → AreFp κ.val k → AreFp tw.val t → k.length = 128 →
  (∀ n A a st b y, IsNumbers n a → IsPublic A st → IsBody b y → u.length = 462 → t.length = 13 →
    Runs (relation.point a st b μ κ tw) (pointOf n A y u k t) IsK) ∧
  ∀ S m st b y, m < 2 ^ 20 → IsLink S st → IsLinkBody m b y → u.length = sharings m → t.length = m + 160 →
    Runs (link.point st b μ κ tw) (linkPoint S m y u k t) IsK
def SmallPoints : Prop := Words64 → ∀ s f i (mask tw : Slice U8), Gives s f i →
  (∀ chi, 13 ≤ mask.length → 13 ≤ tw.length →
    Runs (relation.small chi mask tw s) (smallOf chi.val (nats mask.val) (nats tw.val) f i) (Drew IsL f)) ∧
  ∀ m (tr : Digest) party b y, m < 2 ^ 20 → IsLinkBody m b y → m + 160 ≤ tw.length →
    Runs (link.small tr party b tw s) (linkSmall (bytes tr.val) party.val m y (nats tw.val) f i) (Drew IsL f)

/-- Both provers. -/
def Provers : Prop := Words64 → ∀ d f i (zero : Slice fp.Fp) u, Gives d f i → AreFp zero.val u →
  (∀ n A w a st x, IsNumbers n a → IsPublic A st → IsSecret x w → u.length = 462 →
    Runs (relation.prove a st x zero d) (proveOf n A w u f i) (Sent f)) ∧
  ∀ S m st kappa κ (bits : Slice U8), m < 2 ^ 20 → IsLink S st → IntsAre kappa.val κ → (∀ t, |κ t| < 2 ^ 20) → bits.length = m + 160 →
    (∀ b ∈ bits.val, b.val ≤ 1) → u.length = sharings m → Runs (link.prove st kappa bits zero d) (linkProve S m κ (nats bits.val) u f i) (Sent f)

end Refine.PingoHelped.Dealt
