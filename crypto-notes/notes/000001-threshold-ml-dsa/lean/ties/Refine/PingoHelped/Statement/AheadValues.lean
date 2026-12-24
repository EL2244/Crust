import Refine.PingoHelped.Statement.Engine
import Refine.PingoHelped.Statement.Steps
/-! # Helpers ahead: shared values, the folding and the powers

Sections 4 to 6 of specs/glaze-helped-ahead.md, as functions on lists. A rig R names the holder, the second field and its places. No
game of signing has this form, and no claim joins section 5 to the game on the engine for the powers (Pingo.Powers). -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open Refine.Pingo.Signer (sizes)
open Folding (Triple)
open Polynomial (X)
variable {Γ : Family}

/-- The form and the counts of a pool. -/
structure Form where (coin : Bool) (series blocks attempts : ℕ)
namespace Form
variable (Z : Form)
def Fine : Prop := Z.series < 2 ^ 16 ∧ Z.blocks < 2 ^ 16 ∧ Z.attempts < 2 ^ 16 ∧ Z.series * Z.blocks < 2 ^ 16 ∧
  0 < Z.series * Z.blocks * Z.attempts ∧ Z.series * Z.blocks * Z.attempts ≤ 2 ^ 16
def count : ℕ := Z.series * Z.blocks * Z.attempts
/-- Field masks of a folding, field values of a proof, places of a prover and of a series, and the depth of a tree. -/
def folds : ℕ := if Z.coin then 41 else 19
def shown : ℕ := if Z.coin then 30 else 19
def places : ℕ := if Z.coin then 96 else 343
def ofSeries (Γ : Family) : ℕ := Γ.row.active * (Z.places + 1)
def depth : ℕ := Nat.clog 2 (Z.blocks * Z.attempts)
end Form

/-! ## The folding -/

/-- The values at the entries, kappa and sums as the model's shared values. -/
def sharedOf (x κ sums : List F) : Relation.Shared F := ⟨fun t => κ[t.val]!, fun e => x[e.index]!, fun e => x[e.index]!, fun l => sums[l.val]!⟩
/-- The claim of the base, where the score reads each series bit plus chi modulo 2. -/
def claimed (r : Coin.Row) (P : Relation.Public) (w : Fin 37 → F) (chi : ℕ) (x κ sums : List F) (x0 : F) : Triple F :=
  let t := Folding.claimOf r P (sharedOf x κ sums) x0 w
  { t with Z := t.Z - w 6 * 2 ^ 63 * ∑ l ∈ Finset.range 13 with chi.testBit l, 2 ^ l * (1 - 2 * t.X (421 + l)) }
def scaled (r : Coin.Row) (P : Relation.Public) (w : Fin 37 → F) (chi : ℕ) (x κ sums : List F) (x0 one : F) : Triple F :=
  let c := claimed r P w chi x κ sums x0; let o := claimed r P w chi [] [] [] 0
  ⟨fun i => c.X i + (one - 1) * o.X i, fun i => c.Y i + (one - 1) * o.Y i, c.Z + (one - 1) * o.Z⟩
/-- The call of level l gives the next digest and the coin. -/
def level (l : ℕ) (h : Bytes) (a b : F) : Bytes × F := let f := stream cshake "pingo/fold" [[.ofNat 256 (l + 1)], h, putF a, putF b]
  (read f 0 64, drawF f 64)
def half (m : ℕ) (t : F) (V : ℕ → F) (i : ℕ) : F := V i + t * (V (m + i) - V i)
/-- The prover's n halvings from level l on, under the masks μ: two values for each, then the last X. -/
def halved (μ : List F) : (n l : ℕ) → (X Y : ℕ → F) → Bytes → List F
  | 0, _, X, _, _ => [X 0]
  | n + 1, l, X, Y, h => let m := 2 ^ n
    let a := ∑ i ∈ Finset.range m, X i * Y i - μ[2 * l]!
    let b := ∑ i ∈ Finset.range m, half m 2 X i * half m 2 Y i - μ[2 * l + 1]!
    let c := level l h a b
    a :: b :: halved μ n (l + 1) (half m c.2 X) (half m c.2 Y) c.1
/-- Check, on the sent values v and the values μ and one. -/
def checked (v μ : List F) (one : F) : (n l : ℕ) → Triple F → Bytes → F
  | 0, l, c, h => let x := v[2 * l]!
    drawF (stream cshake "pingo/fold" [[10], h, putF x]) 0 * (c.X 0 - x * one) + x * c.Y 0 - c.Z
  | n + 1, l, c, h => let k := level l h v[2 * l]! v[2 * l + 1]!; let t := k.2
    let g0 := v[2 * l]! * one + μ[2 * l]!; let g2 := v[2 * l + 1]! * one + μ[2 * l + 1]!
    checked v μ one n (l + 1)
      ⟨half (2 ^ n) t c.X, half (2 ^ n) t c.Y, (t - 1) * (t - 2) / 2 * g0 - t * (t - 2) * (c.Z - g0) + t * (t - 1) / 2 * g2⟩ k.1
/-- A true claim gives the check value zero on the prover's halvings, at its own masks and one = 1. -/
def Halves : Prop := ∀ (μ : List F) n X Y h, checked (halved μ n 0 X Y h) μ 1 n 0 ⟨X, Y, ∑ i ∈ Finset.range (2 ^ n), X i * Y i⟩ h = 0
/-- The polynomial with the value 1 at i and 0 at the other points below n. -/
def node (i n : ℕ) : Polynomial F := Lagrange.basis (Finset.range n) (fun k => (k : F)) i
def sentPoint (m : ℕ) : ℕ := if m < 15 then m else m + 1
/-- The weights of 16 columns, of 30 sent points and of Z. -/
def basis (i : ℕ) : Polynomial F := if i < 16 then node i 16 else if i < 31 then node (i - 16) 31 - node 15 31
  else if i < 46 then node (i - 15) 31 else node 15 31
def onPowers (μ : List F) : List F := (range 47).map fun i => ∑ u ∈ Finset.range 31, (basis i).coeff u * μ[u]!
def cell (V : ℕ → F) (c : ℕ) : F := if c < 257 then V c else if 272 ≤ c ∧ c < 451 then V (c - 15) else 0
def rowAt (V : ℕ → F) (z : F) (r : ℕ) : F := ∑ i ∈ Finset.range 16, (basis i).eval z * cell V (16 * r + i)
def firstPart (c : Triple F) (μ : List F) : List F :=
  (range 30).map fun m => ∑ r ∈ Finset.range 29, rowAt c.X (sentPoint m) r * rowAt c.Y (sentPoint m) r - μ[m]!
def foldedX (c : Triple F) (z : F) (i : ℕ) : F := if i < 29 then rowAt c.X z i else if i = 29 then c.X 436 else 0
def foldedY (c : Triple F) (z : F) (i : ℕ) : F := if i < 29 then rowAt c.Y z i else 0
def secondStart (first : Bytes) (z : F) (party : ℕ) : Bytes := digest cshake "pingo/fold" [[11], first, putF z, two party]
def secondPart (c : Triple F) (z : F) (h : Bytes) (μ : List F) : List F := halved μ 5 0 (foldedX c z) (foldedY c z) h
/-- What a checker reads of a proof. -/
structure Shown where (P : Relation.Public) (nm : Bytes) (masked : List ℤ) (chi : ℕ) (v : List F)
def Shown.first (p : Shown) : Dig × (Fin 37 → F) := folds 0 (.first ⟨p.nm, p.P.sent.val, p.masked⟩)
def unmasked (masked : List ℤ) (start : ℕ) (u : List F) (one : F) : List F := (range 311).map fun e =>
  ((masked[e]! + (order Relation.Entry.centre)[e]! : ℤ) : F) * one - if e < start then 0 else u[e - start]!
/-- Apply, in the plain form and under the secret coin. -/
def applyPlain (r : Coin.Row) (p : Shown) (u κ : List F) (one : F) : F :=
  checked p.v (u.drop 311) one 9 0 (scaled r p.P p.first.2 p.chi (unmasked p.masked 0 u one) κ (u.drop 330) u[329]! one) (ofFn p.first.1)
def applyCoin (r : Coin.Row) (p : Shown) (z : F) (h : Bytes) (second u κ : List F) (one : F) : F :=
  let c := scaled r p.P p.first.2 p.chi (unmasked p.masked 257 (u.drop 17) one) κ (u.drop 83) u[82]! one
  checked second (u.drop 72) one 5 0 ⟨fun i => foldedX c z i - if i < 17 then u[i]! else 0,
    fun i => foldedY c z i - if i < 17 then 4 * p.first.2 0 * u[i]! else 0,
    (∑ m ∈ Finset.range 30, (basis (16 + m)).eval z * p.v[m]!) * one + u[71]! + (basis 46).eval z * c.Z⟩ h

/-! ## Shared values -/

/-- The element whose bits 13 p to 13 p + 12 are the low bits of word p. -/
def bitsIn (τ : Tower) (x : List ℕ) : τ.E := valueOf τ.z τ.Z (∑ p ∈ Finset.range x.length, x[p]! % 2 ^ 13 * 2 ^ (13 * p))
/-- Exactly n values. -/
def getAll (n : ℕ) (b : Bytes) : Except Abort (List F) :=
  formed (if b.length = 32 * n then (range n).mapM fun x => getF ((b.drop (32 * x)).take 32) else none)

variable (R : Rig Γ) (Z : Form)
/-- The places of the signers. -/
def signing (Γ : Family) : List (Place Γ) := (finRange _).take Γ.row.active
def Signs : Prop := R.K.j.val < Γ.row.active
/-- The points of values that all sets feed, in both fields. -/
def common (l : String) (x : Bytes) (n : ℕ) : List F := (range n).map fun e => Γ.places.point (fun U => drawF (R.K.ofSet l x U) (32 * e)) R.K.j
def commonL (l : String) (x : Bytes) (n : ℕ) : List R.τ.E := (range n).map fun e => R.π.point (fun U => R.τ.get (read (R.K.ofSet l x U) (32 * e) 32)) R.K.j
/-- The point of Y for attempt k of a stream with two bytes for each attempt and signer. -/
def bitsL (l : String) (x : Bytes) (k : ℕ) : R.τ.E := R.π.point (fun U => bitsIn R.τ ((signing Γ).map fun a =>
  if a ∈ U.1 then 0 else number (read (R.K.ofSet l x U) (2 * (k * Γ.row.active + a)) 2))) R.K.j
/-- Pads over the first n places. -/
def padded (n : ℕ) (l : String) (x : Bytes) (v : List F) : List F := v.mapIdx fun e y =>
  y + ∑ q : Place Γ with q.val < n ∧ q ≠ R.K.j, (if R.K.j < q then 1 else -1) * drawF (R.K.ofPair l x q) (32 * e)
def paddedL (n : ℕ) (l : String) (x : Bytes) (v : List R.τ.E) : List R.τ.E := v.mapIdx fun e y =>
  y + ∑ q : Place Γ with q.val < n ∧ q ≠ R.K.j, R.τ.get (read (R.K.ofPair l x q) (32 * e) 32)
/-- Hand pads join a helper and a signer. -/
def Across (q : Place Γ) : Prop := Signs R ↔ Γ.row.active ≤ q.val
def hand (l : String) (pid : Bytes) (kind : Fin 256) (n : ℕ) (q : Place Γ) : Flow := R.K.ofPair l
  (input pid (if Signs R then [R.K.party q, R.K.party R.K.j] else [R.K.party R.K.j, R.K.party q]) ++ [kind] ++ two n) q
def handed (pid : Bytes) (kind : Fin 256) (n : ℕ) (v : List F) : List F := v.mapIdx fun e y =>
  y + (if Signs R then -1 else 1) * ∑ q with Across R q, drawF (hand R "pingo/helped-hand-p" pid kind n q) (32 * e)
def handedL (pid : Bytes) (kind : Fin 256) (n : ℕ) (v : List R.τ.E) : List R.τ.E := v.mapIdx fun e y =>
  y + ∑ q with Across R q, R.τ.get (read (hand R "pingo/helped-hand-l" pid kind n q) (32 * e) 32)

variable (pid : Bytes) (μ : List F)
def blind : F := (common R "pingo/helped-blind-p" pid 1)[0]!
def term : F := Γ.places.weight R.K.j * blind R pid
def twin : R.τ.E := R.π.weight R.K.j * (commonL R "pingo/helped-blind-l" pid 1).headD 0
def firstCoin (s : ℕ) : F := (common R "pingo/helped-first-coin" (input pid [s]) 1)[0]!
def seriesBit (s : ℕ) (a : Place Γ) (l : Fin 13) (U : Sets Γ.row.T Γ.row.f) : Bool :=
  bitsOf (R.K.ofSet "pingo/helped-series" (input pid [s]) U) (16 * a + l)
/-- The pieces of the masks of entries and of the field masks of the signer a in series s. -/
def entryPiece (s : ℕ) (a : Place Γ) (e : ℕ) (U : Sets Γ.row.T Γ.row.f) : ℤ := let x := input pid [s, R.K.party a]
  if e < 258 then piece (R.K.ofSet "pingo/early" x U) (sizes.take 258) e else piece (R.K.ofSet "pingo/late" x U) (sizes.drop 258) (e - 258)
def fieldPiece (s : ℕ) (a : Place Γ) (m : ℕ) (U : Sets Γ.row.T Γ.row.f) : F :=
  element (R.K.ofSet "pingo/late" (input pid [s, R.K.party a]) U) (sizes.drop 258) m
def pointOf (a : Place Γ) (g : Sets Γ.row.T Γ.row.f → F) : F := Γ.places.point (without a g) R.K.j
/-- The values at the places of Table 4 of specs/glaze-helped-ahead.md: for the pool, for a series, with its screens and factors, and for the first n attempts of a block. -/
def ofPool : List F × List R.τ.E :=
  (handed R pid 0 0 (term R pid :: (signing Γ).flatMap fun a => (range 128).map fun t => term R pid * pointOf R a fun U => R.K.kappaPieces pid 0 a t U),
    handedL R pid 0 0 [twin R pid])
def screens (s : ℕ) : List F × List R.τ.E := let x := input pid [s]
  (common R "pingo/helped-screen-p" x 1 ++ common R "pingo/helped-factor-p" x Γ.row.active,
    commonL R "pingo/helped-screen-l" x 1 ++ commonL R "pingo/helped-factor-l" x Γ.row.active)
def ofProver (s : ℕ) (a : Place Γ) : List F :=
  let one := term R pid; let x (e : ℕ) := pointOf R a fun U => entryPiece R pid s a e U; let y (m : ℕ) := pointOf R a (fieldPiece R pid s a m)
  let w (i : ℕ) := Γ.places.weight R.K.j * (onPowers (μ.drop (31 * s)))[i]!
  (if Z.coin then (range 17).map (fun r => ∑ i ∈ Finset.range 16 with 16 * r + i < 257, w i * x (16 * r + i)) ++
      (range 54).map (fun e => one * x (257 + e)) ++ [∑ m ∈ Finset.range 30, w (16 + m) * y m] ++ (range 11).map fun m => one * y (30 + m)
    else (range 311).map (one * x ·) ++ (range 19).map (one * y ·)) ++
  ofFn fun l => one * pointOf R a fun U => (seriesBit R pid s a l U).toNat
def ofSeries (s : ℕ) : List F × List R.τ.E := let a := screens R pid s
  (handed R pid 1 s ((signing Γ).flatMap (ofProver R Z pid μ s) ++ (a.1.drop 1).map (Γ.places.weight R.K.j * · * a.1[0]!)),
    handedL R pid 1 s (twin R pid * bitsL R "pingo/helped-series" (input pid [s]) 0 :: (a.2.drop 1).map (R.π.weight R.K.j * · * a.2.headD 0)))
def ofBlock (b n : ℕ) : List R.τ.E := handedL R pid 2 b ((range n).map fun k => twin R pid * bitsL R "pingo/bit" (input pid [b]) k)

/-! ## The engine for the powers -/

structure Powers where (pid : Bytes) (round : ℕ) (g : Bytes) (z μ kept : List F)
def powerChain (r : ℕ) (g reply : Bytes) : Flow := stream cshake "pingo/helped-power-chain" [two r, g, reply]
/-- Bytes of a reply and of a message in round r, for n series. -/
def got (n r : ℕ) : ℕ := if r ≤ 30 then 32 * n else 32
def sent (T n r : ℕ) : ℕ := if r = 32 then 32 * (T - 1) else got n r
def sendForms (e : Powers) (forms : List F) : Powers × Bytes :=
  let kept := common R "pingo/helped-power-mask" (input e.pid [e.round]) forms.length
  ({ e with kept }, (padded R Γ.row.T "pingo/helped-power-pad" (two e.round ++ e.g)
    (forms.mapIdx fun x y => Γ.places.weight R.K.j * (y - kept[x]!))).flatMap putF)
def sendPower (e : Powers) : Powers × Bytes := sendForms R e (e.z.mapIdx fun s z => e.μ[31 * s + e.round - 1]! * z)
def startPowers (lam : F) (z : List F) : Powers × Bytes :=
  sendPower R ⟨pid, 1, pid, z, z.flatMap fun _ => lam :: .replicate 30 0, []⟩
/-- A step on a reply: the next state and message, or the points. -/
def stepPowers (e : Powers) (reply : Bytes) : Except Abort (Powers × Bytes ⊕ List F) := do
  let x ← getAll (got e.z.length e.round / 32) reply
  if e.round = 32 then if x[0]! + e.kept[0]! = 0 then pure (.inr e.μ) else throw .Test else
  let f := powerChain e.round e.g reply
  let e' := { e with g := read f 0 64, round := e.round + 1 }
  if e.round = 31 then
    let y (v : Place Γ) := padded R Γ.row.T "pingo/helped-power-verdict" (input e'.g [v])
      [Γ.places.weight R.K.j * (common R "pingo/helped-power-blind" e'.g Γ.row.T)[v.val]! * (x[0]! + e.kept[0]!)]
    pure (.inl ({ e' with kept := y R.K.j }, ((finRange _).filter (· ≠ R.K.j)).flatMap fun v => (y v).flatMap putF))
  else
    let e' := { e' with μ := e.μ.mapIdx fun i y => if i % 31 = e.round then x[i / 31]! + e.kept[i / 31]! else y }
    pure (.inl (if e.round < 30 then sendPower R e' else sendForms R e' [∑ s ∈ Finset.range e.z.length, ∑ u ∈ Finset.Icc 2 30,
      drawF f (64 + 32 * (29 * s + u - 2)) * (e'.μ[31 * s + 1]! * e'.μ[31 * s + u - 1]! - e'.μ[31 * s]! * e'.μ[31 * s + u]!)]))
/-- The coordinator's part: one sum for all, or at Verdict one for each place. -/
def relayPowers (T n r : ℕ) (m : List Bytes) : Except Abort (List Bytes) := do
  let x ← m.mapM (getAll (sent T n r / 32))
  pure ((range T).map fun v => if r = 32 then putF (∑ j ∈ Finset.range T with j ≠ v, (x[j]!)[if v < j then v else v - 1]!)
    else (range (got n r / 32)).flatMap fun i => putF (x.map (·[i]!)).sum)

end Refine.PingoHelped.Ahead
