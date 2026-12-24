import Refine.GlazeLasting.Statement.SetupShape
import Refine.GlazeLasting.Statement.Streams
import Refine.GlazeLasting.Statement.Grown
/-! # The set-up: hand over, lift, deal, rows, claims and tie (steps 1 to 3 and 6 to 10 of section 5 of specs/glaze-lasting.md)

π holds the keys of the party with all N parties, so a place is a number. key is the key of draws. A step has no value if a draw does not end. -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Classical Rust Finset
open Common (Bytes)
open Glaze (F Flow cshake draws firstKept stream)
open Glaze.Argument (sample)
open GlazeJoined (cut)
open MoulinUnaided.Wire (packMod)
open Trees (Verifier)
open glaze_lasting (error.Abort)
variable (a : Ask) (π : Pairs) (key dg : Bytes)

/-! ## Steps 1 to 3 -/
/-- K(l; i, j; dg), where the party is i or j. -/
def between (l : String) (i j : ℕ) : Flow := π.stream (if i = π.place then j else i) l i j [dg]
/-- The values K of a grower toward a holder. -/
def keyFor (holder : ℕ) : Option (List F) := drawsP (Draws.stream key "K" holder) 1080
/-- The first place of the pair with j in the vector for h. -/
def offset (h j : ℕ) : ℕ := (((List.range j).erase h).map (handedFor h)).sum
/-- The shares x for h, with the pad and the grower's K on the shares of a D. -/
def padFor (h : ℕ) (x : List F) : Option (List F) := do
  let held := (a.others h).filter (¬ Grows h ·)
  let pad ← π.padP "glaze-lasting/hand-pad" [dg, le 1 h] (.replicate (held.length * 1080) 0)
  held.zipIdx.foldlM (init := x) fun x (j, n) => do
    let K ← if j = π.place then keyFor key h else some (.replicate 1080 0)
    let s := offset h j + 216
    pure (x.mapIdx fun i v => if s ≤ i ∧ i < s + 1080 then v + pad[1080 * n + (i - s)]! + K[i - s]! else v)
/-- Hand over: the vectors for the others under covers, and the own vector less all covers. -/
def handOver (handed : List (List F)) : Option (Bytes × List F) := do
  let x ← (List.range a.N).mapM fun h => padFor a π key dg h handed[h]!
  (a.others π.place).foldlM (init := ([], x[π.place]!)) fun (out, rest) h => do
    let u ← drawsP (between π dg "glaze-lasting/hand-cover" π.place h) x[h]!.length
    let v ← drawsP (between π dg "glaze-lasting/hand-cover" h π.place) rest.length
    pure (out ++ packMod (List.zipWith (· + ·) x[h]! u), List.zipWith (· - ·) rest v)
/-- What step 1 leaves for the pair with j: K and D at a grower, z and a at a holder. -/
def ofPair (own j : ℕ) (values : List F) : Option (List F × List F) :=
  let x := (values.drop (offset own j)).take (handedFor own j)
  if Grows own j then (keyFor key j).map (·, x) else some (x.drop 216, x.take 216)
/-- Lift: the padded share of v with the masks w. -/
def lift [moulin_core.Ext] (v : List F) : Option (Bytes × List ℤ) :=
  let dealt := a.dealtBy π.place; let w := Draws.chain key "w" 0 13 0 dealt.length
  (π.padP "glaze-lasting/lift-pad" [dg] (addAt v dealt (w.map Int.cast))).map fun x => (packMod x, w)
/-- The weight at x of point k among these points. -/
def weight (points : List ℕ) (k x : ℕ) : ZQ :=
  (∏ l ∈ (range points.length).erase k, ((x : ZQ) - points[l]!)) / ∏ l ∈ (range points.length).erase k, ((points[k]! : ZQ) - points[l]!)
/-- The dealer's polynomials take -w at 0 and drawn points at the parties after it. These are their values at the dealer and at the others. -/
def spread (w : List ℤ) : Option (List (List ZQ)) := do
  let own := π.place; let after := (a.others own).filter (a.Near own)
  let drawn ← after.mapM fun j => drawsQ (between π dg "glaze-lasting/point" own j) w.length
  let known := w.map (fun x : ℤ => -(x : ZQ)) :: drawn
  pure <| ((List.range a.N).filter fun j => j = own ∨ ¬ a.Near own j).map fun j => (List.range w.length).map fun x =>
    ∑ k ∈ range a.T, (known[k]!)[x]! * weight (0 :: after.map (· + 1)) k (j + 1)
/-- Deal: the values under covers, and the share but for the returned sums. r counts the lists of spread. -/
def deal (o : List F) (w : List ℤ) : Option (Bytes × List ZQ) := do
  let own := π.place; let values ← spread a π dg w
  let x ← (List.range a.N).foldlM (init := ([], o.map fun x => (x.valMinAbs : ZQ), 0)) fun (out, share, r) j => do
    let dealt := a.dealtBy j
    let added ← if j = own then some values[r]!
      else if a.Near j own then drawsQ (between π dg "glaze-lasting/point" j own) dealt.length
      else (drawsQ (between π dg "glaze-lasting/deal-cover" j own) dealt.length).map (·.map (-·))
    let sent ← if j ≠ own ∧ ¬ a.Near own j then
      (drawsQ (between π dg "glaze-lasting/deal-cover" own j) w.length).map fun c => packZ (List.zipWith (· + ·) values[r]! c) else some []
    pure (out ++ sent, addAt share dealt added, if j = own ∨ ¬ a.Near own j then r + 1 else r)
  pure (x.1, x.2.1)
def dealt (share : List ZQ) (sums : Bytes) : Except error.Abort (List ZQ) := do
  let some x := unpackZ a.sums sums | throw .Form
  pure (addAt share (List.range x.length) x)

/-! ## Steps 6 to 10 -/
/-- Y, and the rows of sk and Y, M_0 and M. -/
structure Own where (y : List ZQ) (rows : List Cols)
/-- mu holds the party's shares of the twelve bare masks of the MAC row. -/
def Own.new [moulin_core.Ext] (tied : List ZQ) (mu : ℕ → F) : Option Own := do
  let y : List ZQ := (Draws.chain key "g" 0 18 0 12).zipIdx.map fun (g, l) => (Draws.near g (mu l) : ZQ)
  let m₀ ← drawsQ (Draws.stream key "M0" 0) 12
  let total ← π.padQ "glaze-lasting/mask-pad" [dg] [0]
  let m ← drawsQ (Draws.stream key "M" 0) 22
  pure ⟨y, Code.encode (tied ++ .replicate 4 0 ++ y ++ m₀) ++ [Code.complete m total[0]!]⟩
/-- Step 6 toward verifier h: the prover with its tags, and the messages of the trees with the differences of all places. -/
def Own.commit (G : Trees.Grown) (O : Trees.Fns) (x : Own) (sid : Bytes) (own h : ℕ) (strings : Bytes) : Trees.Prover × Bytes :=
  let P : Trees.Prover := ⟨Trees.names sid own h 0, 11, Mldsa.read (Draws.stream key "root" h) 0 992, []⟩
  let y := (O.drawn P (Trees.setupLabel sid own h) 686).putRows 0 x.rows
  ({ P with tags := y.1.tags }, G.grow P.names 11 (cut 32 31 P.roots) ((cut 64 341 strings).map (cut 32 2)) ++ packZ y.2)
/-- Step 6 at the verifier of prover j. -/
def hold (G : Trees.Grown) (O : Trees.Fns) (sid : Bytes) (j own : ℕ) (choices strings m : Bytes) : Except error.Abort Verifier := do
  let some d := unpackZ (31 * 686) (m.drop 25792) | throw .Form
  let N := Trees.names sid j own 0; let s := cut 32 341 strings
  need (G.Passes N 11 (m.take 25792) choices s) .Transfer
  let V : Verifier := ⟨N, 11, G.digits 11 choices, G.paths N 11 (m.take 25792) choices s, []⟩
  pure { V with keys := V.takeRows (O.keyed V (Trees.setupLabel sid j own) 686) 0 d }
/-- Toss A: beta on the rows of sk and Y with 1 on M_0, and omega plus 2^23. -/
structure First where (beta : List ZQ) (omega : List ℕ)
def First.new (total : Bytes) : Option First := do
  let f := stream cshake "glaze-lasting/toss-a" [dg, total]
  let (beta, i) ← draws (drawQ f) 684 0
  let (omega, _) ← draws (firstKept 4 (fun b => if number b < 255 * (2 ^ 24 + 1) then some (number b % (2 ^ 24 + 1)) else none) f) (12 * 8192) i
  pure ⟨beta ++ [1], omega⟩
def First.w (x : First) (l i : ℕ) : ℤ := x.omega[l * 8192 + i]! - 2 ^ 23
def First.sum (x : First) (t : List Cols) : Cols := Code.dot (x.beta.map fun b _ => b) t 0
def First.claims (x : First) (tied y : List ZQ) : Option (List ZQ) := π.padQ "glaze-lasting/claim-pad" [dg] <|
  (List.range 12).map fun l => lagrange π.set π.place 0 * ∑ i ∈ range 8192, (x.w l i : ZQ) * tied[i]! + y[l]!
def Ask.bound : ℤ := 13254327155855343 * (Nat.sqrt (a.N * 2 ^ 32) + 1) / 2 ^ 16 + a.N * (Moulin.P + 1) / 2 + 14 * 91 * 2 ^ 23
/-- W_l from the sums of the three parts of each claim. -/
def lanes (sums : List ℕ) : Except error.Abort (List ℤ) := do
  let w := (List.range 12).map fun l => ((sums[3 * l]! + 2 ^ 44 * sums[3 * l + 1]! + 2 ^ 88 * sums[3 * l + 2]! : ℕ) : ZQ).valMinAbs
  need (∀ x ∈ w, |x| ≤ a.bound) .LaneBound
  pure w
/-- Toss B: chi, the rows of weights, lambda_j and c_j by party, and chi'. -/
structure Second where
  chi : List ZQ
  (lanes zero masks : List Cols)
  factors : List (ZQ × ZQ)
  mac : List Moulin.F
def Second.new (x : First) (total : Bytes) : Option Second := do
  let f := stream cshake "glaze-lasting/toss-b" [dg, total]
  let (chi, i) ← draws (drawQ f) 12 0
  let (zero, i) ← draws (drawQ f) 8192 i
  let (gamma, i) ← draws (drawQ f) (a.N - a.T) i
  let (mac, _) ← draws (draws (sample f) 3) 12 i
  pure ⟨chi, Code.encode ((List.range 8192).map fun i => ∑ l ∈ range 12, chi[l]! * x.w l i), Code.encode zero, Code.encode chi,
    (List.range a.N).map fun j => let lam := lagrange (List.range a.N) j 0
      (lam, lam * (j + 1 : ℕ) * ∑ e ∈ range gamma.length, gamma[e]! * (j + 1 : ℕ) ^ e),
    mac.map Glaze.three⟩
def Second.sum (x : Second) (j : ℕ) (t : List Cols) : Cols :=
  Code.dot x.masks t 683 + x.factors[j]!.1 • Code.dot x.lanes t 0 + x.factors[j]!.2 • Code.dot x.zero t 0 + t[685]!
def Second.ties (x : Second) (polynomials : List (List ZQ)) (w : List ℤ) : Except error.Abort Unit :=
  need ((polynomials.map Code.total).sum = ∑ l ∈ range 12, x.chi[l]! * w[l]!) .Tie
/-- The factors and the constant of the element that the MAC check tests. -/
def Second.factor (x : Second) (y : First) (k : Fin 8204) : Moulin.F :=
  if k.val < 8192 then ∑ l ∈ range 12, ((y.w l k : ℤ) : F) • x.mac.getD l 0 else x.mac.getD (k.val - 8192) 0
def Second.constant (x : Second) (w : List ℤ) : Moulin.F := -∑ l ∈ range 12, ((w[l]! : ℤ) : F) • x.mac.getD l 0
/-- The hash of the sums of tags for each partner, handed under its tag. -/
def hashes (step : ℕ) (sums : List Cols) : Bytes := ((a.others π.place).zip sums).flatMap fun (h, t) => π.hand h step dg (Trees.sums dg π.place h [t])
def listed (b : Bytes) (count : ℕ) : Except error.Abort (List (List ZQ)) := do
  let some x := (cut ((132 * count + 7) / 8) a.N b).mapM (unpackZ count) | throw .Form
  pure x
/-- The polynomial through 23 or 12 values at the first columns. -/
def extended (p : List ZQ) : Cols := if p.length = 23 then Code.extend p else Code.atCols (Code.through 13 12 p)
/-- All tags, and then the column tests of all partners. -/
def test (step : ℕ) (handed : Bytes) (V : List Verifier) (polynomials : List (List ZQ)) (keys : List Cols) : Except error.Abort Unit := do
  let each := (a.others π.place).zip ((cut 96 (a.N - 1) handed).zip (V.zip keys))
  need (∀ x ∈ each, (π.handed x.1 step dg x.2.1).isSome) .Tag
  need (∀ x ∈ each, Trees.sums dg x.1 π.place [x.2.2.1.expected (extended polynomials[x.1]!) x.2.2.2] = x.2.1.take 64) .Column

end Refine.GlazeLasting.Setup
