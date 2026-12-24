import Refine.StatelessKeygen.Statement.Seeds
/-!
# The engine and the key circuit (sections 14.5 and 14.6 of specs/nunatak-stateless.md; Algorithm 26, openings, factors, key tags)
-/
noncomputable section
namespace Refine.StatelessKeygen
open Common Rust Classical Finset
open Refine.Stateless (str8 ascii xor highs lows)
open Refine.Nunatak (Rule tagBytes)
open _root_.Stateless.Sessions (keyTags)
open nunatak_stateless (Abort)

/-! ## Points, lines and windows -/

/-- x_i. -/
def point (i : ℕ) : Fq := i + 1
/-- φ_l(x_j). -/
def phi (l j : ℕ) : Fq := (point l - point j) / point l
/-- The Lagrange weight at x of the point of h among the points of W. -/
def weight (W : List ℕ) (h : ℕ) (x : Fq) : Fq :=
  ((W.filter (· ≠ h)).map fun k => x - point k).prod / ((W.filter (· ≠ h)).map fun k => point h - point k).prod
/-- The values at x of the lines through the vectors of parties a and b. -/
def line (a : ℕ) (u : List Fq) (b : ℕ) (v : List Fq) (x : Fq) : List Fq :=
  List.zipWith (fun y z => weight [a, b] a x * y + weight [a, b] b x * z) u v
/-- The first n values. -/
def first {α : Type} (n : ℕ) (f : ℕ → α) : List α := (List.range n).map f
/-- The places of the products that a window takes. -/
def Window.places (w : Window) : List ℕ := List.range' w.lo (w.hi - w.lo)
/-- A window has distinct parties below 4 and takes a product. The reader and the crate's type give three parties. -/
def Window.Sound (w : Window) : Prop := w.lo < w.hi ∧ w.parties.Nodup ∧ ∀ i ∈ w.parties, i < 4
def Fit (r : ℕ) (ws : List Window) : Prop :=
  (∀ w ∈ ws, w.Sound ∧ w.round = r ∧ w.hi ≤ 5635) ∧ ws.IsChain (·.hi ≤ ·.lo)
/-- The windows take each product of round 0 and then of round 1 once, in order. -/
def Cover (ws : List Window) : Prop := (∀ w ∈ ws, w.Sound) ∧
  ws.flatMap (fun w => w.places.map (w.round, ·)) = first 5635 (0, ·) ++ first 5635 (1, ·)
def provers (ws : List Window) : List ℕ := (List.range 4).filter fun h => ∃ w ∈ ws, h ∈ w.parties
/-- A party's shares of a round of products. -/
structure Round where (x y m z : ℕ → Fq)
def Round.linear (R : Round) (h s : ℕ) : Fq := point h * R.z s - R.m s
def Round.points (R : Round) (h : ℕ) (ws : List Window) : List (List Fq) :=
  (ws.filter (h ∈ ·.parties)).map fun w => w.places.map fun s => R.x s * R.y s + R.linear h s

/-! ## The check -/

/-- Each product along the windows, with its window and its number s, counted from 1. -/
def products (ws : List Window) : List ((Window × ℕ) × ℕ) := (ws.flatMap fun w => w.places.map (w, ·)).zipIdx 1
structure Claims where (X Y : List K) (lin : K) (c : ℕ)
def claims (R : ℕ → Round) (γ : K) (ws : List Window) (h : ℕ) : Claims :=
  let mine := (products ws).filter (h ∈ ·.1.1.parties)
  let c := max 1 (Nat.clog 2 mine.length)
  let wt (p : (Window × ℕ) × ℕ) : K := γ ^ p.2 * K.of (weight p.1.1.parties h 0)
  let padded (l : List K) := l ++ List.replicate (2 ^ c - l.length) 0
  ⟨padded (mine.map fun p => wt p * K.of ((R p.1.1.round).x p.1.2)), padded (mine.map fun p => K.of ((R p.1.1.round).y p.1.2)),
    (mine.map fun p => wt p * K.of ((R p.1.1.round).linear h p.1.2)).sum, c⟩
def dot (X Y : List K) : K := (List.zipWith (· * ·) X Y).sum
/-- The values at r of the lines from the first half to the second. -/
def fold (r : K) (X : List K) : List K :=
  List.zipWith (fun a b => a + r * (b - a)) (X.take (X.length / 2)) (X.drop (X.length / 2))
/-- The value at r of the polynomial of degree 2 with the values g₀, g₁ and g₂ at 0, 1 and 2. -/
def quad (g₀ g₁ g₂ r : K) : K := K.of (1 / 2) * ((r - 1) * (r - 2) * g₀ + r * (r - 1) * g₂) - r * (r - 2) * g₁
/-- Element k of a vector of values, sixteen values an element. -/
def element (v : ℕ → Fq) (k : ℕ) : K := K.mk fun i => v (16 * k + i)
def K.values (e : K) : List Fq := first 16 e.coeff
/-- The line through the vectors of a and b meets the vector of i. -/
def OnLine (v : ℕ → Option (List Fq)) (a b i : ℕ) : Prop :=
  ∃ x ∈ v a, ∃ y ∈ v b, ∃ z ∈ v i, x.length = y.length ∧ line a x b y (point i) = z
/-- The first pair of parties whose line meets at least three of the vectors. -/
def fitted (v : ℕ → Option (List Fq)) : Option (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)].find? fun p => 3 ≤ (List.range 4).countP (OnLine v p.1 p.2 ·)
/-- The check at party j, on the ends that it holds and the replies o. -/
def Passes (j : ℕ) (γ : K) (ws : List Window) (proofs : List Proof) (ends : ℕ → Option (List Fq)) (o : ℕ → List Fq) : Prop :=
  Cover ws ∧ proofs.length = (provers ws).length ∧
  (∃ p ∈ fitted ends, OnLine ends p.1 p.2 j ∧ ∃ x ∈ ends p.1, ∃ y ∈ ends p.2, x.length = 48 * (provers ws).length ∧
    ∀ h ∈ (provers ws).zipIdx, let e := element ((line p.1 x p.2 y (point h.1))[·]!)
      e (3 * h.2) * e (3 * h.2 + 1) = e (3 * h.2 + 2)) ∧
  (proofs.map (·.nu)).sum = ((products ws).map fun p => γ ^ p.2 * K.of (o p.1.1.round)[p.1.2]!).sum

namespace Calls
variable (C : Calls)
def label (kind : String) (view : Bytes) (e : ℕ) : Bytes := str8 (ascii kind) ++ view ++ n4 e
/-- The values below q of the stream of a seed under a label. -/
def stream (k label : Bytes) (s : ℕ) : Fq := (Rule.modq.kept (C.F k "rand" label) 0 s : ℕ)
/-- Party j's share of Rand(label), from the seeds k. -/
def rand (k : ℕ → Bytes) (j : ℕ) (label : Bytes) (s : ℕ) : Fq := ∑ l ∈ (range 4).erase j, phi l j * C.stream (k l) label s
def challenge (x : Bytes) : K := K.mk fun i => (Rule.modq.kept (C.coin x) 0 i : ℕ)
def context (U₂ : Bytes) (ws : List Window) : Bytes := C.G "check" (U₂ ++ windowBytes ws)
def firstLink (ctx : Bytes) (h : ℕ) (nu : K) : Bytes := C.G "proof-start" (ctx ++ n4 h ++ nu.bytes)
def nextLink (link : Bytes) (a b : K) : Bytes := C.G "proof-level" (link ++ a.bytes ++ b.bytes)
def masks (k : ℕ → Bytes) (j : ℕ) (ctx : Bytes) (h : ℕ) : ℕ → K := element (C.rand k j (label "proof" ctx h))
/-- What a prover publishes from level k on, with n levels of halving left. -/
def publish (M : ℕ → K) : ℕ → ℕ → Bytes → List K → List K → List K
  | 0, k, _, X, Y => let a := M (2 * k + 2); let b := M (2 * k + 3)
    [a * b - M (2 * k), (2 * X[0]! - a) * (2 * Y[0]! - b) - M (2 * k + 1)]
  | n + 1, k, link, X, Y =>
    let P₀ := dot (fold 0 X) (fold 0 Y) - M (2 * k); let P₁ := dot (fold 2 X) (fold 2 Y) - M (2 * k + 1)
    let link := C.nextLink link P₀ P₁; let r := C.challenge link
    P₀ :: P₁ :: publish M n (k + 1) link (fold r X) (fold r Y)
variable (k : ℕ → Bytes) (j : ℕ) (R : ℕ → Round) (ctx : Bytes) (ws : List Window)
def prove : Proof :=
  let x := claims R (C.challenge ctx) ws j
  let nu := x.lin + dot x.X x.Y
  ⟨nu, C.publish (C.masks k j ctx j) x.c 0 (C.firstLink ctx j nu) x.X x.Y⟩
/-- The links of the chain of a proof. Challenge r_n is read from link n + 1. -/
def link (h : ℕ) (p : Proof) : ℕ → Bytes
  | 0 => C.firstLink ctx h p.nu
  | n + 1 => C.nextLink (link h p n) p.rounds[2 * n]! p.rounds[2 * n + 1]!
/-- The 48 values of the ends of h's proof at party j. -/
def ends (h : ℕ) (p : Proof) : Except Abort (List Fq) :=
  let x := claims R (C.challenge ctx) ws h
  let M := C.masks k j ctx h
  let r (n : ℕ) := C.challenge (C.link ctx h p (n + 1))
  let g (n : ℕ) := M n + p.rounds[n]!
  if p.rounds.length ≠ 2 * x.c + 2 ∨ r x.c = 1 then .error .Proof else
  let y := (List.range x.c).foldl (fun (y : K × List K × List K) n =>
    (quad (g (2 * n)) (y.1 - g (2 * n)) (g (2 * n + 1)) (r n), fold (r n) y.2.1, fold (r n) y.2.2)) (p.nu - x.lin, x.X, x.Y)
  let a := M (2 * x.c + 2); let b := M (2 * x.c + 3)
  let hide := element fun s => if j = h then 0 else
    phi h j * C.stream (k h) (label "vanish" (C.G "proof" (ctx ++ n4 h ++ p.bytes)) h) s
  .ok ((a + r x.c * (y.2.1[0]! - a) + hide 0).values ++ (b + r x.c * (y.2.2[0]! - b) + hide 1).values ++
    (quad (g (2 * x.c)) y.1 (g (2 * x.c + 1)) (r x.c) + hide 2).values)
/-- dp. -/
def proofsHash (hs : List ℕ) (ps : List Proof) : Bytes :=
  C.G "proofs" (ctx ++ (hs.zip ps).flatMap fun x => n4 x.1 ++ str8 x.2.bytes)

/-! ## Views, MACs and openings -/

/-- [v]. -/
def _root_.Refine.StatelessKeygen.code (v : List Fq) : Bytes := n4 v.length ++ v.flatMap (n4 ·.val)
def firstView (kd0 : Bytes) : Bytes := C.G "key-start" (kd0 ++ n4 0)
def nextView (U : Bytes) (o : List Fq) : Bytes := C.G "key-view" (U ++ code o)
def proofMac (key ctx : Bytes) (h j : ℕ) (p : Proof) : Bytes := C.M key "proof" (ctx ++ n4 h ++ n4 j ++ str8 p.bytes)
def endsMac (key ctx dp : Bytes) (i j : ℕ) (v : List Fq) : Bytes :=
  C.M key "ends" (ctx ++ dp ++ n4 i ++ n4 j ++ C.G "values" (code v))
def openMac (key kd0 : Bytes) (s : ℕ) (U : Bytes) (i j : ℕ) (v : List Fq) : Bytes :=
  C.M key "open" (kd0 ++ n4 s ++ U ++ n4 i ++ n4 j ++ C.G "values" (code v))
/-- A MAC for each party with which j holds a pair key, and zeros elsewhere. -/
def _root_.Refine.StatelessKeygen.tagsFor (pair : ℕ → Option Bytes) (j : ℕ) (f : Bytes → ℕ → Bytes) : List Bytes :=
  four fun i => if i = j then zeros 32 else (pair i).elim (zeros 32) (f · i)
/-- A robust opening at j. -/
def opening (pair : ℕ → Option Bytes) (kd0 : Bytes) (s : ℕ) (U : Bytes) (own : List Fq) (other : ℕ × List Fq)
    (tags : List Bytes) : Except Abort (List Fq) :=
  if other.1 = j ∨ 4 ≤ other.1 ∨ other.2.length ≠ own.length then .error .Malformed else
  if ((others j j).countP fun i => ∃ key ∈ pair i,
      C.openMac key kd0 s U i j (line j own other.1 other.2 (point i)) = tags[i]!) < 2 then .error .Tag
  else .ok (line j own other.1 other.2 0)

/-! ## The key circuit -/

def squares (U₀ : Bytes) : Round :=
  let a := C.rand k j (label "trit" U₀ 0)
  ⟨a, a, C.rand k j (label "square-mask" U₀ 0), C.rand k j (label "square-zero" U₀ 0)⟩
def cubes (U₀ : Bytes) (o₁ : List Fq) : Round :=
  let U₁ := C.nextView U₀ o₁
  ⟨fun s => (C.squares k j U₀).m s + o₁[s]!, (C.squares k j U₀).x, C.rand k j (label "cube-mask" U₁ 0),
    C.rand k j (label "cube-zero" U₁ 0)⟩
end Calls

/-- The first 5632 nonzero cubes with their places, if there are so many and each is a cube. -/
def factors (cubes : List Fq) : Except Abort (List (Fq × ℕ)) :=
  let f := (cubes.zipIdx.filter (·.1 ≠ 0)).take 5632
  if f.length = 5632 ∧ ∀ x ∈ f, x.1 ^ ((q - 1) / 3) = 1 then .ok f else .error .Claim
/-- α a + β a² at the place of a cube. -/
def trit (x : Fq × ℕ) (a sq : ℕ → Fq) : Fq :=
  let u := x.1 ^ 1862315
  1 / (1898495 * u) * a x.2 + -1 / (1898495 * u ^ 2) * sq x.2
/-- Value n of s, of a share of it or of a piece. -/
def keyFrom (f : List (Fq × ℕ)) (a sq : ℕ → Fq) (n : ℕ) : Fq := 3 * trit f[n]! a sq + trit f[2816 + n]! a sq
def rhoOf (v : List Fq) : Bytes := le 32 (Nat.ofDigits q (v.map (·.val)))
/-- ExpandA ends within its bound on ρ, and its matrix. -/
def Expands (ρ : Bytes) : Prop := (Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used ρ).isSome
def matrix (ρ : Bytes) : Mat := Fips204.toMat (Mldsa.matrixOf Fips204.ml65 Fips204.real Mldsa.used ρ)
/-- A s₁ + s₂. -/
def imageOf (ρ : Bytes) (s : ℕ → Fq) : Except Abort (List Fq) :=
  if Expands ρ then .ok (List.ofFn fun i : Fin (6 * 256) => (matrix ρ).app (fun n => s n) i + s (1280 + i)) else .error .Key
def publicKey (ρ : Bytes) (t : List Fq) : Bytes := (PK.of (fix 32 ρ, matrix ρ) fun i => t[i.val]!).encode
/-- The two givers of key tags to P about W, the lower first. -/
def givers (P W : ℕ) : ℕ × ℕ := ((others P W)[0]!, (others P W)[1]!)

namespace Calls
variable (C : Calls)
/-- What final signatures cover: kd and hp. -/
def finalBody (kd ρ : Bytes) (t : List Fq) : Bytes := kd ++ C.G "public-key" (ρ ++ code t)
/-- The 76,032 bytes of the set of key tags about W, from the seed k_P and piece W. -/
def tagSet (seed kd : Bytes) (W : ℕ) (s : ℕ → Fq) : Bytes :=
  let y := C.lasting seed kd C.rules W
  (highs ++ lows).flatMap fun p => (List.finRange 256).flatMap fun n =>
    tagBytes (keyTags (y.1, y.2, 0) (fun i => s i, fun i => s (1280 + i)) p n)
def setHash (kd : Bytes) (P W : ℕ) (set : Bytes) : Bytes := C.G "key-tags" (kd ++ n4 P ++ n4 W ++ set)
def givenCode (kd : Bytes) (full : Bool) (g P W : ℕ) : Bytes := kd ++ n4 full.toNat ++ n4 g ++ n4 P ++ n4 W
/-- Bytes under the pads of their blocks: 6912 bytes a block for a set, and 64 for a hash. -/
def padded (key code : Bytes) (full : Bool) (x : Bytes) : Bytes :=
  let n := if full then 6912 else 64
  xor x fun i => C.F key "key-tags" (code ++ n4 (i / n)) (i % n)
def give (key kd : Bytes) (g P W : ℕ) (full : Bool) (set : Bytes) : Given :=
  let code := givenCode kd full g P W
  let x := C.padded key code full (if full then set else C.setHash kd P W set)
  ⟨g, P, W, full, x ++ C.M key "key-tags" (code ++ str8 x)⟩
/-- The set or the hash, if its length and its MAC hold at party P. -/
def openGiven (key kd : Bytes) (P : ℕ) (x : Given) : Option Bytes :=
  let n := if x.full then 76032 else 64
  let code := givenCode kd x.full x.src P x.about
  if x.dest = P ∧ x.src ≠ P ∧ x.about ≠ P ∧ x.src ≠ x.about ∧ x.body.length = n + 32 ∧
      C.M key "key-tags" (code ++ str8 (x.body.take n)) = x.body.drop n then
    some (C.padded key code x.full (x.body.take n)) else none
end Calls
/-- A set has its length, and its values lie below q. -/
def IsSet (x : Bytes) : Prop := x.length = 76032 ∧ ∀ i < 25344, number ((x.drop (3 * i)).take 3) < q

end Refine.StatelessKeygen
