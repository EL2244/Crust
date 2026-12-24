import Model.Lighter.Def
import Model.Problems
/-! The signing functionality of the lighter layer with a string μ that the adversary names, and the two problems, for any parameter set. -/
namespace Lighter
open Skel Sig Lean.Grind E2E Classical
open Sig.Assemble (Rq coef ofInts toq)

/-- The wide integers. -/
def wideN : Dist Int := (draws gaussLaw 0 10).map (chainVal 9 9437184)
/-- A vector of polynomials modulo q. -/
abbrev Vq := Nat → Rq
/-- SampleInBall as a table that everyone reads freely. -/
abbrev Ball := Bytes → NP Int
namespace Level
variable (Λ : Level)
def matLaw : Dist Mat := (draws (unifNat 𝐪ₙ) 0 (Λ.k * Λ.l * 256)).map fun v r c =>
  if r < Λ.k ∧ c < Λ.l then ofInts fun j => v (256 * (Λ.l * r + c) + j) else 0
def flat : Dist Vq := (draws (unifNat 𝐪ₙ) 0 Λ.d2).map fun v i => if i < Λ.k then ofInts fun j => v (256 * i + j) else 0
def mul (A : Mat) (v : Vq) (i : Nat) : Rq := sumTo Λ.l fun c => A i c * v c
/-- [A | I] v. -/
def abar (A : Mat) (v : Nat → Int) : Vq := fun i => if i < Λ.k then Λ.mul A (polysQ v) i + polysQ v (Λ.l + i) else 0
/-- The number of values of a coefficient of w_1, and w1Encode. -/
def m : Nat := (𝐪ₙ - 1) / (2 * Λ.gamma2)
def enc (w : Nat → Nat) : Bytes :=
  let b := bitlength (Λ.m - 1); tab (Λ.d2 * b / 8) fun i => sumTo Λ.d2 (fun n => w n * 2 ^ (b * n)) / 256 ^ i % 256
def chal (sb : Ball) (y : Y) : NP Int := sb ((bytesOf y).take Λ.hc)

end Level
structure Sol where
  μ : Y
  w1 : Nat → Nat
  (z r : Nat → Int)
  sh : Vq
namespace Level
variable (Λ : Level)
/-- A z − c t + r = 2 γ₂ w_1, with z and r of size at most ζ. -/
def Solves (ζ : Int) (A : Mat) (t : Vq) (c : NP Int) (x : Sol) : Prop :=
  (∀ n, n < Λ.d2 → x.w1 n < Λ.m ∧ -ζ ≤ x.r n ∧ x.r n ≤ ζ) ∧ (∀ n, n < Λ.d1 → -ζ ≤ x.z n ∧ x.z n ≤ ζ) ∧ ∀ i, i < Λ.k →
    Λ.mul A (polysQ x.z) i - toq c * t i + polysQ x.r i = ofInts fun j => 2 * Λ.gamma2 * x.w1 (256 * i + j)
noncomputable def check (ζ : Int) (sb : Ball) (A : Mat) (t : Vq) (x : Sol) : Prog Bytes Y Bool :=
  (askH (bytesOf x.μ ++ Λ.enc x.w1)).map fun y => decide (Λ.Solves ζ A t (Λ.chal sb y) x)
end Level

/-- The public choices: the rows that Sample admits, ρ from the seed, the offsets, and their ranking. -/
structure Layer extends Level where
  rows : List Row
  rho : (Nat → Nat) → Rho
  off : Mat → Nat → Nat → Nat
  rank : Mat → Vq → List Nat
/-- All rows are of this parameter set, and at most 32 offsets below 2^15 are hashed. -/
def Layer.Fit (K : Layer) : Prop := (∀ R ∈ K.rows, R.toLevel = K.toLevel) ∧ ∀ A w, (K.rank A w).length ≤ 32 ∧ ∀ ν ∈ K.rank A w, ν < 2 ^ 15

abbrev Two := NP Int × NP Int
inductive Call
  | hash (x : Bytes)
  | key
  | convert (V : Nat → Nat → Fin 256)
  | sample (row f : Nat) (xa : Nat → Nat → Int) (void : Nat → Bool)
  | opn (i a : Nat) (μ : Y) (wa : Vq)
  | test (i a : Nat) (c : Two)
  | release (i a : Nat)
inductive Ans
  | y (y : Y)
  | key (sd tt : Nat → Nat) (masked : Nat → Int)
  | ints (v : Nat → Int)
  | w (w : Vq)
  | scalars (v v' : Nat)
  | out (o : Option (Bool × Vq))
  | yes | no
def Call.isHash : Call → Nat | .hash _ => 1 | _ => 0
def Call.isSample : Call → Nat | .sample .. => 1 | _ => 0
/-- A presignature: its row, degree, nonce and the adversary's part; then ȳ and the selected pair; then the outcome of the test. -/
inductive Pre
  | fresh (R : Row) (f : Nat) (x xa : Nat → Int)
  | opened (R : Row) (x y : Nat → Int) (sel : Option Two)
  | tested (y : Nat → Int) (sel : Option Two) (c : Two) (j : Option Bool)
  | done
structure St where
  tbl : Table Bytes Y
  used : List Y
  stage : Nat
  blocks : List (Nat → Pre)
structure Key where
  s : Nat → Int
  (sd ξ : Nat → Nat)
  w : Nat → Int

namespace Row
variable (R : Row)
/-- Sums of f uniform centred residues, and ȳ. -/
def carry (f : Nat) : Dist (Nat → Int) :=
  draws ((draws (unifNat 𝐩ₙ) 0 f).map fun u => sumTo f fun h => cmod (u h) 𝐩) 0 R.d
def rounded (f : Nat) (x xa : Nat → Int) : Dist (Nat → Int) := (R.eLaw f).bind fun e => (R.carry f).map fun κ n =>
  if n < R.d then roundTo (𝐪 * R.lam n * (x n - xa n) + e n + κ n) else 0
/-- Lines 4 to 6, 8 and 9: the scalars t + E + r, and the outcome. -/
def trial (t t' : Int) : Dist ((Nat × Nat) × Option Bool) :=
  R.noiseLaw.bind fun e => (unifNat 𝐩ₙ).bind fun r => (unifNat 𝐩ₙ).map fun r' : Nat =>
    let v := ((t + e.1.getD 0 + r) % 𝐩).toNat; let v' := ((t' + e.2.getD 0 + r') % 𝐩).toNat
    ((v, v'), pick (e.1.isSome && decide (R.Admits v r)) (e.2.isSome && decide (R.Admits v' r')))
end Row

namespace Layer
variable (K : Layer) (sb : Ball) (A : Mat) (k : Key)
def tt (_ : Layer) (_ : Mat) (_ : Key) (_ : Nat) : Nat := 0
/-- The candidate ν, the points that Open hashes, and line 7. Equal points give no pair. -/
def cand (w : Vq) (ν n : Nat) : Nat :=
  ((2 * 1024 * K.m * (coef (w (n / 256)) (n % 256)).toNat + 𝐪ₙ) / (2 * 𝐪ₙ) + K.off A ν n + 512) % (1024 * K.m) / 1024
def points (μ : Y) (w : Vq) : List Bytes := (K.rank A w).map fun ν => bytesOf μ ++ K.enc (K.cand A w ν)
noncomputable def firstPair : List (NP Int) → List (NP Int) → Option Two
  | _, [] => none
  | seen, c :: l => match seen.find? fun c' => decide (K.Pairs c' c) with
    | some c' => some (c', c)
    | none => firstPair (seen ++ [c]) l
noncomputable def select (ys : List Y) : Option Two := K.firstPair [] ((ys.map (K.chal sb)).filter fun c => decide (K.Passes c))
def hashAll : List Bytes → Prog Bytes Y (List Y)
  | [] => .ret []
  | x :: l => .ask x fun y => (hashAll l).map (y :: ·)
def St.get (σ : St) (i a : Nat) : Pre := if a < 32 then (σ.blocks[i]?.map (· a)).getD .done else .done
def St.put (σ : St) (i a : Nat) (p : Pre) : St := { σ with blocks := σ.blocks.modify i fun b => setAt b a p }

/-- **The functionality.** A call that is not listed is refused and changes nothing. -/
noncomputable def step (σ : St) : Call → Dist (Ans × St)
  | .hash x => (lazy (MM.univ Y) σ.tbl x).map fun r => (.y r.1, { σ with tbl := r.2 })
  | .key => .pure (if σ.stage = 0 then
      (.key k.sd (K.tt A k) fun n => if n < K.d then k.s n - k.w n else 0, { σ with stage := 1 }) else (.no, σ))
  | .convert V => .pure (if σ.stage = 1 then (.ints fun r => if r < 86 then
      sumTo K.d (fun n => ((((V r n).val % 16 : Nat) : Int) - 8) * k.s n) + k.w (K.d + r) else 0, { σ with stage := 2 })
      else (.no, σ))
  | .sample row f xa void => match K.rows[row]? with
    | some R => if 1 ≤ f ∧ f ≤ 63 then R.blockLaw.map fun x => (.yes, { σ with blocks := σ.blocks ++
        [fun a => if void a then .done else .fresh R f (R.nonce x a) (xa a)] }) else .pure (.no, σ)
    | none => .pure (.no, σ)
  | .opn i a μ wa => match St.get σ i a with
    | .fresh R f x xa => (R.rounded f x xa).bind fun y =>
        let pts := K.points A μ fun i => K.abar A y i + wa i
        ((hashAll pts).run (lazy (MM.univ Y)) σ.tbl).map fun r => (.w (K.abar A y), St.put { σ with tbl := r.2, used := μ :: σ.used } i a
          (.opened R x y (if pts.Nodup then K.select sb r.1 else none)))
    | _ => .pure (.no, σ)
  | .test i a c => match St.get σ i a with
    | .opened R x y sel => if K.Good c then (R.trial (R.expo k.s x c.1) (R.expo k.s x c.2)).map fun r =>
        (.scalars r.1.1 r.1.2, St.put σ i a (.tested y sel c r.2)) else .pure (.no, σ)
    | _ => .pure (.no, σ)
  | .release i a => match St.get σ i a with
    | .tested y sel c j => .pure (if sel = some c then (.out (j.map fun j => (j, fun i => if i < K.l then
        polysQ y i + toq (if j then c.2 else c.1) * polysQ k.s i else 0)), St.put σ i a .done) else (.no, σ))
    | _ => .pure (.no, σ)

/-- The adversary reads the tables of ExpandA and SampleInBall freely. -/
abbrev Adv := (Rho → Mat) → Ball → Prog Call Ans Sol
end Layer

/-- What the solver draws from: the simulator of a block, for each row and degree, and the laws of the masked answers of Key. -/
structure Sims where
  sim : Row → Nat → Dist (Nat → Row.Out)
  (simW simB : Dist (Nat → Int))
end Lighter
