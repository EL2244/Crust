import Selection.Spec.Lazy
import Selection.Spec.Mqom.Ideal
/-! # Keys of `Gen` and uniform instances (`simulators:gen`) -/
namespace Selection.Mqom
open Faest
open Faest.Prog hiding pure bind
variable {P : Params} {S : Sig} {α : Type}

/-! ## Uniform instances over the base field (Definitions 1 and 2 of the specification, with `m = n`) -/

/-- `F₁₆` or `F₂` -/
structure Base (P : Params) where
  val : BitVec P.base
  deriving DecidableEq

instance : Zero (Base P) := ⟨⟨0⟩⟩
instance : Add (Base P) := ⟨fun a b => ⟨a.val ^^^ b.val⟩⟩
instance : Mul (Base P) := ⟨fun a b => ⟨.ofNat _ (pmod (clmul a.val.toNat b.val.toNat) 0x13)⟩⟩

abbrev Point (P : Params) := Vector (Base P) P.n

def Point.dot (u v : Point P) : Base P := ((List.finRange P.n).map fun c => u[c] * v[c]).sum

structure System (P : Params) where
  A : Vector (Vector (Point P) P.n) P.n
  b : Vector (Point P) P.n

/-- `(xᵀ Aᵢ x + bᵢᵀ x)ᵢ` -/
def System.eval (s : System P) (x : Point P) : Point P := .ofFn fun i =>
  Point.dot x (s.A[i].map (Point.dot · x)) + Point.dot s.b[i] x

def point : Prog S (Point P) := vec (do pure ⟨← bits P.base⟩) P.n
def system : Prog S (System P) := do pure ⟨← vec (vec point P.n) P.n, ← vec point P.n⟩

/-- The first 128 bits of the coordinates as a block. -/
def Point.head (x : Point P) : K := ⟨bvOfFn 128 fun i => (x.getD (i / P.base) 0).val.getLsbD (i % P.base)⟩

inductive UniformQ where
  | hash (t : Tag) (x : Bits)
  | guess (g : K)

/-- The hash functions, which do not depend on the instance, and the oracle for guesses. -/
abbrev UniformSig (P : Params) : Sig := ⟨UniformQ, fun | .hash t _ => BitVec (t.len P) | .guess _ => Bool⟩
abbrev HashSig (P : Params) : Sig := ⟨Tag × Bits, fun q => BitVec (q.1.len P)⟩

def uniformOracles (H : Hashes P) (x : Point P) :
    (q : UniformQ) → (won : Bool) → Prog Sig.empty ((UniformSig P).R q × Bool)
  | .hash t u, won => pure (H t u, won)
  | .guess g, won => pure (g == x.head, won || g == x.head)

def advPgowUniform (H : Hashes P) (B : System P → Point P → Prog (UniformSig P) Unit) : Rat := Prog.prob do
  let x ← point
  let s ← system
  pure (← (B s (s.eval x)).simulate (uniformOracles H x) false).2

/-- Any solution counts. -/
def advMqUniform (H : Hashes P) (B : System P → Point P → Prog (HashSig P) (Option (Point P))) : Rat := Prog.prob do
  let x ← point
  let s ← system
  let x' ← withFns (O := HashSig P) (fun q => H q.1 q.2) (B s (s.eval x))
  pure (x'.map s.eval == some (s.eval x))

/-! ## Solutions of the system in a key of `Gen` -/

def mqGame (A : PK P → Prog (O P) (Vector K 2)) : Prog (O P) Bool := do
  let (pk, _) ← gen
  let w' ← A pk
  pure ((← publicKey w' pk.seed).y == pk.y)

def advMq (H : Hashes P) (A : PK P → Prog (O P) (Vector K 2)) : Rat :=
  icm fun E => (scheme P).probOthers ((cipherIn H).fns E) (mqGame A)

/-! ## The reductions -/

def Params.mu (P : Params) : Nat := P.b / P.base

/-- The basis `1, ξ, ν, ξν` or its first half over `F₁₆`, and `1, ξ, …, ξ⁷, ν, …, ξ⁷ν` over `F₂`. -/
def basis (k : Nat) : L P := ⟨.ofNat _ (if P.base = 1 then 2 ^ k else [0x1, 0x2, 0x100, 0x200].getD k 0)⟩

/-- `φ` of section 2.1.2 of the specification, on the entries of packed equation `i`. -/
def packed (i : Nat) (entry : Fin P.n → Base P) : L P :=
  ((List.range P.mu).map fun k =>
    (if h : i * P.mu + k < P.n then lift (entry ⟨_, h⟩).val else 0) * basis k).sum

/-- The lower triangles, with the entries above the diagonal added to their mirror images, and the linear parts. -/
def System.streams (P : Params) (s : System P) : Streams 128 P.m P.ne := .ofFn fun i =>
  let triangle : List (L P) := (List.finRange P.n).flatMap fun j => ((List.finRange P.n).filter (· ≤ j)).map fun c =>
    packed i fun e => if c = j then s.A[e][j][j] else s.A[e][j][c] + s.A[e][c][j]
  let entries := triangle ++ (List.finRange P.n).map fun c => packed i fun e => s.b[e][c]
  .ofFn fun t => pack (Vector.ofFn (n := P.eta) fun u => entries.getD (t * P.eta + u) 0) 128

abbrev Table := List (Selection.Call 128 128)

section
variable (hash : (t : Tag) → Bits → Prog S (BitVec (t.len P)))

def equationKeys (seed : BitVec 256) : Prog S (Vector (BitVec 128) P.m) :=
  tabulate P.m fun i => hash .xof0 (toBits seed ++ toBits (BitVec.ofNat 16 i))

/-- A public key and the calls that expand it, unless they clash. -/
def setUp (s : System P) (y : Point P) : Prog S (Option (PK P × Table)) := do
  let seed ← bits 256
  let table := streamCalls (← equationKeys hash seed) (s.streams P)
  pure (if clashes table [] then none else some (⟨seed, .ofFn fun i => packed i (y[·])⟩, table))

def lazyFn : (q : Call) → Table → Prog S ((O P).R q × Table)
  | .enc k p, t => do let (a, t) ← coinsOnly (lazyCall (.enc k.val p.val) t); pure (⟨a⟩, t)
  | .dec k c, t => do let (a, t) ← coinsOnly (lazyCall (.dec k.val c.val) t); pure (⟨a⟩, t)
  | .hash tag x, t => do pure (← hash tag x, t)
end

def pgowUniform (A : PK P → Prog (GuessSig P) Unit) (s : System P) (y : Point P) : Prog (UniformSig P) Unit := do
  let hash t x := ask (S := UniformSig P) (.hash t x)
  let some (pk, table) ← setUp hash s y | pure ()
  let answer : (q : GuessQ) → Table → Prog (UniformSig P) ((GuessSig P).R q × Table)
    | .fn q, t => lazyFn hash q t
    | .guess g, t => do pure (← ask (S := UniformSig P) (.guess g), t)
  let _ ← (A pk).simulate answer table

def unpack (w : Vector K 2) : Point P :=
  .ofFn fun c => ⟨(if P.base * c < 128 then w[0] else w[1]).val.extractLsb' (P.base * c % 128) P.base⟩

def mqUniform (A : PK P → Prog (O P) (Vector K 2)) (s : System P) (y : Point P) : Prog (HashSig P) (Option (Point P)) := do
  let hash t x := ask (S := HashSig P) (t, x)
  let some (pk, table) ← setUp hash s y | pure none
  pure (some (unpack (← (A pk).simulate (lazyFn hash) table).1))

/-! ## Statements -/

def delta (P : Params) : Rat := P.m * choose P.ne 2 / 2 ^ 128

/-- Two keys for equations agree. -/
def keysAgree (H : Hashes P) : Rat := Prog.prob do
  let keys ← equationKeys (fun t x => pure (H t x)) (← bits 256)
  pure (!decide keys.toList.Nodup)

def UniformInstances : Prop := ∀ P (H : Hashes P),
  (∀ A, (1 - delta P) * (advPgow H A - keysAgree H) ≤ advPgowUniform H (pgowUniform A)) ∧
  (∀ A, (1 - delta P) * (advMq H A - keysAgree H) ≤ advMqUniform H (mqUniform A))

def UniformQ.isGuess : UniformQ → Bool | .guess _ => true | _ => false
def UniformQ.isHash : UniformQ → Bool | .hash .. => true | _ => false
def Call.isHash : Call → Bool | .hash .. => true | _ => false
def GuessQ.isHash : GuessQ → Bool | .fn q => q.isHash | _ => false

def UniformCalls : Prop := ∀ P s y (q : Nat),
  (∀ A : PK P → Prog (GuessSig P) Unit,
    ((∀ pk, (A pk).AtMost GuessQ.isGuess q) → (pgowUniform A s y).AtMost UniformQ.isGuess q) ∧
    ((∀ pk, (A pk).AtMost GuessQ.isHash q) → (pgowUniform A s y).AtMost UniformQ.isHash (q + P.m))) ∧
  ∀ A : PK P → Prog (O P) (Vector K 2),
    (∀ pk, (A pk).AtMost Call.isHash q) → (mqUniform A s y).AtMost (fun _ => true) (q + P.m)

/-- The function that gives the keys is uniform on the strings of 272 bits that `Gen` hashes. -/
def randomKeys (H : Hashes P) : Prog Sig.empty (Hashes P) := do
  let table ← vec (bits 128) (2 ^ 272)
  pure fun
    | .xof0, x => if x.length = 272 then table.getD (ofBits 272 x).toNat 0 else H .xof0 x
    | t, x => H t x

/-- `δ'` for such a function, and the sizes. -/
def UniformLevels : Prop := ∀ P,
  (∀ H : Hashes P, (randomKeys H).expect keysAgree ≤ choose P.m 2 / 2 ^ 128) ∧
  delta P ≤ 1 / 2 ^ 104 ∧ (choose P.m 2 : Rat) / 2 ^ 128 ≤ 1 / 2 ^ 119

/-- The uniform games count what they should: blind guesses, and no answer. -/
def UniformGames : Prop := ∀ P (H : Hashes P),
  (∀ gs : List K, gs.Nodup → advPgowUniform H (fun _ _ => do
    let _ ← mapList (β := Bool) (fun g => ask (S := UniformSig P) (.guess g)) gs) = gs.length / 2 ^ 128) ∧
  advMqUniform H (fun _ _ => pure none) = 0 ∧
  (∀ x', advMqUniform H (fun _ _ => pure (some x')) =
    1 / 2 ^ (128 + P.tail) + (1 - 1 / 2 ^ (128 + P.tail)) / 2 ^ (128 + P.tail)) ∧
  ∀ search : System P → Point P → Point P, (∀ (s : System P) x, s.eval (search s (s.eval x)) = s.eval x) →
    advMqUniform H (fun s y => pure (some (search s y))) = 1

end Selection.Mqom
