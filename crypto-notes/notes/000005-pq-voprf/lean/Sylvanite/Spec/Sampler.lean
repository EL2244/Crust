import Sylvanite.Spec.Hash
/-!
Programs that read 64-bit words. `run` feeds them a stream, as the code does; `dist` feeds them
independent uniform words.
-/
namespace Sylvanite

inductive Sampler (α : Type) : Type
  | pure (a : α) : Sampler α
  | word (k : Word → Sampler α) : Sampler α

namespace Sampler
variable {α β : Type}

def bind : Sampler α → (α → Sampler β) → Sampler β
  | pure a, f => f a
  | word k, f => word fun w => (k w).bind f

instance : Monad Sampler where
  pure := Sampler.pure
  bind := Sampler.bind

/-- The result on the stream `s`, and what is left of the stream. -/
def run : Sampler α → (ℕ → Word) → α × (ℕ → Word)
  | pure a, s => (a, s)
  | word k, s => (k (s 0)).run fun n => s (n + 1)

/-- The law of the result on independent uniform words. -/
noncomputable def dist : Sampler α → PMF α
  | pure a => PMF.pure a
  | word k => (PMF.uniformOfFintype Word).bind fun w => (k w).dist

/-- The program reads at most `n` words. -/
inductive Reads : Sampler α → ℕ → Prop
  | pure (a n) : Reads (pure a) n
  | word (k n) : (∀ w, Reads (k w) n) → Reads (word k) (n + 1)

/-- `n` words. -/
def words : ℕ → Sampler (List Word)
  | 0 => pure []
  | n + 1 => word fun w => (words n).bind fun ws => pure (w :: ws)

/-- The value of `f` on the first word that it accepts, among at most `t` words. -/
def tries (f : Word → Option α) : ℕ → Sampler (Option α)
  | 0 => pure none
  | t + 1 => word fun w => match f w with
    | some a => pure (some a)
    | none => tries f t

/-- `n` results of `p` in order; stops at the first failure. -/
def many (p : Sampler (Option α)) : ℕ → Sampler (Option (List α))
  | 0 => pure (some [])
  | n + 1 => p.bind fun
    | none => pure none
    | some a => (many p n).bind fun r => pure (r.map (a :: ·))

/-- Tries per element before a sampler gives up. -/
def cap : ℕ := 256

/-- The low `bits` bits of a word. -/
def low (bits : ℕ) (w : Word) : ℕ := w.toNat % 2 ^ bits

/-- A value below `q`. -/
def uniform (q bits : ℕ) : Sampler (Option ℕ) :=
  tries (fun w => if low bits w < q then some (low bits w) else none) cap

/-- A value below `2 ^ logN` that is not in `v`. -/
def fresh (logN : ℕ) (v : List ℕ) : Sampler (Option ℕ) :=
  tries (fun w => if low logN w ∈ v then none else some (low logN w)) cap

/-- Adds `l` fresh values to the ascending list `v`. -/
def positionsFrom (logN : ℕ) : ℕ → List ℕ → Sampler (Option (List ℕ))
  | 0, v => pure (some v)
  | l + 1, v => (fresh logN v).bind fun
    | none => pure none
    | some c => positionsFrom logN l (v.orderedInsert (· ≤ ·) c)

/-- `l` distinct values below `2 ^ logN`, ascending. -/
def positions (logN l : ℕ) : Sampler (Option (List ℕ)) := positionsFrom logN l []

/-- The grinding test on the first word, then the positions. -/
def queries (g logN l : ℕ) : Sampler (Option (List ℕ)) :=
  word fun w => if low g w = 0 then positions logN l else pure none

/-- Entry `k < 32` of a word: bit `2k` minus bit `2k + 1`. -/
def bin1 (w : Word) (k : ℕ) : ℤ :=
  (w.getLsbD (2 * k)).toNat - (w.getLsbD (2 * k + 1)).toNat

/-- Entry `(i, j)` of the matrix with `cols` columns held in the words `s`:
byte `(i / 4) * cols + j` holds rows `4 (i / 4), …, 4 (i / 4) + 3` of column `j`. -/
def bin1Entry (s : ℕ → Word) (cols i j : ℕ) : ℤ :=
  let b := i / 4 * cols + j
  bin1 (s (b / 8)) (4 * (b % 8) + i % 4)

/-- A `Bin_1` matrix, for `rows` a multiple of 4 and `cols` a multiple of 8. -/
def bin1Matrix (rows cols : ℕ) : Sampler (Matrix (Fin rows) (Fin cols) ℤ) :=
  (words (rows / 4 * (cols / 8))).bind fun ws =>
    pure fun i j => bin1Entry (fun n => ws.getD n 0) cols i j

end Sampler

/-- The nonce passes the grinding test. -/
def Hash.grindOk (O : List Byte → Block) (tag : Word) (h : Digest) (g nonce : ℕ) : Prop :=
  Sampler.low g (Hash.stream O tag h (BitVec.ofNat 64 nonce) 0) = 0

end Sylvanite
