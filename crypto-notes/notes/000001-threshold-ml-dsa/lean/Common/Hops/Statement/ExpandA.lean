import Common.Hops.Game
import Common.MLDSA
import Common.OracleGames.Proof.RelayComp
import Common.Standard.Transform
/-! # ExpandA from SHAKE128

FIPS 204 computes the matrix `A` from a seed `ρ`, and reads each of its 30 entries from one stream of SHAKE128. Many proofs
take `A` as one answer of a random oracle. This file states the closer game. A random function from `(ρ, row, column)` to
1,344 bytes (eight blocks, 448 triples) stands for SHAKE128 at the inputs `ρ ‖ column ‖ row`. Honest code computes `A` from
these streams by Algorithms 32, 30 and 14 of the standard, and the adversary calls the function. `widen` turns a game with
an oracle for whole matrices into the game on streams, and the layer `narrow` turns an adversary of the game on streams
into one of the first game. `Statement/ShortStream` relates the two, and `Fips204.Streams` ties the algorithm to the standard's.

Limits. A stream with fewer than 256 values below `q` gives zeros in their place. The standard reads on, or stops with an
error after a bounded number of turns (at least 298, by its Appendix C). Code that reads on differs from this model on such
streams alone, and that step is not stated here. The bounds serve code that reads 1,344 bytes or more, since a stream of 298
triples runs out far more often. The reduction programs SHAKE128, so the results need a programmable random oracle and end
at problems with a uniform `A`. They also take it that no other honest code reads SHAKE128 at these inputs, as another
parameter set or another scheme could under the same `ρ`. -/
noncomputable section
namespace Common.ExpandA
open Classical Finset Function Hop
variable {I Q α Z : Type} {R : Q → Type} {V : Z → Type}

/-! ## The algorithm -/
/-- The first eight blocks of one output of SHAKE128. -/
abbrev Stream := Fin 1344 → Fin 256
/-- The 256 coefficients, or the 256 values, of a ring element. -/
abbrev Poly := Fin 256 → Fq
/-- An input of SHAKE128 that ExpandA reads: the seed, the row and the column. -/
abbrev Spot := Rho × Fin 6 × Fin 5
/-- Byte `e` of the triple `j`. -/
def byte (x : Stream) (j : Fin 448) (e : Fin 3) : ℕ := (x ⟨3 * j + e, by omega⟩).val
/-- The 23-bit number that CoeffFromThreeBytes (Algorithm 14) reads from the triple `j`. -/
def triple (x : Stream) (j : Fin 448) : ℕ := byte x j 0 + 2 ^ 8 * byte x j 1 + 2 ^ 16 * (byte x j 2 % 128)
/-- The triples that are accepted, in order. -/
def taken (x : Stream) : List (Fin 448) := (List.finRange 448).filter (triple x · < q)
/-- RejNTTPoly (Algorithm 30): the first 256 accepted numbers, and zeros if there are fewer. -/
def rej (x : Stream) : Poly := fun k => (Standard.accepted x)[k.val]?.getD 0
/-- BitRev8 (Algorithm 43) on the low eight bits. -/
def brv (i : ℕ) : ℕ := Standards.Fips204.BitRev8 (.ofNat 256 i)
/-- The roots of `X^256 + 1`, in the order of the standard. -/
def zeta (i : Fin 256) : Fq := 1753 ^ (2 * brv i + 1)
/-- NTT (Algorithm 41), which lists the values at the roots. -/
def ntt (w : Poly) : Poly := Standard.ntt w
/-- Its inverse (Algorithm 42). -/
def intt (a : Poly) : Poly := Standard.intt a

/-! The same functions in closed form. Proofs unfold the names to these. -/
theorem rej_form (x : Stream) (k) : rej x k = (((taken x)[k.val]?.map (triple x)).getD 0 : ℕ) :=
  Standard.Transform.accepted_eq x (triple x) (fun _ => rfl) k
theorem brv_form (i : ℕ) : brv i = ∑ b ∈ range 8, if i.testBit b then 2 ^ (7 - b) else 0 :=
  (Standard.Transform.bitRev8_eq i).trans (Standard.Transform.brv_eq i)
theorem zeta_root (i : Fin 256) : zeta i = Standard.Transform.root i := by
  rw [zeta, brv, Standard.Transform.bitRev8_eq]; rfl
theorem ntt_form (w : Poly) (i) : ntt w i = ∑ j, w j * zeta i ^ j.val := by
  rw [ntt, Standard.Transform.ntt_eq, zeta_root]; rfl
theorem intt_form (a : Poly) (j) : intt a j = 8347681 * ∑ i, a i * zeta i ^ (512 - j.val) := by
  simp only [intt, Standard.Transform.intt_eq, zeta_root]
theorem rej_fun : rej = fun x k => ((((taken x)[k.val]?.map (triple x)).getD 0 : ℕ) : Fq) := funext₂ rej_form
theorem brv_fun : brv = fun i => ∑ b ∈ range 8, if i.testBit b then 2 ^ (7 - b) else 0 := funext brv_form
theorem ntt_fun : ntt = fun w i => ∑ j, w j * zeta i ^ j.val := funext₂ ntt_form
theorem intt_fun : intt = fun a j => 8347681 * ∑ i, a i * zeta i ^ (512 - j.val) := funext₂ intt_form
/-- ExpandA (Algorithm 32), which gets each stream from `read`. The entries are returned by their coefficients. -/
def expandA (read : Spot → Prog Z V Stream) (rho : Rho) : Prog Z V Mat :=
  each 6 fun r => each 5 fun s => (fun x => intt (rej x)) <$> read (rho, r, s)
/-- The streams that do not run out. -/
abbrev Full := {x : Stream // 256 ≤ (taken x).length}
instance : Nonempty Full := ⟨⟨0, by decide +kernel⟩⟩
/-- The stream `u` with its first 256 accepted numbers set to the values of `a`. All other bits stay. -/
def fill (a : Poly) (u : Stream) : Stream := fun i =>
  let j : Fin 448 := ⟨i / 3, by omega⟩; let k := (taken u).idxOf j
  if h : k < 256 ∧ triple u j < q then
    .ofNat 256 ((a ⟨k, h.1⟩).val / 256 ^ (i.val % 3) % 256 + if i.val % 3 = 2 then 128 * ((u i).val / 128) else 0)
  else u i

/-! ## Facts on the algorithm -/
/-- The two transforms are inverse. On streams that do not run out, `fill` sets the values that RejNTTPoly reads, and the swap
`(a, u) ↦ (rej u, fill a u)` is its own inverse, so a uniform entry gives a uniform stream. Few streams run out. -/
def Facts : Prop := (LeftInverse intt ntt ∧ RightInverse intt ntt) ∧
  (∀ a (u : Full), taken (fill a u.1) = taken u.1 ∧ rej (fill a u.1) = a ∧ fill (rej u.1) (fill a u.1) = u.1) ∧
  (unif Stream).toOuterMeasure {x | (taken x).length < 256} ≤ .ofReal (1 / 2 ^ 1400)
/-- Ties to the standard: two entries of its Appendix B, two roots, and `ntt` turns the ring's product into the product by
entries. -/
def Tied : Prop := ((1753 : Fq) ^ brv 1 = 4808194 ∧ (1753 : Fq) ^ brv 255 = 7648983 ∧ zeta 0 = 1753 ∧ zeta 1 = -1753) ∧
  ∀ (a : Poly) (v : Vec 1 Fq), ntt (ringMul a v 0) = ntt a * ntt fun k => v (finProdFinEquiv (0, k))
/-- Controls: some stream runs out, has a probability above zero and makes `fill` fail, and the top bit of a triple is not
read. -/
def Needed : Prop := (∃ u : Stream, (taken u).length < 256 ∧ unif Stream u ≠ 0 ∧ rej (fill 1 u) ≠ 1) ∧
  ∀ x y : Stream, (∀ i, if i.val % 3 = 2 then (x i).val % 128 = (y i).val % 128 else x i = y i) → rej x = rej y

/-! ## The game on streams -/
/-- The adversary calls SHAKE128, or makes a call of the first game that `ok` admits. -/
inductive Ask (ok : Q → Prop) | x (p : Spot) | send (c : Q) (h : ok c)
/-- A stream, or the answer of the first game. -/
abbrev Ask.Reply (R : Q → Type) {ok : Q → Prop} : Ask ok → Type | x _ => Stream | send c _ => R c
/-- Calls of SHAKE128 are oracle calls, beside those that `o` marks. -/
def Ask.isOra (o : Q → Bool) {ok : Q → Prop} : Ask ok → Bool | x _ => true | send c _ => o c
/-- The oracles `V` of the first game, with SHAKE128 beside them. -/
abbrev With (V : Z → Type) : Spot ⊕ Z → Type := Two (fun _ => Stream) V
/-- One call of SHAKE128. -/
def shake (p : Spot) : Prog (Spot ⊕ Z) (With V) Stream := call (Sum.inl p)
/-- The game `Γ` with uniform streams as one more oracle. Its code reads its oracles through `τ`, which computes a matrix by
`expandA shake` and forwards all else. -/
def widen (Γ : Game I R α) (ok : Q → Prop) (τ : (z : Γ.Z) → Prog (Spot ⊕ Γ.Z) (With Γ.V) (Γ.V z)) :
    Game I (Ask.Reply R (ok := ok)) α :=
  .on (laws (fun _ => unif Stream) Γ.ν) ((raise (Γ.first ())).via τ)
    (fun | .x p, s => (·, s) <$> shake p | .send c _, s => (raise (Γ.host c s)).via τ) fun a s => (raise (Γ.last a s)).via τ
/-- The reduction to the first game, where `ask ρ` is the call for `A` and `read` takes the matrix from its answer. It answers
a call of SHAKE128 by two calls: it gets the matrix, draws a private stream that does not run out, and writes the entry
into that stream. It forwards all other calls. A solver gets such a stream from uniform bytes by rejection, which fails with
probability below `2^-1400` at each point. That last step is not stated here, and for a quantum solver it should cost one more
term of hiding. -/
def narrow (I : Type) (R : Q → Type) (α : Type) (ok : Q → Prop) (ask : Rho → Q) (read : (rho : Rho) → R (ask rho) → Mat) :
    Layer I (Ask.Reply R (ok := ok)) α I R α where
  σ := Unit
  Z := Spot
  V _ := Full
  ν _ := unif _
  first i := pure (i, ())
  host
    | .x p, s => .ask (.inl (ask p.1)) fun A => .ask (.inr p) fun u => .ret (fill (ntt (read p.1 A p.2.1 p.2.2)) u.1, s)
    | .send c _, s => .ask (.inl c) fun r => .ret (r, s)
  last a _ := pure a
/-- The routine by which `narrow` answers an oracle call. It reads no data. -/
def narrowAns {ok : Q → Prop} (ask : Rho → Q) (read : (rho : Rho) → R (ask rho) → Mat) (_ : Unit) :
    (x : Ask ok) → Prog (Q ⊕ Spot) (Two R fun _ => Full) (x.Reply R)
  | .x p => .ask (.inl (ask p.1)) fun A => .ask (.inr p) fun u => .ret (fill (ntt (read p.1 A p.2.1 p.2.2)) u.1)
  | .send c _ => .ask (.inl c) .ret
end Common.ExpandA
