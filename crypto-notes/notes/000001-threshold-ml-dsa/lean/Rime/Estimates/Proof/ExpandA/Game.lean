import Common.Hops.Proof.Eval
import Common.Standard.Transform
import Common.Tools.Prog
import Rime.Estimates.Model.Functions
import Rime.Proof.Lemmas.Gaussian.HintRing
import Rime.Proof.Lemmas.Hints.Meas
/-! # Suites 7 and 11: ExpandA on streams of SHAKE128 -/
open Common.Hop
noncomputable section
namespace Rime.Estimates.Wide
open Classical Finset Function Common
variable {I Q α Z : Type} {R : Q → Type} {V : Z → Type}

/-- Eight blocks of SHAKE128, 1,344 bytes. -/
abbrev Stream := B 1344
/-- A polynomial as 256 numbers modulo q: its coefficients, or its values under the NTT. -/
abbrev Poly := Fin 256 → Fq
/-- An input of SHAKE128 in ExpandA: ρ, the row and the column. -/
abbrev Spot := Key × Fin 6 × Fin 5
/-- Byte e of triple j of the stream, as a number. -/
def byte (x : Stream) (j : Fin 448) (e : Fin 3) : ℕ := (x ⟨3 * j + e, by omega⟩).val
/-- The number that CoeffFromThreeBytes reads from triple j of the stream. -/
def triple (x : Stream) (j : Fin 448) : ℕ := byte x j 0 + 2 ^ 8 * byte x j 1 + 2 ^ 16 * (byte x j 2 % 128)
/-- The triples whose numbers lie under q, in order. -/
def taken (x : Stream) : List (Fin 448) := (List.finRange 448).filter (triple x · < q)
/-- RejNTTPoly on the stream: the first 256 numbers under q, with zeros where the stream runs out. -/
def rej (x : Stream) : Poly := fun k => (Standard.accepted x)[k.val]?.getD 0
/-- BitRev8 (Algorithm 43) on the low eight bits. -/
def brv (i : ℕ) : ℕ := Standards.Fips204.BitRev8 (.ofNat 256 i)
/-- The root of X^256 + 1 at place i of the NTT, a power of 1753. -/
def zeta (i : Fin 256) : Fq := 1753 ^ (2 * brv i + 1)
/-- NTT (Algorithm 41), which lists the values of the polynomial at the 256 roots. -/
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
/-- ExpandA, with each of the 30 streams given by read. The matrix is kept in the coefficient domain. -/
def expandA (read : Spot → Prog Z V Stream) (rho : Key) : Prog Z V Mat :=
  each 6 fun r => each 5 fun s => (fun x => intt (rej x)) <$> read (rho, r, s)
/-- The streams that do not run out. -/
abbrev Full := {x : Stream // 256 ≤ (taken x).length}
instance : Nonempty Full := ⟨⟨0, by decide +kernel⟩⟩
/-- The stream u with its first 256 numbers under q set to the values of a. All other bits stay. -/
def fill (a : Poly) (u : Stream) : Stream := fun i =>
  let j : Fin 448 := ⟨i / 3, by omega⟩; let k := (taken u).idxOf j
  if h : k < 256 ∧ triple u j < q then
    .ofNat 256 ((a ⟨k, h.1⟩).val / 256 ^ (i.val % 3) % 256 + if i.val % 3 = 2 then 128 * ((u i).val / 128) else 0)
  else u i

/-- The adversary calls SHAKE128, or makes a call c of the earlier game that ok allows. -/
inductive Ask (ok : Q → Prop) | x (p : Spot) | send (c : Q) (h : ok c)
/-- A call of SHAKE128 returns a stream, and a call of the earlier game returns what it returns there. -/
abbrev Ask.Reply (R : Q → Type) {ok : Q → Prop} : Ask ok → Type | x _ => Stream | send c _ => R c
/-- Calls of SHAKE128 are oracle calls, and so are the calls of the earlier game that o marks. -/
def Ask.isOra (o : Q → Bool) {ok : Q → Prop} : Ask ok → Bool | x _ => true | send c _ => o c
/-- The answers of SHAKE128 at the inputs of ExpandA, beside the answers V of other oracles. -/
abbrev With (V : Z → Type) : Spot ⊕ Z → Type := Two (fun _ => Stream) V
/-- One call of SHAKE128. -/
def shake (p : Spot) : Prog (Spot ⊕ Z) (With V) Stream := call (Sum.inl p)
/-- The game Γ with SHAKE128 as a further oracle. The code of Γ reads its oracles through τ. -/
def widen (Γ : Game I R α) (ok : Q → Prop) (τ : (z : Γ.Z) → Prog (Spot ⊕ Γ.Z) (With Γ.V) (Γ.V z)) :
    Game I (Ask.Reply R (ok := ok)) α :=
  .on (laws (fun _ => unif Stream) Γ.ν) ((raise (Γ.first ())).via τ)
    (fun | .x p, s => (·, s) <$> shake p | .send c _, s => (raise (Γ.host c s)).via τ) fun a s => (raise (Γ.last a s)).via τ
/-- The layer into the earlier game, where ask ρ is the call for A. It answers a call of SHAKE128 by two calls: it asks
for the matrix, and sets a private stream to the entry's values. It forwards all other calls. -/
def narrow (I : Type) (R : Q → Type) (α : Type) (ok : Q → Prop) (ask : Key → Q) (read : (rho : Key) → R (ask rho) → Mat) :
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

/-- The inputs of a layer's private oracles that hold a matrix. For such an input it gives the seed ρ and the map from a
matrix to the answer there, and for other inputs it gives none. -/
abbrev Homes {Z : Type} (V : Z → Type) := (z : Z) → Option (Key × (Mat → V z))
/-- The private oracles of planted: streams that do not run out, and those of toDealt. -/
abbrev Side (V : Z → Type) : Spot ⊕ Z → Type := Two (fun _ => Full) V
/-- How planted answers the calls of toDealt. A matrix at a seed other than ρ₀ is computed by ExpandA from private
streams, and all other calls pass on. -/
def streamed (c : Homes V) (rho₀ : Key) : (z : Q ⊕ Z) → Prog (Q ⊕ Spot ⊕ Z) (Two R (Side V)) (Two R V z)
  | .inl y => .ask (.inl y) .ret
  | .inr z => ((c z).filter (·.1 ≠ rho₀)).elim (.ask (.inr (.inr z)) .ret) fun x =>
      x.2 <$> expandA (fun p => .ask (.inr (.inl p)) fun u => .ret u.1) x.1
/-- The 30 streams at one ρ. -/
abbrev Patch := Fin 6 → Fin 5 → Stream
/-- The private streams at ρ, read once and set to the values of A. -/
def patch (rho : Key) (A : Mat) : Prog (Q ⊕ Spot ⊕ Z) (Two R (Side V)) Patch :=
  each 6 fun r => each 5 fun s => .ask (.inr (.inl (rho, r, s))) fun u => .ret (fill (ntt (A r s)) u.1)

end Rime.Estimates.Wide
