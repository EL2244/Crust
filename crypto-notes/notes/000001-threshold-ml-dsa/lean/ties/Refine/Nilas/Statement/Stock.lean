import Refine.Nilas.Statement.GameRows
import Refine.Nilas.Statement.Bodies
import Fips204.Statement.DerivedQuantum
import Nilas.Statement.Quantum
/-!
# The game on the code, with FIPS 204 as its identity scheme

Here the calls of `ext.rs` are KeyGen, Sign and Verify of FIPS 204, under the laws that `Joins` proves of the crate's bodies
(`IsStandard`). The identity keys are ML-DSA-65 or ML-DSA-87, the two sets that a list may name. The game is that of
`Statement/Game.lean`. The term of each identity key is the chance of a forger in the standard's own game of existential forgery.
For ML-DSA-65 it is bounded in turn in the game on ideal draws. For ML-DSA-87 it stays, since `Fips204.Derived` speaks of ML-DSA-65
alone.

The standard calls two functions. `H` is a random function with 1,024 bytes at each input, since ExpandS and ExpandMask read
more than the 256 bytes of one entry of the table. A `Layout` places the four blocks of each answer at four points of the
table, one to one and onto, so all blocks are independent and uniform, and the adversary reads a block by one call. `G` is any
fixed function, such as SHAKE128, except on the 30 inputs that ExpandA of ML-DSA-65 reads for the shared seed `ρ`. There it is set
so that ExpandA gives the game's uniform matrix. The adversary gets the matrix and does not see these streams.

The standard's algorithms are its internal ones, with each loop cut at the bounds that the crate uses (`Mldsa.used`: 256 bytes for
SampleInBall, 481 for ExpandS, 336 triples for ExpandA and 1,000 passes of Sign). `Outer` carries the term to Algorithms 2 and 3.
-/
noncomputable section
namespace Refine.Nilas.Code
open Common Fips204 ShortLived Finset MeasureTheory
open Refine.Mldsa (par)

/-- Block `j` of `H(x)` lies at the point `e (x, j)`. The first block of an input that the protocol hashes lies at that input. -/
structure Layout where (e : Bytes × Fin 4 ≃ Bytes) (own : ∀ x, Hashed x → e (x, 0) = x)
/-- The 1,024 bytes of `H(x)`, from the table `h`. -/
def Layout.long (Λ : Layout) (h : Bytes → Out) (x : Bytes) : Long := fun i : Fin (4 * 256) => h (Λ.e (x, i.divNat)) i.modNat
/-- One such layout, written out. The later blocks go behind a mark of 1,953 ones and the block's number. A first block stays
at its input, unless the input has the mark, then zeros and then a block's number. Such an input takes one more zero. -/
def placed (x : Bytes) (j : Fin 4) : Bytes := let mark : Bytes := .replicate 1953 1
  if j ≠ 0 then mark ++ j.castLE (by decide) :: x
  else if mark <+: x ∧ ∃ b ∈ ((x.drop 1953).dropWhile (· = 0)).head?, b.val ≤ 3 then mark ++ 0 :: x.drop 1953 else x
abbrev Stream := Bytes → ℕ → Fin 256
/-- `G'` is `G` set at the 30 inputs for the seed of `a`, where ExpandA gives the matrix of `a`. -/
def SetAt (G G' : Stream) (a : Rho × Mat) : Prop :=
  (∃ A ∈ expandA ml65 ⟨fun _ _ => 0, G'⟩ Mldsa.used (List.ofFn a.1), toMat A = a.2) ∧
  ∀ x, (∀ s r : Fin 256, s.val < 5 → r.val < 6 → x ≠ List.ofFn a.1 ++ [s, r]) → G' x = G x
variable (Y : Setting) (G : Stream) (Λ : Layout)
/-- Outside calls that are FIPS 204 on the table's `H` and on `G` set at `ρ`. -/
structure Stock extends Outside Y where
  G' : Rho × Mat → Stream
  setAt : ∀ a, SetAt G (G' a) a
  standard : ∀ g a, IsStandard (xofOf (Λ.long fun x => g (.h x)) (G' a)) (O g a)
/-- The programs `K` compute the set `p` on the table's `H` and on `G`. The reductions run them for the keys that they hold.
KeyGen gives no key that fails the test on listed keys. -/
def Keys.Standard (K : Keys) (p : Fips204.Params) : Prop := ∀ h : Bytes → Out, let X := xofOf (Λ.long h) G
  (∀ seed, Common.fixed h (K.keygen seed) = PMF.pure (screened p (keyGenInternal p X Mldsa.used (List.ofFn seed)))) ∧
  (∀ sk m rnd, Common.fixed h (K.sign sk m rnd) = PMF.pure (signInternal p X Mldsa.used sk m (List.ofFn rnd))) ∧
  ∀ pk m σ, Common.fixed h (K.verify pk m σ) = PMF.pure (verifyInternal p X Mldsa.used pk m σ = some true)
/-- The set `p` as the standard computes it with `H := T`: KeyGen on a uniform seed, the hedged Sign and Verify. If a bound is passed,
KeyGen gives empty keys, under which nothing verifies. This is `Fips204.standard` for each set, with keys as bytes. -/
def standardAt (p : Fips204.Params) (T : Bytes → Long) : SigScheme Bytes fun _ => Long where
  PK := Bytes
  SK := Bytes
  Sig := Bytes
  keygen := do
    let seed ← sample (unif Coins); pure ((keyGenInternal p (xofOf T G) Mldsa.used (List.ofFn seed)).getD ([], []))
  sign sk m := do let rnd ← sample (unif Coins); pure (signInternal p (xofOf T G) Mldsa.used sk m (List.ofFn rnd))
  verify pk m σ := pure (verifyInternal p (xofOf T G) Mldsa.used pk m σ = some true)
/-- A forger takes the public key, calls `H` and asks for signatures. -/
abbrev Forger := Bytes → Prog (Bytes ⊕ Bytes) RealReplies (Bytes × Bytes)
/-- The chance of an existential forgery against the standard's set `p`, when `H` is a uniformly random function. -/
def againstStandard (p : Fips204.Params) (F : Forger) : ℝ :=
  (∫⁻ T, ENNReal.ofReal ((standardAt G p T).euf (Env.fixed T) F) ∂tables).toReal
/-- The chance of the same forger against ML-DSA-65 on ideal draws. -/
abbrev againstIdeal (F : Forger) : ℝ := (world G Mldsa.used).euf65 false 1000 (toIdeal false 1000 G Mldsa.used fun pk => F pk.1)

variable {Y G}
/-- The adversary of the model's game, which expands seeds by ExpandA. -/
def Stock.model {Λ : Layout} (S : Stock Y G Λ) (A : Adversary Y) : Nilas.Adversary Y.P Y.I :=
  toModel (fun a => matrixOf (S.G' a) Mldsa.used) A
/-- The forger against the standard for party `p`. It runs the model's forger, answers a call at the point `e (x, j)` by block `j`
of one call of its own at `x`, and passes each request for a signature on, with zeros in place of the coins (`blind`). -/
def forger (n p : ℕ) (B : Nilas.Adversary Y.P Y.I) : Forger := fun pk => (Nilas.toEuf Y.P Y.I n p B pk).via fun
  | .inl y => (fun (o : Long) i => o (finProdFinEquiv ((Λ.e.symm y).2, i))) <$> call (R := RealReplies) (.inl (Λ.e.symm y).1)
  | .inr m => Option.map (.replicate 32 0 ++ ·) <$> call (R := RealReplies) (.inr m)
/-- The forgeries of identity keys, MSIS if two signatures may be output, and `f` times MLWE and SelfTargetMSIS. -/
def mainTerms (G : Stream) (n U w : ℕ) (f : ℝ) (B : Nilas.Adversary Y.P Y.I) : ℝ :=
  ∑ p ∈ range n, againstStandard G (par Y.ids) (forger Λ n p B) +
    (if 1 < w then World.rom.msis65 (Nilas.toMsis Y.P Y.I n B) else 0) + f * stockTerms n U B

/-- **FIPS 204 meets the laws of the game**, so `Carried`, `Secure`, `SecureRules` and `SecureAtRows` hold for such calls. -/
def StockCalls : Prop := ∀ (Y : Setting) (G : Stream) (Λ : Layout) (S : Stock Y G Λ), Y.K.Standard G Λ (par Y.ids) →
  ∃ C : Calls Y, C.toOutside = S.toOutside ∧ C.mat = fun a => matrixOf (S.G' a) Mldsa.used
/-- At ML-DSA-65 this chance is `Fips204.realChance`. -/
def StandardIsReal : Prop := ∀ (G : Stream) (F : Forger),
  againstStandard G ml65 F = realChance false false G Mldsa.used fun pk => F pk.1
/-- A context and a message, written as the context's length in one byte, the context and the message. -/
def pairOf : Bytes → Option (Bytes × Bytes)
  | n :: y => if n.val ≤ y.length then some (y.take n.val, y.drop n.val) else none
  | [] => none
/-- The set `p` through Algorithms 1 to 3 of the standard, on such pairs. -/
def outerAt (G : Stream) (p : Fips204.Params) (T : Bytes → Long) : SigScheme Bytes fun _ => Long where
  PK := Bytes
  SK := Bytes
  Sig := Bytes
  keygen := do let seed ← sample (unif Coins); pure ((keyGen p (xofOf T G) Mldsa.used (List.ofFn seed)).getD ([], []))
  sign sk w := do
    let rnd ← sample (unif Coins)
    pure ((pairOf w).bind fun c => (Fips204.sign p (xofOf T G) Mldsa.used sk c.2 c.1 (List.ofFn rnd)).join)
  verify pk w σ := pure (∃ c ∈ pairOf w, Fips204.verify p (xofOf T G) Mldsa.used pk c.2 σ c.1 = some (some true))
/-- The forger that drops the first byte of each message, which is the zero of the pure form. -/
def outward (F : Forger) : Forger := fun pk => (fun r => (r.1.drop 1, r.2)) <$> (F pk).via fun
  | .inl y => call (R := RealReplies) (.inl y)
  | .inr m => call (R := RealReplies) (.inr (m.drop 1))
/-- **The term is one of the outer interface.** Each forger asks and forges only on a context of at most 255 bytes and a message, so it has
the same chance against ML-DSA.Sign and ML-DSA.Verify, with the same calls. -/
def Outer : Prop := ∀ (Y : Setting) (G : Stream) (Λ : Layout) (n p : ℕ) (B : Nilas.Adversary Y.P Y.I) (s : Fips204.Params),
  againstStandard G s (forger Λ n p B) =
    (∫⁻ T, ENNReal.ofReal ((outerAt G s T).euf (Env.fixed T) (outward (forger Λ n p B))) ∂tables).toReal
/-- **The code is unforgeable if ML-DSA is.** The premises and the small terms of each first bound are those of `SecureAtRows`. A
forgery against the code costs a forgery against the standard's ML-DSA for one of the `n` identity keys, or ML-DSA-65's own MSIS,
MLWE or SelfTargetMSIS. At ML-DSA-65 each forger of the standard is bounded in turn by one on ideal draws, with the terms of
`Fips204.DerivedBack` and `Fips204.DerivedBackQuantum` at its counts of calls. These terms are paid once for each key. -/
def SecureStock : Prop := ∀ (Y : Setting) (G : Stream) (Λ : Layout) (S : Stock Y G Λ) (n qS U w qI : ℕ),
  Y.Ok → Y.K.Standard G Λ (par Y.ids) → Nilas.Bounded Y.I qI →
  (∀ (A : Adversary Y) q, Counted A q qS U w → Nilas.calls Y.P n q qS w qI ≤ 2 ^ 128 → U ≤ 2 ^ 40 →
    chance S.toOutside n A ≤ ENNReal.ofReal (mainTerms Λ G n U w 1.004 (S.model A) + 1 / 2 ^ 203) + n / 2 ^ 256 ∧
    ∀ p, let F := forger Λ n p (S.model A)
      (∀ pk, (F pk).Calls (·.isLeft) (Nilas.calls Y.P n q qS w qI) ∧ (F pk).Calls (·.isRight) qS) ∧
      (Y.ids = .MlDsa65 → qS ≤ 2 ^ 64 →
        againstStandard G (par Y.ids) F ≤ againstIdeal G F + matrixFails G Mldsa.used + 1 / 2 ^ 126)) ∧
  ∀ (A : Attacker Y) (q d h N : ℕ), A.Caps Move.isOracle 1 q d h → Moves A.shadow qS U w →
    q + h + Nilas.own Y.P n qS w qI ≤ N → d ≤ q → U ≤ N → N ≤ 2 ^ 256 →
    chance S.toOutside n A.shadow ≤ ENNReal.ofReal (mainTerms Λ G n U w 1.006 (S.model A.shadow) +
      N ^ 3 / 2 ^ 506 + U * (d + 1) * N / 2 ^ 359) + n / 2 ^ 256 ∧
    ∀ p, let F := forger Λ n p (S.model A.shadow)
      Y.ids = .MlDsa65 → √(againstStandard G (par Y.ids) F) ≤
        √(againstIdeal G F + Fips204.inner G Mldsa.used q d (h + Nilas.own Y.P n qS w qI) qS) + Fips204.outer q d qS
/-- How a forger answers a call of an oracle: a point of `H` by a block of the answer that `long` reads, and else privately. -/
def byBlock {Q : Type} {R : Q → Type} {b : ℕ} (long : Bytes → Prog (Q ⊕ Nilas.Point Bytes b) (Two R Nilas.Point.Ans) Long) :
    (x : Nilas.Point Bytes b) → Prog (Q ⊕ Nilas.Point Bytes b) (Two R Nilas.Point.Ans) x.Ans
  | .h y => (fun o i => o (finProdFinEquiv ((Λ.e.symm y).2, i))) <$> long (Λ.e.symm y).1
  | x => call (R := Two R Nilas.Point.Ans) (.inr x)
/-- **Both forgers are quantum programs** around a quantum adversary of the model's game, in the sense of `Nilas.Solvers`. The
forger of the standard answers a call by one call, and the forger of ML-DSA-65 on ideal draws by two. They keep no table. -/
def ForgersSolve : Prop := ∀ (Y : Setting) (G : Stream) (Λ : Layout) (n p qI : ℕ), Nilas.Bounded Y.I qI →
  Nilas.Solves Y.P Y.I Nilas.Point.law Sum.isLeft (forger Λ n p) (fun _ : Unit => True)
    (fun _ => byBlock Λ (R := RealReplies) fun x => call (R := Two RealReplies _) (.inl (.inl x))) 1 (Nilas.perMove Y.P n qI) 2 ∧
  Nilas.Solves Y.P Y.I Nilas.Point.law Sum.isLeft (fun B => toIdeal false 1000 G Mldsa.used fun pk => forger Λ n p B pk.1)
    (fun _ : Unit => True) (fun _ => byBlock Λ (R := IdealReplies) fun x =>
      (fun (o : Out) (t : Tail) => (Fin.append o t : Long)) <$> call (R := Two IdealReplies _) (.inl (.inl (.inl x))) <*>
        call (R := Two IdealReplies _) (.inl (.inl (.inr x)))) 2 (2 * Nilas.perMove Y.P n qI) 4
/-- **The premises can be met.** The written layout is one, and for each layout, threshold, row, set and function `G` there are
such programs and calls. The programs make at most 36,008 calls: four for each of the 9,002 values of `H` that a signer of
ML-DSA-87 may read in 1,000 passes. -/
def StockLive : Prop := (∃ Λ : Layout, ∀ x j, Λ.e (x, j) = placed x j) ∧
  ∀ (Λ : Layout) (T : ℕ) (row : Row) (s : mldsa.params.Set) (G : Stream), ∃ K : Keys, let Y : Setting := ⟨T, row, K, s⟩
    K.Standard G Λ (par s) ∧ Nilas.Bounded Y.I 36008 ∧ Nonempty (Stock Y G Λ)
end Refine.Nilas.Code
