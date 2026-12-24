import Faest.Spec.Components
import Faest.Spec.IdealForgery
/-!
# Separation from single-key PRP security (`sec:musep` of the proof paper)

The games are played relative to the ideal cipher of the PRG and a further oracle, both drawn inside the game. The one-way
function is arbitrary and does not depend on them. Programs are unbounded, so the attack and the simulator are written out.
Running time is not formalised. `Brk` takes `uhash` as an input, so a reduction may simulate every hash function. For FAEST (not
FAEST-EM) the simulator may then scan `T` keys for one call to `Brk`. The paper's bound on its time is for `uhash` fixed by the IV.
-/
namespace Faest
open Prog hiding pure bind

abbrev Sig.plus (S X : Sig) : Sig := ⟨S.Q ⊕ X.Q, fun | .inl q => S.R q | .inr q => X.R q⟩

/-- A function that answers the queries of `X`. -/
abbrev Sig.Fn (X : Sig) := (q : X.Q) → X.R q

def allBits (n : Nat) : List (BitVec n) := (List.range (2 ^ n)).map (BitVec.ofNat n)

namespace Prog
variable {S X : Sig} {κ n : Nat} {α : Type}

def answer (B : Prog (S.plus X) α) (x : X.Fn) : Prog S α :=
  B.lift (S := S.plus X) fun | .inl q => ask q | .inr q => .pure (x q)

/-- Answer the cipher calls with `E` and the calls to `X` with `x`. -/
def inWorld (B : Prog ((S.plus X).cipher κ n) α) (E : Cipher κ n) (x : X.Fn) : Prog S α := (B.given E).answer x

/-- At most `t` calls to the cipher and to `X` together. -/
def Uses (B : Prog ((S.plus X).cipher κ n) α) (t : Nat) : Prop :=
  B.AtMost (S := (S.plus X).cipher κ n) (Sum.elim Sum.isRight fun _ => true) t

end Prog

namespace Ctx
variable (C : Ctx)

/-! ## Games relative to an oracle -/

/-- The law of a further oracle, which may depend on the cipher. -/
abbrev Law (X : Sig) := C.Ciph → Prog Sig.empty X.Fn
abbrev RAdv (X S : Sig) (α : Type) := C.Adv (S.plus X) α
abbrev RForger (X : Sig) := PK C.P → C.RAdv X C.WSig (Bits × Bits)

section
variable {C} {X : Sig} (D : C.Law X)

def Law.mean (f : C.Ciph → X.Fn → Rat) : Rat := icm fun E => (D E).expect (f E)

def Law.euf (det : Bool) (A : C.RForger X) : Rat :=
  D.mean fun E x => (C.withE E).advEUFWire det fun pk => (A pk).inWorld E x

def Law.prpReal (B : C.RAdv X PrpSig Bool) : Rat := D.mean fun E x => (C.withE E).prpReal (B.inWorld E x)
def Law.prpIdeal (B : C.RAdv X PrpSig Bool) : Rat := D.mean fun E x => Faest.prpIdeal (B.inWorld E x)
def Law.prp (η : Rat) (B : C.RAdv X PrpSig Bool) : Rat := max 0 (D.prpReal B - (1 + η) * D.prpIdeal B)

def Law.tree (η : Rat) (B : C.RAdv X C.TreeSig Bool) : Rat :=
  let pr (O : C.Ciph → (q : TreeQ C) → Prog C.O (C.TreeSig.R q)) := D.mean fun E x => probROM ((B.inWorld E x).lift (O E))
  max 0 (pr C.treeRealE - (1 + η) * pr fun _ => C.treeIdeal)

def Law.ow (I : PK C.P → C.RAdv X Sig.empty C.Key) : Rat := D.mean fun E x => C.advOW fun pk => (I pk).inWorld E x

noncomputable def Law.inj (J : C.RAdv X C.O (BitVec 128 × C.Mu × List (Nat × C.Com))) : Rat :=
  D.mean fun E x => (C.withE E).advInj (J.inWorld E x)
end

/-- A1: the probability that `B` accepts a public key, or a value drawn from `Y`. -/
def prgProb (Y : Prog Sig.empty (BitVec C.P.ny)) (real : Bool) (B : PK C.P → Prog Sig.empty Bool) : Rat :=
  (if real then C.keyGen.bind fun kp => B kp.2 else (bits _).bind fun x => Y.bind fun y => B ⟨x, y⟩).prob

def advPRG (Y : Prog Sig.empty (BitVec C.P.ny)) (η : Rat) (B : PK C.P → Prog Sig.empty Bool) : Rat :=
  max 0 (C.prgProb Y true B - (1 + η) * C.prgProb Y false B)

def Law.prg {C : Ctx} {X : Sig} (D : C.Law X) (Y : Prog Sig.empty (BitVec C.P.ny)) (η : Rat)
    (B : PK C.P → C.RAdv X Sig.empty Bool) : Rat :=
  let pr real := D.mean fun E x => C.prgProb Y real fun pk => (B pk).inWorld E x
  max 0 (pr true - (1 + η) * pr false)

/-- At most `Q` queries to each hash, `qs` signing queries and `t` calls to the cipher and the oracle. -/
def RBounded {X : Sig} (A : C.RForger X) (Q qs t : Nat) : Prop :=
  ∀ pk, (∀ g, (A pk).Asks (Sum.elim (WQ.isRO g) fun _ => false) Q) ∧
    (A pk).Asks (Sum.elim WQ.isSign fun _ => false) qs ∧ (A pk).Uses t

/-! ## The class of proofs -/

/-- From a forger with any further oracle, programs with that oracle against the PRP game, A0, A1 and A3. -/
structure Reduction where
  prp : {X : Sig} → C.RForger X → List (C.RAdv X PrpSig Bool)
  ow : {X : Sig} → C.RForger X → List (PK C.P → C.RAdv X Sig.empty C.Key)
  prg : {X : Sig} → C.RForger X → List (PK C.P → C.RAdv X Sig.empty Bool)
  inj : {X : Sig} → C.RForger X → List (C.RAdv X C.O (BitVec 128 × C.Mu × List (Nat × C.Com)))
  /-- the ideal law of `y` in A1 -/
  Y : Prog Sig.empty (BitVec C.P.ny)

/-- The claimed bound: the losses for the four assumptions, the statistical term, and the calls of each program. -/
structure Claim where
  (prp ow prg inj stat η : Rat)
  T : Nat

/-- The bound `Φ` holds relative to every oracle, for forgers with resources `Q`, `qs`, `t`. Its arguments are the largest
advantages among the programs for each assumption, which make at most `T` calls. -/
def RelativisesBy (R : C.Reduction) (Φ : Rat → Rat → Rat → Rat → Rat) (η : Rat) (T : Nat) (det : Bool) (Q qs t : Nat) : Prop :=
  ∀ (X : Sig) (D : C.Law X) (A : C.RForger X), C.RBounded A Q qs t →
    (∀ B ∈ R.prp A, B.Uses T) ∧ (∀ I ∈ R.ow A, ∀ pk, (I pk).Uses T) ∧ (∀ B ∈ R.prg A, ∀ pk, (B pk).Uses T) ∧
    (∀ J ∈ R.inj A, J.Uses T) ∧
    ∀ m m₀ m₁ m₃ : Rat, 0 ≤ m → 0 ≤ m₀ → 0 ≤ m₁ → 0 ≤ m₃ → (∀ B ∈ R.prp A, D.prp η B ≤ m) → (∀ I ∈ R.ow A, D.ow I ≤ m₀) →
      (∀ B ∈ R.prg A, D.prg R.Y η B ≤ m₁) → (C.P.em = true → ∀ J ∈ R.inj A, D.inj J ≤ m₃) → D.euf det A ≤ Φ m m₀ m₁ m₃

/-- The linear case: each loss multiplies one advantage. -/
def Relativises (R : C.Reduction) (c : Claim) : Bool → Nat → Nat → Nat → Prop :=
  C.RelativisesBy R (fun m m₀ m₁ m₃ => c.prp * m + c.ow * m₀ + c.prg * m₁ + (if C.P.em then c.inj * m₃ else 0) + c.stat) c.η c.T

/-- The witness starts with the key, valid keys satisfy the constraints, and the signer's polynomials match the verifier's values. -/
def Provable : Prop := (∀ x k, (C.ext x k).setWidth C.P.lam = k) ∧
  (∀ pk k, C.validKey pk k → ∀ f ∈ C.consAt pk (C.bitsToField (C.ext pk.x k)) 1, f = 0) ∧
  ∀ pk V w, let z := C.cons (signerAlg _) pk (.zipWith ([·, ·]) V w)
    z.length = (C.consAt pk w 1).length ∧ ∀ Δ, C.consAt pk (.zipWith (· + · * Δ) V w) Δ =
      List.zipWith (fun p f => (List.range 7).foldl (fun acc j => acc + p.getD j 0 * Δ ^ j) (f * Δ ^ 7)) z (C.consAt pk w 1)

/-! ## The oracle -/

/-- `⌈log₂ b⌉` for the `b` blocks that a leaf commitment reads. -/
def g : Nat := (nblk ((if C.P.em then 2 else 4) * C.P.lam) - 1).log2 + 1
def aligned (iv : Block) : Bool := iv.toNat % 2 ^ C.g == 0
/-- The first `a` bits are zero. -/
def weak (a : Nat) (r : C.Key) : Bool := r.toNat % 2 ^ a == 0

structure BrkQ (P : Params) (a : Nat) where
  s : BitVec (P.lam - a)
  uh : BitVec (3 * P.lam)
  iv : Block
  i : Nat
  y : BitVec P.ncom

abbrev BrkSig (a : Nat) : Sig := ⟨BrkQ C.P a, fun _ => Option (Option C.Key)⟩

/-- With the trapdoor and an aligned IV: the least weak key among those in `known` that has the commitment `y`. -/
def brk (a : Nat) (s : BitVec (C.P.lam - a)) (known : C.Key → Bool) (q : BrkQ C.P a) : Option (Option C.Key) :=
  if q.s = s then some (if C.aligned q.iv then (allBits _).find? fun r =>
    C.weak a r && known r && (C.leafCommit q.uh q.iv q.i r).2 == q.y else none) else none

def brkLaw (a : Nat) : C.Law (C.BrkSig a) := fun E =>
  (bits _).bind fun s => .pure ((C.withE E).brk a s fun _ => true)

/-! ## The attack -/

section
variable (a : Nat) {S : Sig}

def askBrk (q : BrkQ C.P a) : Prog (S.plus (C.BrkSig a)) (Option (Option C.Key)) :=
  ask (S := S.plus (C.BrkSig a)) (.inr q)

/-- Try every trapdoor. -/
def trapdoor : Prog (S.plus (C.BrkSig a)) (BitVec (C.P.lam - a)) := do
  let rs ← mapList (fun s => C.askBrk a ⟨s, 0, 0, 0, 0⟩) (allBits _)
  pure (.ofNat _ (rs.findIdx (·.isSome)))

/-- The signing key, from a signature and the key `r` of its hidden leaf in vector `i`. -/
def keyOfLeaf (σ : Signature C.P) (iv : Block) (uh : BitVec (3 * C.P.lam)) (i : Nat) (r : C.Key) : C.Key :=
  let δ : C.Chal := σ.ch3.setWidth _
  let keys := (C.openedKeys iv δ σ.nodes.toList).setIfInBounds (C.P.pos i (C.idx δ i)) r
  let u := (convert (C.P.d i) ((C.streams iv (C.leaves uh iv keys)).getD i [])).1
  (σ.d ^^^ (if i = 0 then 0 else σ.c.getD (i - 1) 0) ^^^ u.setWidth _).setWidth _

def message (j : Nat) : Bits := toBits (BitVec.ofNat 128 j)

def askRO {α : Type} (p : Prog C.O α) : Prog (C.WSig.plus (C.BrkSig a)) α :=
  p.lift fun q => ask (S := C.WSig.plus (C.BrkSig a)) (.inl (.ro q))

def recover (qs : Nat) (pk : PK C.P) : Prog (C.WSig.plus (C.BrkSig a)) C.Key := do
  let s ← C.trapdoor a
  let σs ← mapList (fun j => ask (S := C.WSig.plus (C.BrkSig a)) (.inl (.sign (message j)))) (List.range qs)
  let hits ← mapList (fun (b, j) => do
    let σ := Signature.read C.P (b.getD [])
    let mu ← C.askRO a (C.hash .H20 (C.z0 pk (message j)) _)
    let iv ← C.askRO a (C.hash .H4 (C.zH4 σ.ivpre mu) 128)
    let uh ← C.askRO a (C.uhash iv)
    let rs ← mapList (fun i => C.askBrk a ⟨s, uh, iv, i, σ.coms.getD i 0⟩) (List.range C.P.tau)
    pure (rs.zipIdx.filterMap fun (r, i) => r.join.map fun r => (σ, iv, uh, i, r))) σs.zipIdx
  pure ((hits.flatten.head?.map fun (σ, iv, uh, i, r) => C.keyOfLeaf σ iv uh i r).getD 0)

def attack (qs : Nat) (pk : PK C.P) : Prog (C.WSig.plus (C.BrkSig a)) (Bits × Bits) := do
  let σ ← C.askRO a (C.sign (← C.recover a qs pk) pk (message qs) 0)
  pure (message qs, (σ.map Signature.toBits).getD [])

/-- `A` is the attack, with its uses of the cipher written as calls. -/
def IsAttack (qs : Nat) (A : C.RForger (C.BrkSig a)) : Prop := ∀ E pk, (A pk).given E = (C.withE E).attack a qs pk

/-- The probability that a call has an aligned IV and a weak hidden leaf key, for uniform values. -/
def p1 : Rat := (1 - (1 - 1 / 2 ^ a) ^ C.P.tau) / 2 ^ C.g

/-! ## The simulator -/

abbrev Known := List ((C.Key × Block) × Block)

def learn (k : C.Key) : List Block → C.Known → C.Adv S C.Known
  | [], t => .pure t
  | x :: xs, t => if (t.lookup (k, x)).isSome then learn k xs t else
    .query (.inr ⟨true, k, x⟩) fun y => learn k xs (((k, x), y) :: t)

/-- The blocks that differ from `x` in the first `g` bits only. -/
def cell (x : Block) : List Block := (List.range (2 ^ C.g)).map fun j => .ofNat _ (x.toNat / 2 ^ C.g * 2 ^ C.g + j)

/-- A call under a weak key is extended to its cell, or to all blocks once half of them are known. `Brk` is answered from
the known values. -/
def simBrk (s : BitVec (C.P.lam - a)) : (q : ((S.plus (C.BrkSig a)).cipher C.P.lam 128).Q) → C.Known →
    C.Adv S (((S.plus (C.BrkSig a)).cipher C.P.lam 128).R q × C.Known)
  | .inl (.inl q), t => .query (.inl q) fun r => .pure (r, t)
  | .inl (.inr q), t => .pure ({ C with E k x := (t.lookup (k, x)).getD 0 }.brk a s
      (fun r => (t.lookup (r, ivAdd q.iv (q.i + C.P.L - 1) 0)).isSome) q, t)
  | .inr c, t => .query (.inr c) fun z =>
    if C.weak a c.key then
      let (x, y) := if c.fwd then (c.blk, z) else (z, c.blk)
      let t' := if (t.lookup (c.key, x)).isSome then t else ((c.key, x), y) :: t
      (C.learn c.key (if 2 ^ 127 < t.countP (·.1.1 == c.key) + 2 ^ C.g then allBits _ else C.cell x) t').bind fun t =>
        .pure (z, t)
    else .pure (z, t)

def unbrk {α : Type} (R : C.RAdv (C.BrkSig a) S α) : C.Adv S α :=
  (bits _).bind fun s => (R.simulate (C.simBrk a s) []).bind fun r => .pure r.1

/-- The same without any oracle: the program draws the cipher itself. -/
def free {α : Type} (R : C.RAdv (C.BrkSig a) Sig.empty α) : Prog Sig.empty α :=
  (idealCipher _ _).bind (C.unbrk a R).given

/-- The PRP bound for `T` calls in all. A search for the trapdoor that ends early leaves calls for guessing keys. -/
def prpBrk (T : Nat) : Rat := (T + (min T (2 ^ (C.P.lam - a)) : Nat) / 2) / 2 ^ C.P.lam

def epsBrk (T : Nat) : Rat := T * 2 ^ 8 / 2 ^ (C.P.lam + a)

end
end Ctx

/-- All parameter sets, with any one-way function, witness and constraints, and `1 ≤ a < λ`. -/
def ForBrk (P : ParamSet → (C : Ctx) → Nat → Prop) : Prop := ForSets fun s C =>
  ∀ owf ext (cons : {Z : Type} → Alg (GF C.P.lam) Z → PK C.P → Vector Z C.P.ell → List Z) a, 1 ≤ a → a < C.P.lam →
    P s { C with owf := owf, ext := ext, cons := cons } a

/-- Forward and inverse queries to one permutation. -/
abbrev PermSig : Sig := ⟨Bool × Block, fun _ => Block⟩

/-- `thm:musep` (a), for separate budgets. The joint budget is in `BrkHarmless`. -/
def BrkPRP : Prop := ForBrk fun _ C a => ∀ (B : C.RAdv (C.BrkSig a) PermSig Bool) (tE tB : Nat), B.Calls tE → B.Asks Sum.isRight tB →
  let pr {κ} (E x) (F : Cipher κ 128) (k) := ((B.inWorld E x).lift (S := PermSig) fun q => .pure (F.answer ⟨q.1, k, q.2⟩)).prob
  let real := (C.brkLaw a).mean fun E x => (bits _).expect (pr E x E)
  let ideal := (C.brkLaw a).mean fun E x => icm fun F : Cipher 0 128 => pr E x F 0
  real - ideal ≤ (tE + tB) / 2 ^ C.P.lam ∧ ideal - real ≤ (tE + tB) / 2 ^ C.P.lam

/-- `thm:musep` (b). -/
def BrkAttack : Prop := ForBrk fun _ C a => C.TablesOK → C.Provable → ∀ det qs, qs ≤ 2 ^ 64 →
  (∃ A, C.IsAttack a qs A ∧ C.RBounded A (qs + 2 ^ 32) qs (2 ^ (C.P.lam - a) + C.P.tau * qs + 2 * C.W) ∧
    ∀ pk, (A pk).Calls (2 * C.W) ∧ (A pk).Asks Sum.isRight (2 ^ (C.P.lam - a) + C.P.tau * qs)) ∧
  ∀ A, C.IsAttack a qs A →
    1 - Ctx.gammaHidden C.bStar C.muBlocks qs * (1 - C.p1 a) ^ qs - 1 / 2 ^ 50 ≤ (C.brkLaw a).euf det A ∧
    (20 ≤ a → 2 ^ (a + C.g) ≤ C.P.tau * qs → 0.63 < (C.brkLaw a).euf det A)

/-- `thm:musep` (b): the key found is the signing key, also when the public key says nothing about it. -/
def BrkRecovers : Prop := ForBrk fun _ C a => (∀ x k, (C.ext x k).setWidth C.P.lam = k) → ∀ det qs, qs ≤ 2 ^ 64 →
  1 - Ctx.gammaHidden C.bStar C.muBlocks qs * (1 - C.p1 a) ^ qs - 1 / 2 ^ 50 ≤ (C.brkLaw a).mean fun E x => probROM do
    let (k, pk) ← C.keyGen
    let (k', _) ← (((C.withE E).recover a qs pk).answer x).simulate ((C.withE E).wireOracles det k pk) []
    pure (k' == k)

/-- `thm:musep` (c), in queries. Other oracles `S`, such as the hash functions, are answered by any `h` that does not see the
cipher. The test `f` sees the output, the state of `h` and the whole cipher. -/
def BrkSimulated : Prop := ForBrk fun _ C a => ∀ (S : Sig) (α σ : Type) (R : C.RAdv (C.BrkSig a) S α) (T : Nat), R.Uses T →
  (C.unbrk a R).Calls (2 ^ (C.g + 1) * T) ∧
  (∀ P m, R.Asks (Sum.elim P fun _ => false) m → (C.unbrk a R).Asks P m) ∧
  ∀ (h : (q : S.Q) → σ → Prog Sig.empty (S.R q × σ)) st (f : α × σ → C.Ciph → Bool),
    let pr (E) (p : Prog S α) := ((p.simulate h st).bind fun r => .pure (f r E)).prob
    let real := (C.brkLaw a).mean fun E x => pr E (R.inWorld E x)
    let sim := icm fun E => pr E ((C.unbrk a R).given E)
    real - sim ≤ C.epsBrk a T ∧ sim - real ≤ C.epsBrk a T

/-- `cor:musep` (i) to (iii), in queries, with the PRP bound for a joint budget and for separate ones. -/
def BrkHarmless : Prop := ForBrk fun _ C a => ∀ (T : Nat) (η : Rat), 0 ≤ η →
  let D := C.brkLaw a
  (∀ B, (B.Uses T → D.prp η B ≤ C.prpBrk a T) ∧
    ∀ tE tB : Nat, B.Calls tE → B.Asks Sum.isRight tB → D.prp η B ≤ (tE + tB) / 2 ^ C.P.lam) ∧
  (∀ I, (∀ pk, (I pk).Uses T) → D.ow I ≤ C.advOW (fun pk => C.free a (I pk)) + C.epsBrk a T) ∧
  (∀ Y B, (∀ pk, (B pk).Uses T) → D.prg Y η B ≤ C.advPRG Y η (fun pk => C.free a (B pk)) + (2 + η) * C.epsBrk a T) ∧
  (C.P.em = true → ∀ J, J.Uses T → D.inj J ≤ C.ideal.inj (2 ^ (C.g + 1) * T) + C.epsBrk a T)

/-- `cor:musep` (i): the function of FAEST built from the cipher of the oracle is one-way, with the bound of `lem:owprp`. -/
def BrkOneWay : Prop := ForBrk fun s C a => C.P.em = false →
  ∀ (I : PK C.P → C.RAdv (C.BrkSig a) Sig.empty C.Key) T, (∀ pk, (I pk).Uses T) →
    let β := s.owf.beta
    (C.brkLaw a).mean (fun E x => { C with owf := C.owfOf β fun k y => (E.enc k (y.setWidth _)).setWidth _ }.advOW
      fun pk => (I pk).inWorld E x) ≤
    4 / 3 * (C.prpBrk a (T + β) + C.owKappa β * (C.prpBrk a (T + 2 * β) + Ctx.owEps0 β))

/-- The terms of a claim other than the PRP term, for values `m₀` and `m₁` of A0 and A1 without oracles. -/
def Ctx.others (C : Ctx) (a : Nat) (c : Ctx.Claim) (m₀ m₁ : Rat) : Rat :=
  let ε := C.epsBrk a c.T
  c.ow * (m₀ + ε) + c.prg * (m₁ + (2 + c.η) * ε) +
    (if C.P.em then c.inj * (C.ideal.inj (2 ^ (C.g + 1) * c.T) + ε) else 0) + c.stat

/-- `cor:musep`. Let the programs for A0 and A1, run on the attack with `Brk` simulated, have advantages `m₀` and `m₁`. Then the
other terms exceed `0.03`, or the PRP term loses about `2^λ / T`. -/
def Separation : Prop := ForBrk fun _ C a => C.TablesOK → C.Provable →
  ∀ det qs, 20 ≤ a → 2 ^ (a + C.g) ≤ C.P.tau * qs → qs ≤ 2 ^ 64 →
  let t := 2 ^ (C.P.lam - a) + C.P.tau * qs + 2 * C.W
  ∀ (R : C.Reduction) (c : Ctx.Claim), 0 ≤ c.prp → 0 ≤ c.η → C.Relativises R c det (qs + 2 ^ 32) qs t →
  ∀ A, C.IsAttack a qs A → C.RBounded A (qs + 2 ^ 32) qs t → ∀ m₀ m₁ : Rat, 0 ≤ m₀ → 0 ≤ m₁ →
    (∀ I ∈ R.ow A, C.advOW (fun pk => C.free a (I pk)) ≤ m₀) →
    (∀ B ∈ R.prg A, C.advPRG R.Y c.η (fun pk => C.free a (B pk)) ≤ m₁) →
    0.63 < c.prp * C.prpBrk a c.T + C.others a c m₀ m₁ ∧
    (C.others a c m₀ m₁ ≤ 0.03 → (c.T ≤ 2 * 2 ^ (C.P.lam - a) → 0.24 * 2 ^ a < c.prp) ∧
      ∀ tE tB : Nat, (∀ B ∈ R.prp A, B.Calls tE ∧ B.Asks Sum.isRight tB) → 0.6 * 2 ^ C.P.lam < c.prp * (tE + tB) ∧
        (tE + tB ≤ 2 * 2 ^ (C.P.lam - a) → 0.3 * 2 ^ a < c.prp))

/-- The same for bounds of any form, such as the square roots that rewinding gives. -/
def SeparationAny : Prop := ForBrk fun _ C a => C.TablesOK → C.Provable →
  ∀ det qs, 20 ≤ a → 2 ^ (a + C.g) ≤ C.P.tau * qs → qs ≤ 2 ^ 64 →
  let t := 2 ^ (C.P.lam - a) + C.P.tau * qs + 2 * C.W
  ∀ (R : C.Reduction) Φ η T, 0 ≤ η → C.RelativisesBy R Φ η T det (qs + 2 ^ 32) qs t →
  ∀ A, C.IsAttack a qs A → C.RBounded A (qs + 2 ^ 32) qs t → ∀ m₀ m₁ : Rat, 0 ≤ m₀ → 0 ≤ m₁ →
    (∀ I ∈ R.ow A, C.advOW (fun pk => C.free a (I pk)) ≤ m₀) →
    (∀ B ∈ R.prg A, C.advPRG R.Y η (fun pk => C.free a (B pk)) ≤ m₁) →
    let ε := C.epsBrk a T
    0.63 < Φ (C.prpBrk a T) (m₀ + ε) (m₁ + (2 + η) * ε) (C.ideal.inj (2 ^ (C.g + 1) * T) + ε)

/-- The budgets of the tree distinguisher that `Brk` serves. -/
def Ctx.TreeBounded (C : Ctx) {X : Sig} (a qs : Nat) (B : C.RAdv X C.TreeSig Bool) : Prop :=
  B.Uses (2 ^ (C.P.lam - a) + C.P.tau * qs) ∧ B.Asks (Sum.elim C.isTree fun _ => false) qs ∧
    B.Asks (Sum.elim C.isWideTree fun _ => false) 0

/-- Relative to one oracle, the cipher is a PRP with advantage `1.5 T / 2^λ` for all `T` at once, and A2* fails. -/
def SeparationOracle : Prop := ForBrk fun _ C a => ∀ qs, 20 ≤ a → 2 ^ (a + C.g) ≤ C.P.tau * qs → qs ≤ 2 ^ 64 →
  (∀ (T : Nat) η B, 0 ≤ η → B.Uses T → (C.brkLaw a).prp η B ≤ 1.5 * T / 2 ^ C.P.lam) ∧
  ∃ B, C.TreeBounded a qs B ∧ (∀ g, B.Asks (Sum.elim (Ctx.isTreeRO g) fun _ => false) qs) ∧
    ∀ η ≤ 1, 0.62 < (C.brkLaw a).tree η B

/-- The same for A2* as the goal. If, relative to every oracle, each tree distinguisher has `n` PRP distinguishers with `T` calls
that bound its advantage, then `ε` is large or the loss `L · n` is at least about `2^λ / T`. -/
def SeparationTree : Prop := ForBrk fun _ C a => ∀ qs, 20 ≤ a → 2 ^ (a + C.g) ≤ C.P.tau * qs → qs ≤ 2 ^ 64 →
  ∀ (L ε η η' : Rat) (n T : Nat), 0 ≤ L → 0 ≤ η → η' ≤ 1 →
    (∀ X (D : C.Law X) (B : C.RAdv X C.TreeSig Bool), B.Uses (2 ^ (C.P.lam - a) + C.P.tau * qs) →
      B.Asks (Sum.elim C.isTree fun _ => false) qs → B.Asks (Sum.elim C.isWideTree fun _ => false) 0 →
      (∀ g, B.Asks (Sum.elim (Ctx.isTreeRO g) fun _ => false) qs) →
      ∃ l : List (C.RAdv X PrpSig Bool), l.length ≤ n ∧ (∀ B' ∈ l, B'.Uses T) ∧ D.tree η' B ≤ L * (l.map (D.prp η)).sum + ε) →
    0.62 < L * n * C.prpBrk a T + ε

def Ctx.hybridClaim (C : Ctx) (η : Rat) (Q qs t : Nat) : Ctx.Claim :=
  let ρ := ((1 + η) ^ (C.P.tau * qs) * C.renyi qs) ^ C.nh
  ⟨ρ * (C.nh * (C.P.tau * qs) : Nat), ρ, 0, ρ, ρ * C.statPart Q qs, η, C.work t (3 * qs + 1)⟩

/-- The proof of `EufCmaPRP` is in the class, with a loss of about `nh · τ · qs`. -/
def HybridRelativises : Prop := ForSets fun _ C => C.TablesOK → ∀ det qs (η : Rat), 0 ≤ η →
  C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128 →
  ∃ R : C.Reduction,
    (∀ X (A : C.RForger X) E x,
      let C' := C.withE E
      let F := C'.adapt det fun pk => (A pk).inWorld E x
      (R.prp A).map (·.inWorld E x) = ((List.range C.nh).flatMap fun h => (List.range (C.P.tau * qs)).map fun J =>
        C'.prpAdv (C'.muAdv (C'.treeAdv F) h) J) ∧
      (∀ pk, (R.ow A).map (fun I => (I pk).inWorld E x) = [C'.inverterCapped F pk]) ∧
      (R.inj A).map (·.inWorld E x) = [C'.injAdv F]) ∧
    ∀ Q t, C.Relativises R (C.hybridClaim η Q qs t) det Q qs t

/-- The hybrid argument meets the hypothesis of `SeparationTree` when `ρ ≤ 2`, as for `η = 0` (`StatNumbers`), with
`nh · τ · qs` distinguishers. -/
def HybridTree : Prop := ForSets fun _ C => ∀ qs t (η : Rat), 0 ≤ η → C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128 →
  let ρ := ((1 + η) ^ (C.P.tau * qs) * C.renyi qs) ^ C.nh
  ∀ X (D : C.Law X) (B : C.RAdv X C.TreeSig Bool), B.Uses t → B.Asks (Sum.elim C.isTree fun _ => false) qs →
    ∃ l : List (C.RAdv X PrpSig Bool), l.length ≤ C.nh * (C.P.tau * qs) ∧ (∀ B' ∈ l, B'.Uses (t + 2 * qs * C.W)) ∧
      D.tree (ρ - 1) B ≤ ρ * (l.map (D.prp η)).sum

/-- The largest `a` that the size condition of `cor:musep` allows. -/
def ParamSet.sepBits : ParamSet → Nat
  | .f128s => 55 | .f128f => 57 | .f192s => 65 | .f192f => 65 | .f256s => 65 | .f256f => 66
  | .em128s => 56 | .em128f => 58 | .em192s => 66 | .em192f => 66 | .em256s => 66 | .em256f => 67

/-- The number of signatures that the attack asks for. -/
def Ctx.sepSigs (C : Ctx) (a : Nat) : Nat := (2 ^ (a + C.g) + C.P.tau - 1) / C.P.tau

/-- The size conditions hold at `sepBits` and not above it. At `λ = 128` and `2^64` signatures, the forced loss for the calls of
the attack and the signer is at least `2^44.8`. -/
def SeparationNumbers : Prop := ForSets fun s C =>
  let a := s.sepBits
  let Fits a := C.sepSigs a ≤ 2 ^ 64 ∧ (C.P.tau + C.W) * C.sepSigs a + 2 * C.W ≤ 2 ^ (C.P.lam - a)
  (20 ≤ a ∧ a < C.P.lam ∧ 2 ^ (a + C.g) ≤ C.P.tau * C.sepSigs a ∧ Fits a ∧ ¬Fits (a + 1)) ∧
  (C.P.lam = 128 → 2 ^ (64 + C.g) ≤ C.P.tau * 2 ^ 64 ∧
    2 ^ 448 ≤ (0.6 / C.prpBrk 64 (2 ^ 64 + (C.P.tau + C.W) * 2 ^ 64 + 2 * C.W)) ^ 10)

/-- The hybrid proof meets all hypotheses of `Separation` if its inverter has advantage at most `0.029`. Its loss is then within
`2^11` of the forced one. -/
def HybridNumbers : Prop := ForSets fun s C =>
  let a := s.sepBits - 1
  let qs := C.sepSigs a
  let c := C.hybridClaim 0 (qs + 2 ^ 32) qs (2 ^ (C.P.lam - a) + C.P.tau * qs + 2 * C.W)
  20 ≤ a ∧ 2 ^ (a + C.g) ≤ C.P.tau * qs ∧ qs ≤ 2 ^ 64 ∧ C.P.tau * qs * C.muBlocks ^ 2 < 2 ^ 128 ∧
    c.T ≤ 2 * 2 ^ (C.P.lam - a) ∧ C.others a c 0.029 0 ≤ 0.03 ∧ c.prp ≤ 2 ^ 11 * (0.24 * 2 ^ a)

/-- With `HybridTree` at `η = 0`, the hybrid argument meets all hypotheses of `SeparationTree`, with `ε = 0` and no assumption.
Its loss is within `2^11` of the forced one. -/
def HybridTreeNumbers : Prop := ForSets fun s C =>
  let a := s.sepBits - 1
  let qs := C.sepSigs a
  let ρ := C.renyi qs ^ C.nh
  ρ - 1 ≤ 1 ∧ ρ * (C.nh * (C.P.tau * qs) : Nat) * C.prpBrk a (2 ^ (C.P.lam - a) + C.P.tau * qs + 2 * qs * C.W) ≤ 2 ^ 11 * 0.62

/-- Without a further oracle, the same budgets give an advantage of about `2^-a` against A2*. -/
def OracleNeeded : Prop := ForSets fun s C => ∀ (D : C.Law Sig.empty) B,
  C.TreeBounded s.sepBits (C.sepSigs s.sepBits) B → D.tree (1 / 2 ^ 10) B ≤ 3 / 2 ^ s.sepBits

/-- A signature costs `W` cipher calls. -/
def SignerCalls : Prop := ForBrk fun _ C _ => ∀ (k : C.Key) (pk : PK C.P) msg (rho : C.Key), ∃ p : C.Adv C.O (Option (Signature C.P)),
  p.Calls C.W ∧ ∀ E, p.given E = (C.withE E).sign k pk msg rho

/-- A2 and A2* fail relative to the oracle, without a cipher call. Compare `IdealMU` and `IdealTree`. -/
def BrkBreaksHiding : Prop := ForBrk fun _ C a => ∀ qs ≤ 2 ^ 64,
  let pr (S) (B : C.RAdv (C.BrkSig a) S Bool) (O : C.Ciph → (q : S.Q) → Prog C.O (S.R q)) :=
    (C.brkLaw a).mean fun E x => probROM ((B.inWorld E x).lift (O E))
  let Cheap (S) (B : C.RAdv (C.BrkSig a) S Bool) (call wrong : S.Q → Bool) (ro : Tag → S.Q → Bool) :=
    B.Calls 0 ∧ B.Uses (2 ^ (C.P.lam - a) + C.P.tau * qs) ∧ B.Asks (Sum.elim call fun _ => false) qs ∧
      B.Asks (Sum.elim wrong fun _ => false) 0 ∧ ∀ g, B.Asks (Sum.elim (ro g) fun _ => false) qs
  (∃ B, Cheap C.MuSig B C.isNew (C.badNew C.muBlocks) Ctx.isMuRO ∧ 1 - (1 - C.p1 a) ^ qs ≤ pr C.MuSig B C.muReal ∧
    pr C.MuSig B (fun _ => C.muPerm) ≤ 1 / 2 ^ 50 ∧ pr C.MuSig B (fun _ => C.muOracle false) ≤ 1 / 2 ^ 50) ∧
  ∃ B, Cheap C.TreeSig B C.isTree C.isWideTree Ctx.isTreeRO ∧
    1 - Ctx.gammaHidden C.bStar C.muBlocks qs * (1 - C.p1 a) ^ qs - 1 / 2 ^ 50 ≤ pr C.TreeSig B C.treeRealE ∧
    pr C.TreeSig B (fun _ => C.treeIdeal) ≤ 1 / 2 ^ 50

/-! ## The model is the intended one -/

/-- The bound of `BrkPRP` is reached: after the search for the trapdoor, one call has advantage about `2^-a`. -/
def BrkTight : Prop := ForBrk fun _ C a => ∃ B, B.Uses (2 ^ (C.P.lam - a) + 1) ∧
  1 / 2 ^ a - 2 / 2 ^ (C.P.lam + a) ≤ (C.brkLaw a).prpReal B - (C.brkLaw a).prpIdeal B

/-- With a joint budget of `T = 2 · 2^(λ−a)` calls the advantage exceeds `T / 2^λ`. -/
def BrkJointBudget : Prop := ForBrk fun _ C a => 8 ≤ a → a + 8 ≤ C.P.lam → C.P.lam ≤ a + 120 →
  ∃ B, B.Uses (2 * 2 ^ (C.P.lam - a)) ∧ 2.2 / 2 ^ a ≤ (C.brkLaw a).prpReal B - (C.brkLaw a).prpIdeal B

/-- The attack does not evaluate the one-way function and finds nothing without `Brk`. The simulator uses neither the function
nor its constraints. -/
def BlindToF : Prop := ForBrk fun _ C a => ∀ owf ext (cons : {Z : Type} → Alg (GF C.P.lam) Z → PK C.P → Vector Z C.P.ell → List Z),
  (∀ qs pk, { C with owf := owf, ext := ext, cons := cons }.recover a qs pk = C.recover a qs pk ∧
    { C with owf := owf }.attack a qs pk = C.attack a qs pk ∧ ((C.recover a qs pk).answer fun _ => none).Always (· = 0)) ∧
  ∀ S α (R : C.RAdv (C.BrkSig a) S α), { C with owf := owf, ext := ext, cons := cons }.unbrk a R = C.unbrk a R

/-- The search of the simulator finds only keys of its table, so it can be run on the table. The program without oracles reads
`2^(g+1) T` values of its cipher, so it can draw them as needed. -/
def SimulatorLocal : Prop := ForBrk fun _ C a =>
  (∀ S s q t, ∃ z, C.simBrk (S := S) a s (.inl (.inr q)) t = .pure (z, t) ∧ ∀ r, z = some (some r) → r ∈ t.map (·.1.1)) ∧
  ∀ α (R : C.RAdv (C.BrkSig a) Sig.empty α) T, R.Uses T →
    ∃ p : C.Adv Sig.empty α, p.Calls (2 ^ (C.g + 1) * T) ∧ C.free a R = (idealCipher _ _).bind p.given

/-- The statements cover these values of `a` for FAEST itself. Its constraints are `Provable`, and so is a constant function. -/
def BrkRange : Prop := ForSets fun s C =>
  (∀ P, ForBrk P → ∀ a ∈ [1, s.sepBits, 64, C.P.lam - 1], P s C a) ∧ C.Provable ∧
    { C with owf := fun _ _ => 0, ext := fun _ k => k.setWidth _, cons := fun _ _ _ => [] }.Provable

/-- Each of the PRP game, A0 and A1 carries a bound of the class alone, and all four budgets can be used up. -/
def TermsInClass : Prop := ForSets fun _ C => ∀ T,
  ∀ c ∈ ([⟨2 ^ (C.P.lam + 1), 0, 0, 0, 0, 0, T + 1⟩, ⟨0, 1, 0, 0, 0, 0, T + 1⟩, ⟨0, 0, 4, 0, 0, 0, T + 1⟩] : List Ctx.Claim),
    C.TablesOK → ∃ R : C.Reduction, (∀ det Q qs t, C.Relativises R c det Q qs t) ∧ ∀ X (A : C.RForger X) pk,
      (∃ B ∈ R.prp A, ¬B.Uses T) ∧ (∃ I ∈ R.ow A, ¬(I pk).Uses T) ∧ (∃ B ∈ R.prg A, ¬(B pk).Uses T) ∧ ∃ J ∈ R.inj A, ¬J.Uses T

/-- The numbers are what their names say. -/
def BrkValues : Prop := ForBrk fun _ C a =>
  ((bits 128).bind fun iv => (vec (bits C.P.lam) C.P.tau).bind fun ks =>
    .pure (C.aligned iv && ks.toList.any (C.weak a))).prob = C.p1 a ∧
  C.prpBrk a (2 * 2 ^ (C.P.lam - a)) = 2.5 / 2 ^ a ∧
  (∀ T : Nat, C.prpBrk a T ≤ 1.5 * T / 2 ^ C.P.lam ∧ C.epsBrk a T * 2 ^ (C.P.lam + a) = 256 * T) ∧
  ∀ p o g i e η m₀ m₁, C.others a ⟨p, o, g, i, e, η, 0⟩ m₀ m₁ = o * m₀ + g * m₁ + (if C.P.em then i * C.ideal.inj 0 else 0) + e

/-- What the simulation adds to each term of a claim. -/
def OthersValues : Prop := ForBrk fun _ C a => ∀ η T,
  C.others a ⟨0, 1, 0, 0, 0, η, T⟩ 0 0 = C.epsBrk a T ∧ C.others a ⟨0, 0, 1, 0, 0, η, T⟩ 0 0 = (2 + η) * C.epsBrk a T ∧
  (C.P.em = true → C.others a ⟨0, 0, 0, 1, 0, η, T⟩ 0 0 = C.ideal.inj (2 ^ (C.g + 1) * T) + C.epsBrk a T)

/-- For programs that ignore the oracle, the games for A0, A1, A2* and A3 are those without it. A1 hands out a public key or a
value from `Y`. -/
def RelativeAssumptions : Prop := ForSets fun _ C =>
  (∀ X (D : C.Law X) η,
    (∀ I I', (∀ E x pk, (I pk).inWorld E x = I' pk) → D.ow I = C.advOW I') ∧
    (∀ Y B B', (∀ E x pk, (B pk).inWorld E x = B' pk) → D.prg Y η B = C.advPRG Y η B') ∧
    (∀ B (B' : C.Adv C.TreeSig Bool), (∀ E x, B.inWorld E x = B'.given E) →
      D.tree η B = max 0 (C.icmProb B' C.treeRealE - (1 + η) * C.icmProb B' fun _ => C.treeIdeal)) ∧
    ∀ J (J' : C.Adv C.O _), (∀ E x, J.inWorld E x = J'.given E) → D.inj J = icm fun E => (C.withE E).advInj (J'.given E)) ∧
  ∀ Y, C.prgProb Y true (fun pk => .pure ((allBits _).any (C.validKey pk))) = 1 ∧
    (∀ x y, C.prgProb Y false (fun pk => .pure (pk.x == x && pk.y == y)) = 1 / 2 ^ C.P.nx * (Y.bind fun z => .pure (z == y)).prob) ∧
    ∀ η B, C.prgProb Y true B - (1 + η) * C.prgProb Y false B ≤ C.advPRG Y η B ∧ (0 ≤ η → C.advPRG Y η B ≤ C.prgProb Y true B)

/-- In every game the oracle belongs to the cipher that the program calls and that the challenger uses. -/
def LinkedGames : Prop := ForSets fun _ C => ∀ X (f : C.Ciph → X.Fn) η,
  let D : C.Law X := fun E => .pure (f E)
  (∀ det A (A' : C.IForger), (∀ E pk, (A pk).inWorld E (f E) = (A' pk).given E) → D.euf det A = C.advIdeal det false A') ∧
  (∀ B (B' : C.Adv PrpSig Bool), (∀ E, B.inWorld E (f E) = B'.given E) →
    D.prpReal B = icm (fun E => (C.withE E).prpReal (B'.given E)) ∧ D.prpIdeal B = icm fun E => prpIdeal (B'.given E)) ∧
  (∀ I I', (∀ E pk, (I pk).inWorld E (f E) = I' pk) → D.ow I = C.advOW I') ∧
  (∀ Y B B', (∀ E pk, (B pk).inWorld E (f E) = B' pk) → D.prg Y η B = C.advPRG Y η B') ∧
  (∀ B (B' : C.Adv C.TreeSig Bool), (∀ E, B.inWorld E (f E) = B'.given E) →
    D.tree η B = max 0 (C.icmProb B' C.treeRealE - (1 + η) * C.icmProb B' fun _ => C.treeIdeal)) ∧
  ∀ J (J' : C.Adv C.O _), (∀ E, J.inWorld E (f E) = J'.given E) → D.inj J = icm fun E => (C.withE E).advInj (J'.given E)

/-- `Brk` answers exactly with the trapdoor, only with weak openings under aligned IVs, and whenever there is one. -/
def BrkShape : Prop := ForBrk fun _ C a =>
  (∀ E s q, let C' := C.withE E
    let Opens r := C.aligned q.iv ∧ C.weak a r ∧ (C'.leafCommit q.uh q.iv q.i r).2 = q.y
    let z := C'.brk a s (fun _ => true) q
    (z = none ↔ q.s ≠ s) ∧ (∀ r, z = some (some r) → Opens r) ∧ (z = some none → ∀ r, ¬Opens r)) ∧
  ((bits _).bind fun r => .pure (C.weak a r)).prob = 1 / 2 ^ a ∧
  ((bits _).bind fun iv => .pure (C.aligned iv)).prob = 1 / 2 ^ C.g ∧
  C.g = (if C.P.em then 1 else 2) + if C.P.lam = 128 then 0 else 1

/-- Ask `q`, `n` times. -/
def Prog.again {S : Sig} (q : S.Q) : Nat → Prog S Unit
  | 0 => .pure ()
  | n + 1 => .query q fun _ => again q n

/-- The budgets count what they name. A forger that ignores the oracle plays the game of `ForgeryIdeal`, and a distinguisher that
of `IdealPRP`. A claim without terms is not in the class. -/
def RelativeGames : Prop := ForBrk fun _ C _ =>
  (∀ X n Q qs t, let A (q) : C.RForger X := fun _ => (Prog.again q n).bind fun _ => .pure ([], [])
    (∀ x, C.RBounded (A (.inl (.inl (.ro x)))) Q qs t ↔ n ≤ Q) ∧ (∀ m, C.RBounded (A (.inl (.inl (.sign m)))) Q qs t ↔ n ≤ qs) ∧
    (∀ x (_ : X.R x), C.RBounded (A (.inl (.inr x))) Q qs t ↔ n ≤ t) ∧ ∀ c, C.RBounded (A (.inr c)) Q qs t ↔ n ≤ t) ∧
  (∀ X (D : C.Law X),
    (∀ det (A : C.RForger X) (A' : C.IForger), (∀ E x pk, (A pk).inWorld E x = (A' pk).given E) →
      D.euf det A = C.advIdeal det false A') ∧
    ∀ (B : C.RAdv X PrpSig Bool) (B' : C.Adv PrpSig Bool), (∀ E x, B.inWorld E x = B'.given E) →
      let real := icm fun E => (C.withE E).prpReal (B'.given E)
      let ideal := icm fun E => prpIdeal (B'.given E)
      D.prpReal B = real ∧ D.prpIdeal B = ideal ∧ ∀ η, D.prp η B = max 0 (real - (1 + η) * ideal)) ∧
  (C.TablesOK → C.Provable → ∀ R det T, ¬C.Relativises R ⟨0, 0, 0, 0, 1 / 2, 0, T⟩ det (2 ^ 32) 0 C.W)

end Faest
