import Faest.Spec.IdealCipher
import Faest.Spec.QSUF
import Faest.Spec.Laws.Perm
/-!
# The assumptions in the quantum ideal-cipher model (`ss:qicm`, `sec:qinj`, `thm:spr-qicm` and `thm:tree-qicm` of the paper)

The games are those of `QGames.lean`, `QPRP.lean` and `QSUF.lean`, with the cipher of `IdealCipher.lean`. The adversary calls the
cipher and its inverse classically or in superposition; the two kinds of call are counted apart. Calls to the random oracle are
not limited. A bound `(√a + √b)²` of the paper appears as `(1 + η) a + (1 + 1/η) b` for all `η > 0`.
-/
namespace Faest
open Prog hiding pure bind

/-- A call in superposition, as `qquery`: basis state `w` holds the call `c w`, and the answer `y` moves it to `put y w`. -/
structure SuperQ (κ n d : Nat) where
  c : Fin d → CipherQ κ n
  put : BitVec n → Fin d → Fin d
  keeps : ∀ y w, c (put y w) = c w ∧ put y (put y w) = w

inductive CQ (Q : Type) (κ n d : Nat) where
  | ask (q : Q)
  | call (c : CipherQ κ n)
  | super (s : SuperQ κ n d)

/-- The oracles `S`, and both kinds of cipher call. -/
abbrev Sig.qcipher (S : Sig) (κ n d : Nat) : Sig :=
  ⟨CQ S.Q κ n d, fun | .ask q => S.R q | .call _ => BitVec n | .super _ => Unit⟩

namespace QProg
variable {S : Sig} {κ n m d : Nat} {α : Type}

/-- Answer the cipher calls with `E`. A call in superposition permutes the basis states. -/
def given (E : Cipher κ n) : QProg (S.qcipher κ n d) m d α → QProg S m d α
  | pure a => pure a
  | unif j k => unif j fun i => given E (k i)
  | query (.ask q) k => query q fun r => given E (k r)
  | query (.call c) k => given E (k (E.answer c))
  | query (.super s) k => gate (fun i w => if w = s.put (E.answer (s.c i)) i then 1 else 0)
      (Laws.perm_short fun w => by rw [(s.keeps _ w).1, (s.keeps _ w).2]) (given E (k ()))
  | gate U h k => gate U h (given E k)
  | measure b k => measure b fun r => given E (k r)
  | qquery x put h k => qquery x put h (given E k)

variable (B : QProg (S.qcipher κ n d) m d α)

/-- At most `p` calls in superposition and `c` classical calls. -/
def Calls (p c : Nat) : Prop :=
  B.AtMost (S := S.qcipher κ n d) (fun | .super _ => true | _ => false) (fun _ => false) p ∧
  B.AtMost (S := S.qcipher κ n d) (fun | .call _ => true | _ => false) (fun _ => false) c

/-- At most `j` queries to `S` that satisfy `P`. -/
def Asks (P : S.Q → Bool) (j : Nat) : Prop :=
  B.AtMost (S := S.qcipher κ n d) (fun | .ask q => P q | _ => false) (fun _ => false) j

end QProg

/-- Exchange `a` and `b`. -/
def swap {n : Nat} (a b z : BitVec n) : BitVec n := if z = a then b else if z = b then a else z

/-- `T_{k,x,t}`: replace `E_k` by `E_k ∘ (x t)`. -/
def Cipher.swapIn {κ n : Nat} (E : Cipher κ n) (T : BitVec κ × BitVec n × BitVec n) : Cipher κ n where
  enc k z := E.enc k (if k = T.1 then swap T.2.1 T.2.2 z else z)
  dec k y := if k = T.1 then swap T.2.1 T.2.2 (E.dec k y) else E.dec k y

def Close (x y a : Rat) : Prop := x - y ≤ a ∧ y - x ≤ a

/-- `lem:avg-o2h`. The ciphers are arbitrary functions. -/
def AvgO2H : Prop := ∀ (κ n m d : Nat) (Ω : Type) (μ : Prog Sig.empty Ω) (G : Ω → Cipher κ n) (E : Cipher κ n) (ε : Rat),
  (∀ z, (μ.bind fun ω => .pure ((G ω).answer z != E.answer z)).prob ≤ ε) →
  ∀ (B : QProg ((RO m).qcipher κ n d) m d Bool) (q c : Nat), B.Calls q c →
    Close (μ.expect fun ω => probQROM (B.given (G ω))) (probQROM (B.given E))
      (if c = 0 then 8 * ε * q * q else 16 * ε * q * q + 2 * ε * c)

/-- `lem:resample`. `A` is the first phase, `D` draws the triples and the side information, and `F` continues with the whole cipher. -/
def Resample : Prop := ∀ (κ n m d : Nat) (Ω σ : Type) (A : QProg ((RO m).qcipher κ n d) m d Ω) (q c b : Nat) (K : Rat)
  (D : Ω → Prog Sig.empty (List (BitVec κ × BitVec n × BitVec n) × σ))
  (F : Ω → List (BitVec κ × BitVec n × BitVec n) × σ → Cipher κ n → QProg (RO m) m d Bool),
  A.Calls q c → (∀ ω, (D ω).Always (·.1.length ≤ b) ∧
    ∀ (i : Nat) T, ((D ω).bind fun r => .pure (r.1[i]? == some T)).prob ≤ K / (2 ^ κ * 2 ^ n * 2 ^ n)) →
  let P (T : Cipher κ n → List (BitVec κ × BitVec n × BitVec n) → Cipher κ n) := icm fun E =>
    probQROM ((A.given E).bind fun ω => (QProg.ofProg (D ω).noOracle).bind fun r => F ω r (T E r.1))
  let P₀ := P fun E _ => E
  let P₁ := P fun E l => l.foldl Cipher.swapIn E
  let rr := b * b * (8 * K * q / (2 ^ κ * 2 ^ n))
  let h := 2 * b * K * c / (2 ^ κ * 2 ^ n)
  (∀ r ≥ 0, rr ≤ r * r → Close P₀ P₁ (r + h)) ∧ ∀ η > 0, P₀ ≤ (1 + η) * P₁ + (1 + 1 / η) * rr + h

namespace Ctx
variable (C : Ctx) {d : Nat}

abbrev QAdv (S : Sig) (d : Nat) (α : Type) := QProg (S.qcipher C.P.lam 128 d) C.P.M d α

/-- Probability that `B` accepts when `O E` answers its classical queries. -/
def qicmProb {S : Sig} (B : C.QAdv S d Bool) (O : C.Ciph → (q : S.Q) → Prog C.O (S.R q)) : Rat :=
  icm fun E => probQROM ((B.given E).lift (O E))

/-- `ε₀` of `thm:mu-qicm` without its last term. -/
def qepsMu (K m b qs p c : Nat) : Rat :=
  let θ : Rat := K * qs * b / 2 ^ 128
  (32 * m * p * p + 4 * m * c + 2.02 * θ * (c + qs * b)) / 2 ^ C.P.lam + 2 * qs * b * θ ^ m / (fact (m + 1) : Rat)

/-- The value for A2 at up to `2^64` calls. -/
def qidealMu (p c : Nat) : Rat := (1.001 * C.P.lam * (p * p + c / 8) + 2 ^ 41 * p + 2 ^ 30) / 2 ^ C.P.lam

/-- The value for A2* at up to `2^64` calls. -/
def qidealTree (p c : Nat) : Rat :=
  (1.001 * (C.P.lam + 32) * (p * p + c / 8) + 2 ^ 43 * p + 2 ^ 31) / 2 ^ C.P.lam

/-- The value for A2* at `η = 0`, at up to `2^64` calls. -/
def qidealTreeZero (p c : Rat) : Rat :=
  (128 * p * p + 16 * c) / 2 ^ C.P.lam + 1 / 2 ^ (if C.P.lam = 128 then 23 else 38)

open Classical in
/-- The game `inj*`, as `injFree`. -/
noncomputable def qinjFree (B : C.QAdv C.O d (List (Block × BitVec (2 * C.P.lam)))) : Rat :=
  icm fun E => probQROM ((B.given E).bind fun l => .pure (decide (l.length ≤ C.P.L ∧ ∃ xy ∈ l, ∃ r r' : C.Key, r ≠ r' ∧
    (C.withE E).prg r xy.1 0 _ = xy.2 ∧ (C.withE E).prg r' xy.1 0 _ = xy.2)))

/-- A4 for an adversary that may depend on the cipher. -/
def qsprIdeal (B : C.Ciph → QProg C.SprSig C.P.M d (SprCall C × (Nat × Nat) × C.Key)) : Rat :=
  icm fun E => (C.withE E).advQSPR (((B E).lift (C.sprAsk E)).bind fun r => .pure (⟨r.1.1, r.1.2, r.1.3, r.1.4⟩, r.2))

/-- The calls to `new` use the vectors of the list, in order. -/
def Follows {α : Type} : QProg C.SprSig C.P.M d α → List C.Chal → Prop
  | .pure _, _ => True
  | .unif _ k, l | .measure _ k, l | .query (.ro _) k, l => ∀ r, Follows (k r) l
  | .query (.new _ δ) k, l => l.head? = some δ ∧ ∀ r, Follows (k r) l.tail
  | .gate _ _ k, l | .qquery _ _ _ k, l => Follows k l

end Ctx

/-- `thm:mu-qicm`. `rr` is `R²`. -/
def QIdealMUPerm : Prop := ForSets fun _ C => ∀ d (B : C.QAdv C.MuSig d Bool) (p c qs n b K m : Nat), B.Calls p c →
  B.Asks C.isNew qs → B.Asks (C.badNew n) 0 → B.Asks (C.longNew b) 0 → b ≤ 2 ^ 50 → 1 ≤ K → 1 ≤ m →
  let real := C.qicmProb B C.muReal
  let perm := C.qicmProb B fun _ => C.muPerm
  let ε₀ := C.qepsMu K m b qs p c + qs * b * b / 2 ^ (C.P.lam + 128)
  let rr : Rat := 9 * (qs * b) ^ 2 * K * p / 2 ^ (C.P.lam + 128)
  (∀ R ≥ 0, rr ≤ R * R → Close real perm (ε₀ + R + C.deltaK K)) ∧
  ∀ η > 0, real - (1 + η) * perm ≤ (1 + η) * ε₀ + (1 + 1 / η) * rr + C.deltaK K

/-- The multiplicative form against independent blocks, at the price `gammaHidden`, and the value `qidealMu` (`K = λ`, `m = λ / 32`). -/
def QIdealMU : Prop := ForSets fun _ C => ∀ d (B : C.QAdv C.MuSig d Bool) (p c qs n : Nat), B.Calls p c → B.Asks C.isNew qs →
  B.Asks (C.badNew n) 0 →
  let real := C.qicmProb B C.muReal
  let unif := C.qicmProb B fun _ => C.muOracle false
  (∀ (b K m : Nat) (η : Rat), B.Asks (C.longNew b) 0 → b ≤ 2 ^ 50 → qs * b * b < 2 ^ 128 → 1 ≤ K → 1 ≤ m → 0 < η →
    real ≤ (1 + η) * Ctx.gammaHidden b b qs * (unif + C.qepsMu K m b qs p c) +
      (1 + 1 / η) * (9 * (qs * b) ^ 2 * K * p / 2 ^ (C.P.lam + 128)) + C.deltaK K) ∧
  (qs ≤ 2 ^ 64 → B.Asks (C.longNew (C.P.tau * C.muBlocks)) 0 → real - (1 + 1 / 2 ^ 10) * unif ≤ C.qidealMu p c)

/-- `thm:tree-qicm` in multiplicative form, and the value `qidealTree`. Calls and cipher calls are interleaved. -/
def QIdealTree : Prop := ForSets fun _ C => ∀ d (B : C.QAdv C.TreeSig d Bool) (p c qs : Nat), B.Calls p c →
  B.Asks C.isTree qs → B.Asks C.isWideTree 0 →
  let real := C.qicmProb B C.treeRealE
  let unif := C.qicmProb B fun _ => C.treeIdeal
  let b := C.bStar
  (∀ (K m : Nat) (η : Rat), qs * b * b < 2 ^ 128 → 1 ≤ K → 1 ≤ m → 0 < η →
    let θ : Rat := K * qs * b / 2 ^ 128
    let ε := (32 * (m + 1) * p * p + 4 * (m + 1) * c + 2 * θ * (c + qs * b)) / 2 ^ C.P.lam +
      2 * qs * b * θ ^ m / (Ctx.fact (m + 1) : Rat)
    real ≤ Ctx.gammaHidden b b qs *
      ((1 + η) * (unif + ε) + (1 + 1 / η) * (8 * (qs * b) ^ 2 * K * p / 2 ^ (C.P.lam + 128))) + C.deltaK K) ∧
  (qs ≤ 2 ^ 64 → real - (1 + 1 / 2 ^ 10) * unif ≤ C.qidealTree p c)

/-- The additive form of `QIdealTree`, and the value `qidealTreeZero` (`K = λ`, `m = 3`). -/
def QIdealTreeZero : Prop := ForSets fun _ C => ∀ d (B : C.QAdv C.TreeSig d Bool) (p c qs : Nat), B.Calls p c →
  B.Asks C.isTree qs → B.Asks C.isWideTree 0 →
  let real := C.qicmProb B C.treeRealE
  let unif := C.qicmProb B fun _ => C.treeIdeal
  let b := C.bStar
  (∀ (K m : Nat) (R : Rat), qs * b * b < 2 ^ 128 → 1 ≤ K → 1 ≤ m → 0 < R →
    8 * (qs * b) ^ 2 * K * p / 2 ^ (C.P.lam + 128) ≤ R * R →
    let θ : Rat := K * qs * b / 2 ^ 128
    let ε := (32 * (m + 1) * p * p + 4 * (m + 1) * c + 2 * θ * (c + qs * b)) / 2 ^ C.P.lam +
      2 * qs * b * θ ^ m / (Ctx.fact (m + 1) : Rat)
    real - unif ≤ Ctx.gammaHidden b b qs * ((1 + R) * (1 + ε) + R * R + R) - 1 + C.deltaK K) ∧
  (qs ≤ 2 ^ 64 → p ≤ 2 ^ (if C.P.lam = 128 then 51 else if C.P.lam = 192 then 82 else 113) → c ≤ 2 ^ 90 →
    real - unif ≤ C.qidealTreeZero p c)

/-- `thm:qicm` (3): `A` makes all calls, then `k` calls the cipher. The paper has `1` in the place of `3.02`. -/
def QIdealMUFirst : Prop := ForSets fun _ C => ∀ d α (A : C.QAdv C.MuSig d α) (k : α → C.QAdv C.MuSig d Bool)
  (p c qs n b K : Nat), A.Calls 0 0 → A.Asks C.isNew qs → A.Asks (C.badNew n) 0 → A.Asks (C.longNew b) 0 →
  (∀ a, (k a).Calls p c ∧ (k a).Asks C.isNew 0) → b ≤ 2 ^ 50 → 1 ≤ K →
  let θ : Rat := K * qs * b / 2 ^ 128
  let M := 1 + min 1 (qs * b * θ) + qs * b * θ ^ 2
  let e := 32 * M * p * p + 4 * M * c + 3.02 * qs * b * θ
  Close (C.qicmProb (A.bind k) C.muReal) (C.qicmProb (A.bind k) fun _ => C.muPerm) (e / 2 ^ C.P.lam + C.deltaK K) ∧
  (K = C.P.lam → qs ≤ 2 ^ 64 → b ≤ C.P.tau * C.muBlocks → e ≤ 65 * p * p + 9 * c + 2 ^ 30)

/-- `thm:qicm` (2): single-key PRP security, with classical forward queries to the keyed oracle. -/
def QIdealPRP : Prop := ForSets fun _ C => ∀ d (B : C.QAdv C.QPrpSig d Bool) (p c : Nat), B.Calls p c →
  Close (icm fun E => (C.withE E).qPrpReal (B.given E)) (icm fun E => C.qPrpIdeal (B.given E))
    ((if c = 0 then 8 * p * p else 16 * p * p + 2 * c : Rat) / 2 ^ C.P.lam)

/-- The bound on A2 in `thm:qicm` (2). The paper has `2 qs B` in the place of `τ qs`. -/
def QIdealMUKeys : Prop := ForSets fun _ C => ∀ d (B : C.QAdv C.MuSig d Bool) (p c qs n : Nat), B.Calls p c →
  B.Asks C.isNew qs → B.Asks (C.badNew n) 0 →
  Close (C.qicmProb B C.muReal) (C.qicmProb B fun _ => C.muPerm)
    (C.P.tau * qs * (16 * p * p + 2 * c + C.P.tau * qs) / 2 ^ C.P.lam)

/-- `thm:qicm` (1), as `IdealPRG`, and against a uniform `y`, as in `advQPrg`. -/
def QIdealPRG : Prop := ForSets fun s C =>
  ∀ d (B : PK C.P → QProg (C.O.qcipher C.P.lam C.P.nx d) C.P.M d Bool) (p c : Nat), (∀ pk, (B pk).Calls p c) →
  let pr (E' E : Cipher C.P.lam C.P.nx) := probQROM
    ((QProg.ofProg { C with owf := C.owfOf s.owf.beta E'.enc }.keyGen).bind fun kp => (B kp.2).given E)
  let real := icm fun E => pr E E
  let a : Rat := (if C.P.em then 2 else 1) * (if c = 0 then 32 * p * p else 64 * p * p + 8 * c : Rat) / (3 * 2 ^ C.P.lam)
  Close real (icm fun E' => icm (pr E')) a ∧
  real - (1 + 1 / 2 ^ 100) * icm (fun E => probQROM
    ((QProg.ofProg (bits _)).bind fun x => (QProg.ofProg (bits _)).bind fun y => (B ⟨x, y⟩).given E)) ≤ a

/-- `thm:qinj` (b), with free IVs and tweaks and for A3 itself. -/
def QIdealInj : Prop := ForSets fun _ C => ∀ d (p c : Nat) (η : Rat), 0 < η →
  let b := Ctx.nblk (2 * C.P.lam)
  let a : Rat := 1.001 * ((1 + η) * (1.1 * C.P.L + b * c) + (1 + 1 / η) * (4 * p * p * b)) / 2 ^ C.P.lam
  (∀ B : C.QAdv C.O d _, B.Calls p c → C.qinjFree B ≤ a) ∧
  (C.P.em = true → ∀ B : C.QAdv C.O d (BitVec 128 × C.Mu × List (Nat × C.Com)), B.Calls p c →
    icm (fun E => (C.withE E).advQInj (B.given E)) ≤ a)

/-- `thm:qinj` (a) at `p + c` calls, with 8.1 in the place of 3.8². -/
def QIdealInjCube : Prop := ForSets fun _ C => ∀ d (p c : Nat) (η : Rat), 0 < η →
  let b := Ctx.nblk (2 * C.P.lam)
  let a : Rat := (1 + η) * (4.4 * C.P.L / 2 ^ C.P.lam) + (1 + 1 / η) * (8.1 * b * b * (p + c) ^ 3 / 2 ^ (2 * C.P.lam))
  (∀ B : C.QAdv C.O d _, B.Calls p c → C.qinjFree B ≤ a) ∧
  (C.P.em = true → ∀ B : C.QAdv C.O d (BitVec 128 × C.Mu × List (Nat × C.Com)), B.Calls p c →
    icm (fun E => (C.withE E).advQInj (B.given E)) ≤ a)

/-- `thm:spr-qicm` with `n_t = 2LD`: for counted calls, for adversaries that know the cipher, and the value of `QSufConcrete`.
Both terms have the smaller of the two denominators. -/
def QIdealSPR : Prop := ForSets fun _ C => ∀ d (qs K : Nat),
  let b := Ctx.nblk (2 * C.P.lam)
  let bound (keys : Rat) := C.deltaK K + K * qs * (2 * C.P.L * C.D) * (keys + C.D) / (2 ^ 128 - (C.D + 1) * b) ^ b
  (∀ (B : C.QAdv C.SprSig d _) (p c : Nat) (η : Rat), 0 < η → B.Calls p c → B.Asks C.isSprNew qs →
    C.qsprIdeal B.given ≤ bound ((1 + η) * (c + 1) + (1 + 1 / η) * (4 * p * p))) ∧
  ∀ B : C.Ciph → QProg C.SprSig C.P.M d _, (∀ E, (B E).AtMost C.isSprNew (fun _ => false) qs) →
    C.qsprIdeal B ≤ bound (2 ^ C.P.lam) ∧ C.qsprIdeal B ≤ (1 + 2 * C.P.lam * C.P.L * C.D * qs : Nat) / 2 ^ C.P.lam

/-- The same with `n_t = 2L`, when the vectors `I_j` are fixed before the game. -/
def QIdealSPRFixed : Prop := ForSets fun _ C => ∀ d (δs : List C.Chal) (K : Nat),
  let b := Ctx.nblk (2 * C.P.lam)
  let bound (keys : Rat) := C.deltaK K + K * δs.length * (2 * C.P.L) * (keys + C.D) / (2 ^ 128 - (C.D + 1) * b) ^ b
  (∀ (B : C.QAdv C.SprSig d _) (p c : Nat) (η : Rat), 0 < η → B.Calls p c → (∀ E, C.Follows (B.given E) δs) →
    C.qsprIdeal B.given ≤ bound ((1 + η) * (c + 1) + (1 + 1 / η) * (4 * p * p))) ∧
  ∀ B : C.Ciph → QProg C.SprSig C.P.M d _, (∀ E, C.Follows (B E) δs) → C.qsprIdeal B ≤ bound (2 ^ C.P.lam)

/-- `thm:qinj` (c): the bounds of `QIdealInjCube` and `QIdealInj` with one pair and `b` more calls, for any number of calls to `new`. -/
def QIdealSPRInj : Prop := ForSets fun _ C => ∀ d (B : C.QAdv C.SprSig d _) (p c : Nat) (η : Rat), 0 < η → B.Calls p c →
  let b := Ctx.nblk (2 * C.P.lam)
  C.qsprIdeal B.given ≤ (1 + η) * (4.4 / 2 ^ C.P.lam) + (1 + 1 / η) * (8.1 * b * b * (p + c + b) ^ 3 / 2 ^ (2 * C.P.lam)) ∧
  C.qsprIdeal B.given ≤ 1.001 * ((1 + η) * (1.1 + b * (c + b)) + (1 + 1 / η) * (4 * p * p * b)) / 2 ^ C.P.lam

end Faest
