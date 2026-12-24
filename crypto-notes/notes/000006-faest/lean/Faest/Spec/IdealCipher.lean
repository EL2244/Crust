import Faest.Spec.Levels
/-!
# The assumptions in the ideal-cipher model (`sec:icm` and `thm:spr-icm` of the proof paper)

The cipher is an independent uniform permutation for each key. It takes the place of `E` in the games of `Games.lean`,
`PRP.lean` and `SUF.lean`, and of the cipher inside the one-way function for A0 and A1. The adversary reaches it by forward and
inverse calls, which are counted. Calls to the random oracle are not limited. Both probabilities of a distinguishing game are
averaged over the cipher, so the results do not bound `advMU` or `advTree` for a fixed cipher.
-/
namespace Faest
open Prog hiding pure bind

structure Cipher (κ n : Nat) where
  (enc dec : BitVec κ → BitVec n → BitVec n)

/-- A uniform ordering: each element is inserted at a uniform position. -/
def shuffle {α : Type} : List α → Prog Sig.empty (List α)
  | [] => .pure []
  | a :: l => (shuffle l).bind fun r => .unif l.length fun i => .pure (r.insertIdx i a)

/-- One ordering of all blocks for each key. -/
def idealCipher (κ n : Nat) : Prog Sig.empty (Cipher κ n) :=
  (vec (shuffle ((List.range (2 ^ n)).map (BitVec.ofNat n))) (2 ^ κ)).bind fun T => .pure
    { enc k x := (T.getD k.toNat []).getD x.toNat 0
      dec k y := .ofNat n ((T.getD k.toNat []).idxOf y) }

/-- The average over the cipher. -/
def icm {κ n : Nat} (f : Cipher κ n → Rat) : Rat := (idealCipher κ n).expect f

structure CipherQ (κ n : Nat) where
  fwd : Bool
  key : BitVec κ
  blk : BitVec n

def Cipher.answer {κ n : Nat} (E : Cipher κ n) (c : CipherQ κ n) : BitVec n :=
  if c.fwd then E.enc c.key c.blk else E.dec c.key c.blk

/-- The oracles `S` and the cipher. -/
abbrev Sig.cipher (S : Sig) (κ n : Nat) : Sig :=
  ⟨S.Q ⊕ CipherQ κ n, fun | .inl q => S.R q | .inr _ => BitVec n⟩

namespace Prog
variable {S : Sig} {κ n : Nat} {α : Type} (B : Prog (S.cipher κ n) α)

/-- Answer the cipher calls with `E`. -/
def given (E : Cipher κ n) : Prog S α :=
  B.lift (S := S.cipher κ n) fun | .inl q => ask q | .inr c => .pure (E.answer c)

/-- At most `p` cipher calls. -/
def Calls (p : Nat) : Prop := B.AtMost (S := S.cipher κ n) Sum.isRight p

/-- At most `p` cipher calls under the key `k`. -/
def CallsAt (k : BitVec κ) (p : Nat) : Prop := B.AtMost (S := S.cipher κ n) (Sum.elim (fun _ => false) (·.key == k)) p

/-- At most `m` queries to `S` that satisfy `P`. -/
def Asks (P : S.Q → Bool) (m : Nat) : Prop := B.AtMost (S := S.cipher κ n) (Sum.elim P fun _ => false) m

/-- At most `p` distinct keys among those of the cipher calls and those that `out` reads from the result. -/
def Keys (out : α → List (BitVec κ)) (p : Nat) : Prop :=
  (B.simulate (S := S.cipher κ n) (fun q ks => (ask q).bind fun r => .pure (r, q.elim (fun _ => ks) (·.key :: ks))) []).Always
    fun r => (out r.1 ++ r.2).eraseDups.length ≤ p

end Prog

namespace Ctx
variable (C : Ctx)

abbrev Ciph := Cipher C.P.lam 128
abbrev withE (E : C.Ciph) : Ctx := { C with E := E.enc }
/-- Adversaries with the oracles `S` and the cipher of the PRG. -/
abbrev Adv (S : Sig) (α : Type) := Prog (S.cipher C.P.lam 128) α

/-- Probability that `B` accepts when `O E` answers its queries. -/
def icmProb {S : Sig} (B : C.Adv S Bool) (O : C.Ciph → (q : S.Q) → Prog C.O (S.R q)) : Rat :=
  icm fun E => probROM ((B.given E).lift (O E))

/-- Bounds the probability that some `H₄(· ‖ μ)` is more than `K`-to-one. -/
def deltaK (K : Nat) : Rat := 2 ^ (2 * C.P.lam + 128) / (fact (K + 1) : Rat)

/-- `ε` for `p` cipher calls and `qs` challenges, each with at most `ν` hidden keys and `b` blocks in all. -/
def epsHidden (K ν b qs p : Nat) : Rat :=
  let θ : Rat := K * qs * b / 2 ^ 128
  (p * (1 + min 1 (qs * b * θ) + qs * b * θ ^ 2 + θ + 2 * ν * qs / 2 ^ 128) + qs * b * θ) / 2 ^ C.P.lam

/-- Price of replacing distinct blocks by independent ones: `qs` challenges of `b` blocks, at most `n` under one key. -/
def gammaHidden (b n qs : Nat) : Rat := 1 / (1 - (qs * b * n : Nat) / 2 ^ 128)

/-! ## A2 -/

def muReal (E : C.Ciph) : (q : MuQ C) → Prog C.O (C.MuSig.R q)
  | .ro q => (C.withE E).muOracle true (.ro q)
  | .new mu sets => (C.withE E).muOracle true (.new mu sets)

/-- The paper's world `Perm`: distinct uniform blocks for each set. -/
def muPerm : (q : MuQ C) → Prog C.O (C.MuSig.R q)
  | .ro q => ask (S := C.O) q
  | .new mu sets => do
    let ivpre ← bits 128
    let iv ← C.hash .H4 (C.zH4 ivpre mu) 128
    let blocks ← mapList (fun s => (((mapList (fun tj => ask (S := PrpSig) (ivAdd iv tj.1 tj.2)) s).simulate
      lazyPerm []).bind fun r => .pure r.1).noOracle) sets
    pure (ivpre, blocks)

/-- A call with more than `b` pairs in all. -/
def longNew (b : Nat) : MuQ C → Bool
  | .ro _ => false
  | .new _ sets => b < sets.flatten.length

/-! ## A2* -/

def treeRealE (E : C.Ciph) : (q : TreeQ C) → Prog C.O (C.TreeSig.R q)
  | .ro q => (C.withE E).treeReal (.ro q)
  | .tree mu δ => ((C.withE E).treeReal (.tree mu δ)).bind fun o => .pure ⟨o.1, o.2, o.3, o.4, o.5⟩

/-- The largest number of hidden keys in one tree. -/
def nu : Nat := C.P.Topen + C.P.tau - 1 + (if C.P.em then 1 else 2) * C.P.tau
/-- The largest number of blocks produced under them. -/
def bStar : Nat :=
  (C.P.Topen + C.P.tau - 1) * nblk (2 * C.P.lam) + nblk (10 * C.P.w)
    + C.P.tau * (nblk ((if C.P.em then 2 else 4) * C.P.lam) + nblk C.P.lhat)

/-- All that `verify` gets from the cipher: node keys, seeds and commitments, and strings in whole blocks. At the hidden
leaves these are computed from the key 0. -/
abbrev Opened := Array C.Key × List (List (C.Key × C.Com)) × List (List (BitVec (128 * nblk C.P.lhat)))

abbrev OpenSig : Sig := ⟨TreeQ C, fun | .ro _ => C.Ans | .tree _ _ => TreeOut C × C.Opened⟩

def opened (O : (q : TreeQ C) → Prog C.O (C.TreeSig.R q)) (E : C.Ciph) : (q : TreeQ C) → Prog C.O (C.OpenSig.R q)
  | .ro q => O (.ro q)
  | .tree mu δ => do
    let o ← O (.tree mu δ)
    let iv ← C.hash .H4 (C.zH4 o.ivpre mu) 128
    let uh ← C.uhash iv
    let keys := (C.withE E).openedKeys iv δ o.nodes
    let lv := (C.withE E).leaves uh iv keys
    pure (o, keys, lv, lv.zipIdx.map fun (l, i) => l.map fun sc => (C.withE E).prg sc.1 iv (i + 2 ^ 31) _)

/-! ## A0, A1, A3 and A4 -/

/-- The one-way function over a cipher with `λ`-bit keys and blocks as long as `x`. -/
def owfOf (β : Nat) (F : C.Key → BitVec C.P.nx → BitVec C.P.nx) (x : BitVec C.P.nx) (k : C.Key) : BitVec C.P.ny :=
  if C.P.em then (F (x.setWidth _) (k.setWidth _) ^^^ k.setWidth _).setWidth _
  else ofBits _ (bitsL ((List.range β).map fun b => F k (x ^^^ .ofNat _ b)))

/-- Programs for A0 and A1: the cipher has blocks as long as `x`. -/
abbrev PkAdv (α : Type) := PK C.P → Prog (Sig.empty.cipher C.P.lam C.P.nx) α

def owCipher (β : Nat) (I : C.PkAdv C.Key) : Rat :=
  icm fun E => { C with owf := C.owfOf β E.enc }.advOW fun pk => (I pk).given E

/-- In the ideal world `y` comes from an independent cipher: it is uniform, with distinct blocks. -/
def prgGap (β : Nat) (B : C.PkAdv Bool) : Rat :=
  let pr (E' E : Cipher C.P.lam C.P.nx) :=
    ({ C with owf := C.owfOf β E'.enc }.keyGen.bind fun kp => (B kp.2).given E).prob
  icm (fun E => pr E E) - icm fun E' => icm (pr E')

open Classical in
/-- A3 with the first block `iv ⊞ (t, 0)` of each pair chosen freely. -/
noncomputable def injFree (B : C.Adv C.O (List (Block × BitVec (2 * C.P.lam)))) : Rat :=
  icm fun E => probROM ((B.given E).bind fun l => .pure (decide (l.length ≤ C.P.L ∧ ∃ xy ∈ l, ∃ r r' : C.Key, r ≠ r' ∧
    (C.withE E).prg r xy.1 0 _ = xy.2 ∧ (C.withE E).prg r' xy.1 0 _ = xy.2)))

def sprAsk (E : C.Ciph) : (q : SprQ C) → Prog (C.withE E).SprSig (C.SprSig.R q)
  | .ro q => ask (S := (C.withE E).SprSig) (.ro q)
  | .new mu δ => ask (S := (C.withE E).SprSig) (.new mu δ)

def sprIdeal (B : C.Adv C.SprSig (SprCall C × (Nat × Nat) × C.Key)) : Rat :=
  icm fun E => (C.withE E).advSPR (((B.given E).lift (C.sprAsk E)).bind fun r =>
    .pure (⟨r.1.1, r.1.2, r.1.3, r.1.4⟩, r.2))

end Ctx

def ForSets (P : ParamSet → Ctx → Prop) : Prop := ∀ s T skWithX, P s (faest s T skWithX)

/-- `thm:mu-icm`, the step from distinct to independent blocks, and the value `ideal.mu` for both ideal worlds. -/
def IdealMU : Prop := ForSets fun _ C => ∀ (B : C.Adv C.MuSig Bool) p qs n, B.Calls p → B.Asks C.isNew qs →
  B.Asks (C.badNew n) 0 →
  let real := C.icmProb B C.muReal
  let perm := C.icmProb B fun _ => C.muPerm
  let unif := C.icmProb B fun _ => C.muOracle false
  (∀ b K, B.Asks (C.longNew b) 0 → 2 ≤ K →
    let ε := C.epsHidden K C.P.tau b qs p + C.deltaK K
    real - perm ≤ ε ∧ perm - real ≤ ε ∧ (qs * b * n < 2 ^ 128 → perm ≤ Ctx.gammaHidden b n qs * unif)) ∧
  (qs ≤ 2 ^ 64 → B.Asks (C.longNew (C.P.tau * C.muBlocks)) 0 →
    real - perm ≤ C.ideal.mu p ∧ perm - real ≤ C.ideal.mu p ∧ real - (1 + 1 / 2 ^ 10) * unif ≤ C.ideal.mu p)

/-- `thm:tree-icm` against independent blocks, for `p` arbitrary calls. -/
def IdealTree : Prop := ForSets fun _ C => ∀ (B : C.Adv C.TreeSig Bool) p qs K, B.Calls p → B.Asks C.isTree qs →
  B.Asks C.isWideTree 0 → 2 ≤ K → qs * C.bStar * C.muBlocks < 2 ^ 128 →
  C.icmProb B C.treeRealE ≤ Ctx.gammaHidden C.bStar C.muBlocks qs *
    (C.icmProb B (fun _ => C.treeIdeal) + C.epsHidden K C.nu C.bStar qs p) + C.deltaK K

/-- The same when the expansion of the revealed nodes is given to the adversary, and the value `ideal.tree`. -/
def IdealTreeOpened : Prop := ForSets fun _ C => ∀ (B : C.Adv C.OpenSig Bool) p qs, B.Calls p → B.Asks C.isTree qs →
  B.Asks C.isWideTree 0 →
  let real := C.icmProb B fun E => C.opened (C.treeRealE E) E
  let unif := C.icmProb B (C.opened C.treeIdeal)
  (∀ K : Nat, 2 ≤ K → qs * C.bStar * C.muBlocks < 2 ^ 128 →
    real ≤ Ctx.gammaHidden C.bStar C.muBlocks qs * (unif + C.epsHidden K C.nu C.bStar qs p +
      qs * ((if C.P.em then 1 else 2) * C.P.L + 2 * C.W * (K * C.bStar + C.nu) * qs / 2 ^ 128) / 2 ^ C.P.lam) + C.deltaK K) ∧
  (qs ≤ 2 ^ 64 → ∀ t, p ≤ t + C.W → real - (1 + 1 / 2 ^ 10) * unif ≤ C.ideal.tree t qs)

/-- Single-key PRP security. -/
def IdealPRP : Prop := ForSets fun _ C => ∀ (B : C.Adv PrpSig Bool) p, B.Calls p →
  let real := icm fun E => (C.withE E).prpReal (B.given E)
  let ideal := icm fun E => prpIdeal (B.given E)
  real - ideal ≤ C.ideal.prp p ∧ ideal - real ≤ C.ideal.prp p

/-- `thm:ow-icm`. FAEST: keys that the inverter uses or outputs. FAEST-EM: calls under `x`, and one for the output. -/
def IdealOW : Prop := ForSets fun s C => ∀ I p,
  let adv := C.owCipher s.owf.beta I
  if C.P.em then (∀ pk, (I pk).CallsAt (pk.x.setWidth _) p) → adv ≤ C.ideal.ow (p + 1)
  else (∀ pk, (I pk).Keys ([·]) p) → adv ≤ C.ideal.ow p

/-- `thm:prg-icm`. -/
def IdealPRG : Prop := ForSets fun s C => ∀ B (p : Nat),
  let d := C.prgGap s.owf.beta B
  let Within (a : Rat) := d ≤ a ∧ -d ≤ a
  if C.P.em then (∀ pk, (B pk).CallsAt (pk.x.setWidth _) p) → p < 2 ^ C.P.lam → Within (5 * p / (3 * (2 ^ C.P.lam - p)))
  else (∀ pk, (B pk).Keys (fun _ => []) p) → Within (4 * p / (3 * 2 ^ C.P.lam))

/-- `thm:inj-icm`, with free IVs and tweaks and for A3 itself. -/
def IdealInj : Prop := ForSets fun _ C => ∀ p, (∀ B, B.Calls p → C.injFree B ≤ C.ideal.inj p) ∧
  (C.P.em = true → ∀ B : C.Adv C.O (BitVec 128 × C.Mu × List (Nat × C.Com)), B.Calls p →
    icm (fun E => (C.withE E).advInj (B.given E)) ≤ C.ideal.inj p)

/-- The classical case of `thm:spr-qicm` with `n_t = 2LD`, and the number of `thm:spr-icm`. -/
def IdealSPR : Prop := ForSets fun _ C => ∀ B (p qs : Nat), B.Calls p → B.Asks C.isSprNew qs →
  let b := Ctx.nblk (2 * C.P.lam)
  (∀ K : Nat, C.sprIdeal B ≤ C.deltaK K +
    K * qs * (2 * C.P.L * C.D) * (min (p + 1) (2 ^ C.P.lam) + C.D : Nat) / (2 ^ 128 - (C.D + 1) * b) ^ b) ∧
  (qs ≤ 2 ^ 64 → C.sprIdeal B ≤ C.ideal.spr p qs)

/-! ## The model is the intended one -/

/-- Every sample is a family of permutations with their inverses. A further pair under a key with `j` fixed pairs holds with
probability `1 / (2^n − j)`, which determines the distribution. -/
def IdealCipherUniform : Prop := ∀ κ n,
  (idealCipher κ n).Always (fun E => ∀ k x, E.dec k (E.enc k x) = x ∧ E.enc k (E.dec k x) = x) ∧
  ∀ (t : List (BitVec κ × BitVec n × BitVec n)) e,
    let pr (t : List (BitVec κ × BitVec n × BitVec n)) :=
      icm fun E => if t.all fun e => E.enc e.1 e.2.1 == e.2.2 then 1 else 0
    (e :: t).Pairwise (fun a b => a.1 = b.1 → a.2.1 ≠ b.2.1 ∧ a.2.2 ≠ b.2.2) →
      pr [] = 1 ∧ pr (e :: t) * (2 ^ n - t.countP (·.1 == e.1)) = pr t

/-- The public key of FAEST is `owfOf` over AES or Rijndael. -/
def OwfShape : Prop := ForSets fun s C => C.owf = C.owfOf s.owf.beta fun k x =>
  ofBytes _ (s.owf.cipher (bytesOf k) (bytesOf x))

/-- Guessing `p` keys for one block of one call has advantage about `p / 2^λ` against A2, for `p` well below `2^128`. -/
def KeyGuessing : Prop := ForSets fun _ C => ∀ p ≤ 2 ^ C.P.lam, ∃ B : C.Adv C.MuSig Bool,
  B.Calls p ∧ B.Asks C.isNew 1 ∧ B.Asks (C.badNew 1) 0 ∧ B.Asks (C.longNew 1) 0 ∧
    p / 2 ^ C.P.lam * (1 - p / 2 ^ 128) ≤ C.icmProb B C.muReal - C.icmProb B fun _ => C.muPerm

end Faest
