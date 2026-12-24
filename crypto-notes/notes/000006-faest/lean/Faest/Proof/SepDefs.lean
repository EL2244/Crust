import Faest.Spec.Separation
import Faest.Proof.IdealForgeSane
import Faest.Proof.IdealTree
import Faest.Proof.Jam
/-! The separation: definitions, and the steps of the proof as propositions. -/
namespace Faest.Sep
open Prog hiding pure bind
open Ctx Ideal

structure Good (C : Ctx) : Prop where
  params : ParamsOK C.P
  lam : C.P.lam = 128 ∨ C.P.lam = 192 ∨ C.P.lam = 256
  sizes : C.P.tau ≤ 33 ∧ C.bStar ≤ 2 ^ 11 ∧ C.muBlocks ≤ 32 ∧ C.P.nmult ≤ 2 ^ 10
  zero : C.admissible 0 = true

theorem good (s : ParamSet) (T b) : Good (faest s T b) :=
  ⟨s.paramsOK, show s.params.lam = 128 ∨ s.params.lam = 192 ∨ s.params.lam = 256 by cases s <;> decide,
    show s.params.tau ≤ 33 ∧
      (s.params.Topen + s.params.tau - 1) * nblk (2 * s.params.lam) + nblk (10 * s.params.w) +
        s.params.tau * (nblk ((if s.params.em then 2 else 4) * s.params.lam) + nblk s.params.lhat) ≤ 2 ^ 11 ∧
      nblk (4 * s.params.lam) + nblk s.params.lhat + nblk (10 * s.params.w) ≤ 32 ∧ s.params.nmult ≤ 2 ^ 10 by
        cases s <;> decide, admissible_zero s T b⟩

theorem Good.withF {C : Ctx} (h : Good C) (owf ext)
    (cons : {Z : Type} → Alg (GF C.P.lam) Z → PK C.P → Vector Z C.P.ell → List Z) :
    Good { C with owf := owf, ext := ext, cons := cons } := ⟨h.1, h.2, h.3, h.4⟩

theorem Good.withE {C : Ctx} (h : Good C) (E : C.Ciph) : Good (C.withE E) := ⟨h.1, h.2, h.3, h.4⟩

theorem mem_allBits {n : Nat} (x : BitVec n) : x ∈ allBits n :=
  List.mem_map.2 ⟨x.toNat, List.mem_range.2 x.isLt, by simp⟩

theorem allBits_nodup (n) : (allBits n).Nodup := by
  rw [allBits, List.Nodup, List.pairwise_map]
  refine List.nodup_range.imp_of_mem fun ha hb hne e => hne ?_
  have := congrArg BitVec.toNat e
  rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (List.mem_range.1 ha),
    Nat.mod_eq_of_lt (List.mem_range.1 hb)] at this

theorem avg_low {n a : Nat} (h : a ≤ n) : avg (fun r : BitVec n => ind ((r.toNat % 2 ^ a == 0) = true)) = 1 / 2 ^ a := by
  rw [← avg_ind_setWidth_eq h 0]
  refine avg_congr fun r => ind_congr ?_
  rw [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth]; simp

theorem g_le {C : Ctx} (hg : Good C) : C.g ≤ 128 := by
  unfold g nblk
  rcases hg.lam with h | h | h <;> rw [h] <;> split <;> decide

theorem mapList_pure {S : Sig} {α β : Type} (f : α → β) (l : List α) : mapList (fun a => (Prog.pure (f a) : Prog S β)) l = .pure (l.map f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [mapList, ih]

variable (C : Ctx)

/-- The inputs of a leaf commitment. -/
def leafIns (iv : Block) (i : Nat) : List Block := Tree.pts iv (prgSet (i + C.P.L - 1) ((if C.P.em then 2 else 4) * C.P.lam))

/-- A commitment under a key whose inputs are unknown takes a given value rarely. -/
def Window : Prop := ∀ (T : Tab C.P.lam 128) r (uh : BitVec (3 * C.P.lam)) iv i (y : C.Com), WF T → (∀ e ∈ T, e.k = r → e.x ∉ leafIns C iv i) →
  let p := cexp T fun E => ind (((C.withE E).leafCommit uh iv i r).2 = y)
  (cnt r T ≤ 2 ^ 127 → p ≤ 2 ^ 8 / 2 ^ (2 * C.P.lam)) ∧ (cnt r T ≤ 2 ^ 64 → p ≤ 2 / 2 ^ (2 * C.P.lam))

structure Seed (P : Params) where
  r : BitVec P.lam
  iv : Block
  δ : BitVec P.nD

def seed (δ : C.Chal) : Prog Sig.empty (Seed C.P) :=
  (bits 128).bind fun iv => (bits C.P.lam).bind fun r => .pure ⟨r, iv, δ⟩

def leafKey (z : Seed C.P) (i : Nat) : C.Key := (C.fullKeys z.iv z.r).getD (C.P.pos i (C.idx z.δ i)) 0
def Narrow (δ : C.Chal) : Prop := (C.revealed δ).length ≤ C.P.Topen
def Hit (a : Nat) (z : Seed C.P) : Prop := C.aligned z.iv = true ∧ ∃ i < C.P.tau, C.weak a (leafKey C z i) = true
def Wrong (a : Nat) (uh : BitVec (3 * C.P.lam)) (z : Seed C.P) : Prop := ∃ i < C.P.tau, ∃ r, C.weak a r = true ∧
  r ≠ leafKey C z i ∧ (C.leafCommit uh z.iv i r).2 = (C.leafCommit uh z.iv i (leafKey C z i)).2

/-- Some tree hides a weak leaf. -/
def SomeHit (a : Nat) : Prop := ∀ δs : List C.Chal, (∀ δ ∈ δs, Narrow C δ) → δs.length ≤ 2 ^ 64 →
  icm (fun E => (mapList (seed C) δs).expect fun zs => ind (∀ z ∈ zs, ¬Hit (C.withE E) a z)) ≤
    gammaHidden C.bStar C.muBlocks δs.length * (1 - C.p1 a) ^ δs.length + 1 / 2 ^ 60

def RarelyWrong (a : Nat) : Prop := ∀ (uh : BitVec (3 * C.P.lam)) (z : Seed C.P),
  icm (fun E => ind (Wrong (C.withE E) a uh z)) ≤ C.P.tau * 2 / 2 ^ (C.P.lam + a)

/-- The law of the challenge of a signature. -/
def pick : Nat → Prog Sig.empty C.Chal
  | 0 => .pure 0
  | n + 1 => (bits C.P.lam).bind fun ch => if C.admissible ch then .pure (ch.setWidth _) else pick n

/-- The fields of a signature made from `z`. -/
structure Shape (k : C.Key) (pk : PK C.P) (σ : Signature C.P) (z : Seed C.P) (uh : BitVec (3 * C.P.lam)) : Prop where
  chal : z.δ = σ.ch3.setWidth _
  narrow : Narrow C z.δ
  coms : ∀ i < C.P.tau, σ.coms.getD i 0 = (C.leafCommit uh z.iv i (leafKey C z i)).2
  nodes : σ.nodes = Vector.ofFn fun t => ((C.revealed z.δ).map fun α => (C.fullKeys z.iv z.r).getD α 0).getD t 0
  c : σ.c = (C.signerPre (C.streams z.iv (C.leaves uh z.iv (C.fullKeys z.iv z.r))) 0).c
  d : σ.d = C.ext pk.x k ^^^ (C.signerPre (C.streams z.iv (C.leaves uh z.iv (C.fullKeys z.iv z.r))) 0).u

def Made (k : C.Key) (pk : PK C.P) (c : Cache C.P.M) (msg : Bits) (b : Option Bits) (z : Seed C.P) : Prop :=
  (b = none ∧ C.Jammed (10 * C.P.lam + 64) c) ∨ ∃ σ mu uh, b = some σ.toBits ∧
    evalIn c (C.hash .H20 (C.z0 pk msg) (2 * C.P.lam)) = some mu ∧ evalIn c (C.hash .H4 (C.zH4 σ.ivpre mu) 128) = some z.iv ∧
    evalIn c (C.uhash z.iv) = some uh ∧ Shape C k pk σ z uh

def enc0 (iv : Block) : Query := ⟨.H0, toBits iv⟩
def uhOf (H : Block → C.Ans) (iv : Block) : BitVec (3 * C.P.lam) := if C.P.em then 0 else (H iv).setWidth _

/-- Signatures on distinct messages have independent roots, IVs and challenges. -/
def Independent : Prop := ∀ det k pk (ms : List Bits), ms.Nodup → ms.length ≤ 2 ^ 64 →
  ∀ (F : List (Option Bits) × Cache C.P.M → Rat) (G : List (Seed C.P) → (Block → C.Ans) → Rat),
    (∀ r, F r ≤ 1) → (∀ zs H, 0 ≤ G zs H) →
    (∀ bs c zs, bs.length = ms.length → zs.length = ms.length →
      (∀ x ∈ ms.zip (bs.zip zs), Made C k pk c x.1 x.2.1 x.2.2) → F (bs, c) ≤ avgFun enc0 c (G zs)) →
    wp (mapList (C.signBits det k pk) ms) [] F ≤
      (mapList (fun _ => (pick C (2 ^ 32)).bind (seed C)) ms).expect (fun zs => avg (G zs)) + 1 / 2 ^ 100

/-- The hidden leaf key gives the signing key. -/
def Recovers : Prop := ∀ k pk σ z uh i, C.validKey pk k = true → Shape C k pk σ z uh → i < C.P.tau →
  C.keyOfLeaf σ z.iv uh i (leafKey C z i) = k

/-- The attack as a program with cipher calls. -/
def AttackCalls (a : Nat) : Prop := ∀ qs, ∃ A, C.IsAttack a qs A ∧
  C.RBounded A (qs + 2 ^ 32) qs (2 ^ (C.P.lam - a) + C.P.tau * qs + 2 * C.W) ∧
    ∀ pk, (A pk).Calls (2 * C.W) ∧ (A pk).Asks Sum.isRight (2 ^ (C.P.lam - a) + C.P.tau * qs)

/-- The forward PRP game. -/
def Forward (a : Nat) : Prop := ∀ (B : C.RAdv (C.BrkSig a) PrpSig Bool),
  let d := (C.brkLaw a).prpReal B - (C.brkLaw a).prpIdeal B
  (∀ T, B.Uses T → d ≤ C.prpBrk a T) ∧ ∀ tE tB : Nat, B.Calls tE → B.Asks Sum.isRight tB → d ≤ (tE + tB) / 2 ^ C.P.lam

/-- The figure of `thm:musep` (b). -/
def Figure (a : Nat) : Prop := ∀ qs ≤ 2 ^ 64, 20 ≤ a → 2 ^ (a + C.g) ≤ C.P.tau * qs →
  0.63 < 1 - gammaHidden C.bStar C.muBlocks qs * (1 - C.p1 a) ^ qs - 1 / 2 ^ 50

end Faest.Sep
