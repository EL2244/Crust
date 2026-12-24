import RecursiveNode.RecursiveNode
import LedgerRules.GlueRelation
/-! The recursive design: rl (the text that is laid out) and the glue of null (k = 0), sgx (1) as relations over any gate algebra; natural; on values they give the node's steps. -/
namespace LedgerRules.RecursiveRows.RecursiveSoundness
open LedgerRules.ChainCircuits CompiledCircuits List
section
variable {W N B : Type} (A : Alg W N B) (P : Par) (v : Vars W N B) (d : Nat) (alg : U)
def sh (k : Nat) : Vars W N B := ⟨fun i => v.w (k + i), fun i => v.n (k + i), fun i => v.b (k + i)⟩
/-- x = the ok word that is continued -/
def coreK (x : W) (os : List Nat) : Cks W N B := (.slot 7, .eqW (v.b 0) x (A.H 1030 [A.n2 (v.n 0) (v.n 1), v.w 4, v.w 5])) :: (.slot 8, .isT (A.not (v.b 0)) (A.le (A.cN 1) (v.n 2))) ::
  (.slot 9, .eqW (A.not (v.b 0)) (v.w 5) (polA A v d alg)) :: (runA A v d alg os).1
def gK (k : Bool) (os : List Nat) : Cks W N B := let h := A.H DomainTagNumber.it [v.w 2, v.w 3]
  coreK A v d alg (if k then v.w 2 else A.z) os ++ if k then [(.slot 10, .eqW (v.b 0) (v.w 1) h), (.slot 11, .eqW (v.b 2) (v.w 1) h)] else []
def gP (k : Bool) (os : List Nat) : List W := let y := (runA A v d alg os).2; let t := A.H 1030 [A.n2 y.1 (A.selN (v.b 1) (A.cN (0 - 1)) y.2), v.w 4, v.w 5]
  (if k then [A.H DomainTagNumber.it [t, A.sel (v.b 2) (v.w 3) A.z], v.w 1] else [A.sel (v.b 2) (A.H DomainTagNumber.it [t, A.z]) A.z]) ++ os.map fun o => v.w (o + 3)
def levA : List W → List B → List W × List B
  | a :: b :: r, j => let y := levA r j.tail; (A.sel (j.headD (A.cB false)) (A.H tsn [a, b]) a :: y.1, y.2)
  | l, j => (l, j)
def treeA : Nat → List W → List B → W
  | n + 1, a :: b :: r, j => let y := levA A (a :: b :: r) j; treeA n y.1 y.2
  | _, l, _ => l.headD A.z
/-- leaf i at o: words u, kw; bits e, m, join i; its S from o + 3 on -/
def lf (i : Nat) : Nat := P.lgE + 55 + d + (P.C + 12) * i
def outA (i : Nat) : W := let o := lf P d i; let s := (sR P box).out A (sh v (o + 3)); let y := A.sel (v.b (o + 1)) (A.H 1050 [s, v.w (o + 1)]) s; let h := A.H tsn [v.w o, y]
  A.sel (v.b o) (if i = 0 then A.sel (v.b 0) y h else h) (v.w o)
def lfK (i : Nat) : Cks W N B := let o := lf P d i; let u := sh v (P.lgE + 43); let q := (sR P box).port A (sh v (o + 3))
  (.slot 15, .eqN (v.b o) (runA A u d alg [8]).2.1 (A.cN 0)) :: (.slot 16, .eqW (v.b o) (u.w 5) (q.headD A.z)) :: (.slot 17, .eqW (v.b o) (u.w 4) (q.tail.headD A.z)) :: (sR P box).cks A (sh v (o + 3))
def jn (n : Nat) : List B := (range (n - 1)).map fun i => v.b (lf P d i + 2)
/-- anchor and child as in mv; slots at s, s + 17; the row's variables from s + 34 on; bit 0 = rep -/
def rlK (n : Nat) : Cks W N B := let s := P.lgE + 9
  (.slot 14, .eqW A.tt (treeA A n ((range n).map fun i => v.w (lf P d i)) (jn P v d n)) (v.w (s + 17))) :: kidK A P v 5 ++ slotK A v s ++ slotK A v (s + 17) ++ coreK A (sh v (P.lgE + 43)) d alg (v.w s) [8] ++ (range n).flatMap (lfK A P v d alg)
end
def gR (d : Nat) (alg : U) (k : Bool) (os : List Nat) : Rel Ck := ⟨fun A v => gK A v d alg k os, fun _ v => v.w 0, fun A v => gP A v d alg k os⟩
/-- ports: own root, the child's, the public word of the row file -/
def rlR (P : Par) (d : Nat) (alg : U) (n : Nat) : Rel Ck := ⟨fun A v => rlK A P v d alg n, fun _ v => v.w 0,
  fun A v => [A.H DomainTagNumber.it [treeA A n ((range n).map (outA A P v d)) (jn P v d n), v.w 1], A.H DomainTagNumber.it [v.w 5, v.w 6], v.w (P.lgE + 54)]⟩
end LedgerRules.RecursiveRows.RecursiveSoundness
