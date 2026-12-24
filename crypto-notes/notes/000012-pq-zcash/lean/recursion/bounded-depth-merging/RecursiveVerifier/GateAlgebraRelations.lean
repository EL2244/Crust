import RecursiveNode.GateRelations
/-! The capped recursive design: the texts of mm and of rl over a tree of ok words, as relations over any gate algebra. -/
namespace LedgerRules.RecursiveRows.CappedTexts
open LedgerRules.ChainCircuits CompiledCircuits List LedgerRules.RecursiveRows.RecursiveSoundness
section
variable {W N B : Type} (A : Alg W N B) (P : Par) (v : Vars W N B) (d : Nat) (alg : U)
/-- a clear join bit asks the right side to be 0 -/
def levZ : List W → List B → Cks W N B
  | _ :: b :: r, j => (.slot 19, .eqW (A.not (j.headD (A.cB false))) b A.z) :: levZ r j.tail
  | _, _ => []
def treeZ : Nat → List W → List B → Cks W N B
  | n + 1, a :: b :: r, j => let y := levA A (a :: b :: r) j; levZ A (a :: b :: r) j ++ treeZ n y.1 y.2
  | _, _, _ => []
/-- under g, x opens as the tree over l -/
def opnK (g : B) (x : W) (l : List W) (j : List B) : Cks W N B := (.slot 20, .eqW g x (treeA A l.length l j)) :: treeZ A l.length l j
/-- child i at ko i (as in mg); under the bit ko i + lgE + 4 its tree is read as ONE word of a chain -/
def ko (i : Nat) : Nat := 5 + (P.lgE + 5) * i
def rdA (i : Nat) : W := A.sel (v.b (ko P i + P.lgE + 4)) (A.H tls [A.z, v.w (ko P i)]) (v.w (ko P i))
/-- a walk of n steps at a over x, y; its output is word a + 2; bits a + 3, a + 4 = the ends -/
def wkK (a n : Nat) (x y : W) : Cks W N B := (.slot 11, .eqW A.tt (v.w a) x) :: (.slot 12, .eqW A.tt (v.w (a + 1)) y) ::
  (.slot 13, .eqW A.tt (v.w (a + 6 * n + 2)) (A.sel (v.b (a + 3)) (v.w (a + 6 * n)) (A.sel (v.b (a + 4)) (v.w (a + 6 * n + 1)) A.z))) :: (range n).flatMap fun i => popK A v (a + 6 * i)
/-- q: four children, else three -/
def mmK (q : Bool) (n m : Nat) : Cks W N B := let a := ko P 4; let b := a + 6 * m + 6; let c := b + 6 * n + 6
  (range (3 + q.toNat)).flatMap (fun i => kidK A P v (ko P i)) ++ wkK A v b n (rdA A P v 0) (rdA A P v 1) ++ (if q then wkK A v c n (rdA A P v 2) (rdA A P v 3) else []) ++ wkK A v a m (v.w (b + 2)) (if q then v.w (c + 2) else rdA A P v 2)
/-- a further ok word at o: bit on (else the leaf is the free word o), number need, 2^d bits of its mask, 2^d bits of the mask so far -/
def mb (o : Nat) : List (B × B) := (range (2 ^ d)).map fun j => (v.b (o + 1 + j), v.b (o + 1 + 2 ^ d + j))
def okA (o : Nat) : W := A.sel (v.b o) (A.H 1030 [A.n2 (v.n o) (A.bits ((mb v d o).map (·.1))), v.w 4, v.w 5]) (v.w o)
def joinA : List Nat → N → N → Cks W N B × N × N
  | [], n, l => ([], n, l)
  | o :: r, n, l => let h := mb v d o; let c := A.sub (v.n 2) (v.n o); let y := joinA r (A.selN (v.b o) (A.sub n c) n) (A.selN (v.b o) (A.bits (h.map fun x => A.or x.2 x.1)) l)
    ((.slot 21, .isT (v.b o) (v.b 0)) :: (.slot 22, .eqW (v.b o) (v.w 5) (polA A v d alg)) :: (.slot 23, .isT (v.b o) (A.le c n)) ::
      (.slot 24, if d ≤ 6 then .eqN (v.b o) l (A.bits (h.map (·.2))) else .isT (v.b o) (A.cB false)) :: (h.map fun x => (.slot 25, .isT x.1 (A.not x.2))) ++ y.1, y.2)
/-- seven words from e + 7 on; bits e.. = joins -/
def xs (e : Nat) : List Nat := (range 7).map (e + 7 + (2 * 2 ^ d + 1) * ·)
def jo (e : Nat) := joinA A v d alg (xs d e) (A.selN (v.b 0) (v.n 0) (v.n 2)) (A.selN (v.b 0) (v.n 1) (A.cN 0))
def run8 (e : Nat) := RecursiveSoundness.rowsA A v d alg [8] (jo A v d alg e).2.1 (jo A v d alg e).2.2
def oks (e : Nat) : List W := A.H 1030 [A.n2 (v.n 0) (v.n 1), v.w 4, v.w 5] :: (xs d e).map (okA A v d)
def core8 (x : W) (e : Nat) : Cks W N B := (.slot 8, .isT (A.not (v.b 0)) (A.le (A.cN 1) (v.n 2))) :: (.slot 9, .eqW (A.not (v.b 0)) (v.w 5) (polA A v d alg)) ::
  opnK A (v.b 0) x (oks A v d e) ((range' e 7).map v.b) ++ (jo A v d alg e).1 ++ (run8 A v d alg e).1
def ex (n : Nat) : Nat := 12 + d + 2 ^ d + (P.C + 12) * n
def lf8 (n i : Nat) : Cks W N B := let o := lf P d i; let u := sh v (P.lgE + 43); let q := (sR P box).port A (sv P v d i)
  (.slot 15, .eqN (v.b o) (run8 A u d alg (ex P d n)).2.1 (A.cN 0)) :: (.slot 16, .eqW (v.b o) (u.w 5) (q.headD A.z)) :: (.slot 17, .eqW (v.b o) (u.w 4) (q.tail.headD A.z)) :: (sR P box).cks A (sv P v d i)
/-- variables as rlK; the further ones follow the last leaf -/
def rlCapK (n : Nat) : Cks W N B := let s := P.lgE + 9
  (.slot 14, .eqW A.tt (treeA A n ((range n).map fun i => v.w (lf P d i)) (jn P v d n)) (v.w (s + 17))) :: kidK A P v 5 ++ slotK A v s ++ slotK A v (s + 17) ++ core8 A (sh v (P.lgE + 43)) d alg (v.w s) (ex P d n) ++ (range n).flatMap (lf8 A P v d alg n)
end
/-- ports: own root, then the children's -/
def mmR (P : Par) (q : Bool) (n m : Nat) : Rel Ck := ⟨fun A v => mmK A P v q n m, fun _ v => v.w 0, fun A v => A.H DomainTagNumber.it [v.w (ko P 4 + 2), v.w 1] :: (range (3 + q.toNat)).map fun i => A.H DomainTagNumber.it [v.w (ko P i), v.w (ko P i + 1)]⟩
/-- one level a merge: ye chains k children (bit = on), my walks two -/
def yeR (P : Par) (k : Nat) : Rel Ck := ⟨fun A v => (range k).flatMap fun i => kidK A P v (ko P i), fun _ v => v.w 0,
  fun A v => A.H DomainTagNumber.it [chA A ⟨fun j => v.w (j - (P.lgE + 4)), v.n, v.b⟩ A.z ((range k).map (ko P · + (P.lgE + 4))), v.w 1] :: (range k).map fun i => A.H DomainTagNumber.it [v.w (ko P i), v.w (ko P i + 1)]⟩
def myR (P : Par) (n : Nat) : Rel Ck := ⟨fun A v => (range 2).flatMap (fun i => kidK A P v (ko P i)) ++ wkK A v (ko P 2) n (v.w (ko P 0)) (v.w (ko P 1)), fun _ v => v.w 0,
  fun A v => A.H DomainTagNumber.it [v.w (ko P 2 + 2), v.w 1] :: (range 2).map fun i => A.H DomainTagNumber.it [v.w (ko P i), v.w (ko P i + 1)]⟩
def rlCapR (P : Par) (d : Nat) (alg : U) (n : Nat) : Rel Ck := { rlR P d alg n with cks := fun A v => rlCapK A P v d alg n }
end LedgerRules.RecursiveRows.CappedTexts
