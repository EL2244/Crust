import AuthorizationDebts.StepsAndDeletableChecks
import RecursiveNode.GateRelations
import RecursiveNode.LeafGlue
/-! lj, rj (jn), rl, sgx as relations over any gate algebra: the text that is laid out and checked. Check numbers 143 + n are those of the step checks; the two above 187 tie registers. Word 0 is the public word. -/
namespace LedgerRules.RecursiveRows.WideDebts
open LedgerRules.ChainCircuits CompiledCircuits List LedgerRules.RecursiveRows.RecursiveSoundness
section
variable {W N B : Type} (A : Alg W N B) (P : Par) (v : Vars W N B) (d : Nat) (alg : U)
/-- an opening of bw at o: bit; words x, d -/
def obK (o : Nat) (l : W) : Ck × Chk W N B := (.slot 144, .eqW (v.b o) l (A.H 1052 [v.w o, v.w (o + 1)]))
def obA (o : Nat) (l : W) : W := A.sel (v.b o) (v.w o) l
def reA (b : B) (x e : W) : W := A.sel b (A.H 1052 [x, e]) x
/-- words 1 child's root, 5 its tree, 6 its anchor; bit 5; slots at 7, 24 -/
def kdK : Cks W N B := (.slot 151, .eqW (v.b 5) (v.w 1) (A.H DomainTagNumber.it [v.w 5, v.w 6])) :: (.slot 152, .eqW (A.not (v.b 5)) (v.w 5) A.z) :: (.slot 152, .eqW (A.not (v.b 5)) (v.w 6) A.z) :: (slotK A v 7 ++ slotK A v 24)
/-- lj: words 2 the leaf's root, 3 txid, bit 0 join, opening at 41, the gadget's variables from 43 on; a link at o: bit on; words ak, kd, pk, w2, salt; path -/
def lnA : List Nat → N → N → Cks W N B × N × N
  | [], n, l => ([], n, l)
  | o :: r, n, l => let p := pth v (o + 5) d; let i := A.bits (p.map (·.1)); let y := lnA r (A.sub n (A.bits [v.b o])) (A.selN (v.b o) (A.add i (A.cN 1)) l)
    ((.slot 2, .eqW (v.b o) (A.climb DomainTagNumber.kn (A.H DomainTagNumber.kl [v.w (o + 2), A.H 203 [v.w o, v.w (o + 3)]]) p) (v.w 49)) :: (.slot 4, .isT (v.b o) (A.le (A.cN 1) n)) :: (.slot 5, .isT (v.b o) (A.le l i)) ::
      (.slot 6, .eqW (v.b o) (v.w 48) (polA A (sh v 43) d alg)) :: y.1, y.2)
def owA : List Nat → B × W → B × W
  | [], s => s
  | o :: r, s => let u := A.H 1051 [A.H 1057 [A.H 1053 [v.w (o + 4), v.w 47], v.w 3], v.w (o + 1)]; owA r (A.or s.1 (v.b o), A.sel (v.b o) (A.sel s.1 (A.H tsn [s.2, u]) u) s.2)
def lns (n : Nat) : List Nat := (range n).map (51 + (5 + d) * ·)
def ljY (n : Nat) := let y := (runA A (sh v 43) d alg []).2; lnA A v d alg (lns d n) y.1 y.2
def ljK (n : Nat) : Cks W N B := (.slot 145, .eqW A.tt (v.w 2) (A.H 1054 ((lns d n).flatMap fun o => [v.w o, v.w (o + 1)]))) :: obK A v 41 (v.w 7) :: (kdK A v ++ (coreK A (sh v 43) d alg (obA A v 41 (v.w 7)) [] ++ (ljY A v d alg n).1))
def ljT (n : Nat) : W := let y := (ljY A v d alg n).2; let s := owA A v (lns d n) (v.b 41, v.w 42); let t := reA A s.1 (A.H 1030 [A.n2 y.1 y.2, v.w 47, v.w 48]) s.2; A.sel (v.b 0) (A.H tsn [t, v.w 24]) t
/-- rj, jn: a step at o: words a0, a1, r0, r1, q0, q1; six bits -/
def seeK (o : Nat) (r : W) : Cks W N B := [(.slot 165, .eqW (v.b (o + 4)) r (A.H tls [v.w (o + 2), v.w (o + 3)])), (.slot 166, .isT (v.b (o + 5)) (v.b (o + 4))), (.slot 167, .isT (v.b (o + 1)) (v.b (o + 4)))]
def maA (s : W × W × W) (o : Nat) : (W × W × W) × Cks W N B := let x := A.sel (v.b o) (v.w (o + 1)) s.1; let u := A.sel (v.b (o + 1)) A.z x
  ((A.sel (v.b o) (v.w o) (A.sel (v.b (o + 2)) s.2.1 u), A.sel (v.b o) (A.sel (v.b (o + 1)) s.2.1 (A.sel (v.b (o + 3)) u (A.H tsn [s.2.1, u]))) (A.sel (v.b (o + 2)) u s.2.1), A.sel (v.b (o + 5)) (v.w (o + 2)) s.2.2),
    (.slot 164, .eqW (v.b o) s.1 (A.H tsn [v.w o, v.w (o + 1)])) :: (.slot 168, .eqW (v.b (o + 1)) x (v.w (o + 3))) :: (.slot 169, .eqW (v.b (o + 3)) s.2.1 A.z) :: seeK A v o s.2.2)
/-- bit i, if the option is on -/
def opt (j : Bool) (i : Nat) : B := if j then v.b i else A.cB false
def paA (j : Bool) (s : W × W × W) (o : Nat) : (W × W × W) × Cks W N B := let x := A.sel (opt A v j (o + 3)) (v.w (o + 3)) (A.sel (v.b (o + 1)) (v.w (o + 4)) (v.w (o + 1)))
  ((A.sel (v.b o) (v.w o) s.1, A.sel (v.b (o + 2)) (v.w (o + 5)) s.2.1, A.sel (v.b (o + 5)) (v.w (o + 2)) s.2.2),
    (.slot 174, .eqW (v.b o) s.1 (A.H tls [v.w o, v.w (o + 1)])) :: (.slot 175, .eqW (v.b (o + 1)) (v.w (o + 1)) (A.H 1052 [v.w (o + 4), v.w (o + 3)])) :: (.slot 176, .isT (opt A v j (o + 3)) (v.b (o + 4))) ::
    (.slot 177, .isT (v.b (o + 2)) (A.or (v.b o) (opt A v j (o + 3)))) :: (.slot 178, .eqW (v.b (o + 2)) s.2.1 (A.H tls [v.w (o + 5), x])) :: seeK A v o s.2.2)
/-- the state after a step is held in the words o + 6.. (registers keep the rows short) -/
def runK (f : W × W × W → Nat → (W × W × W) × Cks W N B) : List Nat → W × W × W → (W × W × W) × Cks W N B
  | [], s => (s, [])
  | o :: l, s => let a := f s o; let b := runK f l (v.w (o + 6), v.w (o + 7), v.w (o + 8))
    (b.1, (.slot 188, .eqW A.tt (v.w (o + 6)) a.1.1) :: (.slot 170, .eqW A.tt (v.w (o + 7)) a.1.2.1) :: (.slot 189, .eqW A.tt (v.w (o + 8)) a.1.2.2) :: (a.2 ++ b.2))
def sts (a n : Nat) : List Nat := (range' a n).map (67 + 9 * ·)
variable (j : Bool) (m n : Nat)
/-- words 2 the row leaf's root (jn: slot at 41), 3 c, 4 out; opening at 58; bits 60-66; m machine steps, n walk steps from 67 on -/
def pM := runK A v (maA A v) (sts 0 m) (v.w 59, A.z, v.w (if j then 41 else 2))
def pD : W := let s := (pM A v j m).1; A.sel (v.b 60) s.1 (A.H tsn [s.2.1, s.1])
def pN := runK A v (paA A v j) (sts m n) (reA A (A.and (v.b 58) (A.not (v.b 61))) (obA A v 58 (v.w 7)) (pD A v j m), A.sel (v.b 62) (v.w 3) (v.w 4), (pM A v j m).1.2.2)
def pK : Cks W N B := let s := (pN A v j m n).1
  obK A v 58 (v.w 7) :: (.slot 171, .eqW (v.b 60) (pM A v j m).1.2.1 A.z) :: (.slot 172, .eqW (v.b 61) (pD A v j m) A.z) :: (.slot 173, .eqW (v.b 62) (v.w 24) (A.H 1055 [v.w 3, v.w 4])) ::
  (.slot 179, .eqW (A.not (v.b 65)) s.2.1 (A.sel (opt A v j 64) s.2.2 (A.sel (v.b 63) s.1 A.z))) :: (kdK A v ++ ((pM A v j m).2 ++ ((pN A v j m n).2 ++ if j then slotK A v 41 else [])))
def pT : W := let s := (pN A v j m n).1; let x := A.sel (v.b 65) (if j then A.H tsn [s.1, s.2.2] else s.1) (v.w 4)
  A.sel (A.or (v.b 65) (v.b 66)) (A.H tsn [x, A.sel (v.b 65) (A.H 1055 [s.2.1, v.w 4]) (v.w 24)]) x
/-- rl: the leaf variables (a leaf's second word is its opening); from e = lf n on: two openings, bits wrap, equal, left, st (if j), owed, then put; words e + 4, e + 5 -/
def rX : W := obA A v (lf P d n) (v.w (P.lgE + 9))
def rO (i : Nat) : W := let o := lf P d i; let s := (sR P box).out A (sh v (o + 3)); let x := A.sel (v.b (lf P d n + 9 + i)) (rX A P v d n) (A.sel (v.b (o + 1)) (v.w (o + 1)) (v.w o)); let h := A.H tsn [x, s]
  A.sel (v.b o) (if i = 0 then A.sel (v.b 0) s h else h) x
def rL (i : Nat) : Cks W N B := let o := lf P d i; let e := lf P d n
  (.slot 160, .isT (v.b (o + 1)) (v.b (e + 8))) :: (.slot 161, .eqW (v.b (o + 1)) (v.w o) (A.H 1052 [v.w (o + 1), v.w (e + 3)])) :: lfK A P v d alg i
def rK : Cks W N B := let s := P.lgE + 9; let e := lf P d n
  (.slot 14, .eqW A.tt (treeA A n ((range n).map fun i => v.w (lf P d i)) (jn P v d n)) (obA A v (e + 2) (v.w (s + 17)))) :: obK A v e (v.w s) :: obK A v (e + 2) (v.w (s + 17)) ::
  (.slot 156, .eqW (v.b (e + 5)) (v.w (e + 1)) (v.w (e + 3))) :: (.slot 157, .isT (v.b e) (v.b (e + 4))) :: (.slot 158, .isT (v.b (e + 8)) (v.b (e + 4))) :: (.slot 159, .isT (v.b (e + 2)) (v.b (e + 8))) ::
  (.slot 162, .eqW (opt A v j (e + 7)) (v.w (e + 4)) A.z) :: (.slot 162, .eqW (opt A v j (e + 7)) (v.w (e + 5)) A.z) ::
  (kidK A P v 5 ++ (slotK A v s ++ (slotK A v (s + 17) ++ (coreK A (sh v (P.lgE + 43)) d alg (rX A P v d n) [8] ++ (range n).flatMap (rL A P v d alg n)))))
def rT : W := let e := lf P d n; let t := treeA A n ((range n).map (rO A P v d n)) (jn P v d n)
  A.sel (opt A v j (e + 7)) (v.w (P.lgE + 53)) (A.H DomainTagNumber.it [reA A (v.b (e + 4)) (A.sel (v.b (e + 6)) (A.H tsn [rX A P v d n, t]) t)
    (A.sel (v.b e) (A.sel (v.b (e + 8)) (A.sel (v.b (e + 5)) (v.w (e + 1)) (A.H tsn [v.w (e + 1), v.w (e + 3)])) (v.w (e + 1))) (v.w (e + 3))), v.w 1])
/-- sgx: the gadget's variables, one row at 8; opening at d + 12 -/
def sK : Cks W N B := let h := A.H DomainTagNumber.it [v.w 2, v.w 3]
  obK A v (d + 12) (v.w 2) :: (.slot 10, .eqW (v.b 0) (v.w 1) h) :: (.slot 11, .eqW (v.b 2) (v.w 1) h) :: (coreK A v d alg (obA A v (d + 12) (v.w 2)) [] ++ (runA A v d alg [8]).1)
def sT : W := let y := (runA A v d alg [8]).2; let t := A.H 1030 [A.n2 y.1 (A.selN (v.b 1) (A.cN (0 - 1)) y.2), v.w 4, v.w 5]; let b := v.b (d + 12); let e := v.w (d + 13)
  A.H DomainTagNumber.it [reA A b t e, A.sel (v.b 2) (v.w 3) A.z]
end
/-! Ports: own root, then the children's; rl, sgx: the public word of the row file -/
def ljR (d : Nat) (alg : U) (n : Nat) : Rel Ck := ⟨fun A v => ljK A v d alg n, fun _ v => v.w 0, fun A v => [A.H DomainTagNumber.it [ljT A v d alg n, v.w 6], v.w 1, v.w 2]⟩
def rjR (j : Bool) (m n : Nat) : Rel Ck := ⟨fun A v => pK A v j m n, fun _ v => v.w 0, fun A v => A.H DomainTagNumber.it [pT A v j m n, v.w 6] :: v.w 1 :: if j then [] else [v.w 2]⟩
def rlR (P : Par) (d : Nat) (alg : U) (j : Bool) (n : Nat) : Rel Ck := ⟨fun A v => rK A P v d alg j n, fun _ v => v.w 0,
  fun A v => rT A P v d j n :: A.H DomainTagNumber.it [v.w 5, v.w 6] :: v.w (P.lgE + 54) :: if j then [v.w (P.lgE + 51), v.w (lf P d n + 4), v.w (lf P d n + 5)] else []⟩
def sgR (d : Nat) (alg : U) : Rel Ck := ⟨fun A v => sK A v d alg, fun _ v => v.w 0, fun A v => [sT A v d alg, v.w 1, v.w 11]⟩
end LedgerRules.RecursiveRows.WideDebts
namespace CompiledCircuits.FrameRows
open TowerField RowChecker Leaf
def tfS (kt t0 t1 : Dg) : Stm := let k : D Tm := vars.w 0; let y := ap (.call 33 27 true) (cs 0 :: (k.l ++ (mapD cs kt).l ++ [cs 255, cs 0, cs 0, cs 0]))
  ⟨[], [], k.l ++ (t0.l ++ t1.l).zipIdx.map fun x => ap .xor [.out x.2 y, cs x.1]⟩
/-- the frame of lj, rj: a plain child (short header) is strictly lower, the other is not higher -/
def stmM (g : Cfg) (k : List Nat) : Stm := { stmK g k with zs := (stm { g with ids := [] }).zs ++ g.ks.flatMap fun o =>
  (if ln k o ≤ 16 then lt (v (o + 1)) (v 1) else ge (v 1) (v (o + 1))) :: (zip xr (v4 (o + 2)) (v4 2)).l ++ pick (v o) (cs 0) (cs 0) (o + 500) (g.ids.getD (o / 1000 - 1) []) }
section
variable {α : Type} (f : Nat → Nat → Nat → D α → D α → D α → D α) (iv ca cd : D α) (m : Nat → D α)
/-- The key word ak = BLAKE3(tag block, the salt kap (words 80, 81), the public key's high part h (words 82..177)). The digest kd of the one-time key t1 (words 0..79) is kdG of t1. -/
def akG : D α := f 0 64 12 iv (f 0 64 4 iv (ck1 f m 0 14 80 0 ca) (ck1 f m 1 15 110 1 iv)) (f 0 64 4 iv (ck1 f m 2 15 142 1 iv) (ck1 f m 3 1 174 1 iv))
/-- lk: ak, kd, then the region's t1 and h. A row of ra: f, kd as listed, then the region's t1, kd, number, f -/
def tieW (c : Nat → α) (row : Bool) : List α := let t := (List.range 80).map m; let k := kdG f iv cd m 0
  if row then (m 80 :: k :: t ++ [k]).flatMap D.l ++ c 65536 :: (m 80).l else (akG f iv ca m :: k :: t ++ (List.range' 82 96).map m).flatMap D.l
end
def tieZ (ca cd : Dg) (row : Bool) : Stm := ⟨[], [], tieW fT (mapD cs (LedgerRules.ChainCircuits.encW LedgerRules.ChainCircuits.ByteBridge.IV)) (mapD cs ca) (mapD cs cd) (fun i => v4 (4 * i)) (fun x => cs (n64 x)) row⟩
end CompiledCircuits.FrameRows
