import LedgerRules.GlueRelation
import LedgerRules.QuadHistorySlot
/-! The glue of hs, hv, up, val, bd in row form, over any gate algebra. Ports: own root, the children's, then the public word of the imported circuit. -/
namespace LedgerRules.ChainCircuits.CachedHistory
open CompiledCircuits List LedgerRules.RecursiveRows
section
variable {W N B : Type} (A : Alg W N B) (P : Par) (E : Nat → W4) (v : Vars W N B)
/-- constants: E k = the empty tree of depth k, E 9 = ka0 -/
def cw (k : Nat) : W := A.pk (A.cN (E k).a) (A.cN (E k).b) (A.cN (E k).c) (A.cN (E k).d)
def fullA (f : Nat → W) : Nat → Nat → W | 0, i => f i | k+1, i => A.H 1026 [fullA f k (2*i), fullA f k (2*i+1)]
def padA (t : W) : Nat → W | 0 => t | l+1 => A.H 1026 [padA t l, cw A E (3+l)]
def crA (o : Nat) : W := A.H 1025 [v.w o, v.w (o+1), v.w (o+2)]
def lw (i : Nat) (a : W) : LWit W N B := let o := 130 + (P.lgE + 5) * i; ⟨a, v.n o, v.w o, v.w (o+1), v.w (o+2), pth v (o+3) (P.lgE+2)⟩
/-- n gated lifts from a -/
def lfA (a : W) : Nat → Cks W N B × W
  | 0 => ([], a)
  | n+1 => let y := lfA a n; let l := lw P v n y.2; let b := v.b (130 + (P.lgE + 5) * n)
    ((.slot 1, .eqW b (A.climb DomainTagNumber.sp y.2 l.path) l.sp) :: y.1, A.sel b (ancOf A P l.e l.rt l.hr l.sp) y.2)
/-- port rows at 10 + 12 j: word key, numbers lo and two more limbs, bit be -/
def pws : List W := (range 8).flatMap fun j => let o := 10 + 12 * j; [v.w o, A.pk (v.n o) (A.bits [v.b o]) (v.n (o+1)) (v.n (o+2))]
def hsA : W := ancOf A P (v.n 1) (v.w 2) (v.w 1) (v.w 3)
def hsF (sv : Bool) (j : Nat) : W := let o := 10 + 12 * j; A.sel (v.b o) (A.H (if sv then 1028 else 1027) [A.n2 (v.n o) (v.n 1), v.w o]) A.z
/-- slot at o: words old leaf, key; numbers lo, te, lo', te'; bits ld, im, sv; path at o + 4 -/
def slU (o : Nat) (lo te : N) : W := A.Hb (v.b (o+2)) 1028 1027 [A.n2 lo te, v.w (o+1)]
def slK (o : Nat) : Cks W N B := let ap := A.and (v.b (o+1)) (v.b o)
  [(.slot 2, .eqW (v.b o) (slU A v o (v.n o) (v.n (o+1))) (v.w o)), (.slot 3, .eqW (v.b (o+1)) (A.climb 1026 (slU A v o (v.n (o+2)) (v.n (o+3))) (pth v (o+4) 8)) (v.w 3)),
   (.slot 4, .isT ap (A.le (v.n (o+2)) (v.n (o+1)))), (.slot 5, .isT ap (A.not (v.b (o+2)))), (.slot 6, .eqN (A.and (v.b (o+1)) (A.not (v.b o))) (v.n (o+2)) (v.n o))]
def slO (i : Nat) : W := let o := 20 + 12 * i; A.sel (A.or (v.b (o+1)) (v.b o)) (slU A v o (v.n o) (A.selN (v.b (o+1)) (v.n (o+3)) (v.n (o+1)))) A.z
def poK (j : Nat) : Cks W N B := let o := 10 + 12 * j
  [(.slot 7, .eqW (v.b o) (A.climb 1026 (A.H 1027 [A.n2 (v.n (o+3)) (v.n (o+4)), v.w o]) (pth v (o+4) 8)) (v.w 6)), (.slot 8, .eqN (v.b o) (v.n (o+4)) (v.n 1)), (.slot 9, .isT (v.b o) (A.le (v.n (o+3)) (v.n o)))]
/-- bd: values of a lane (bits from o on); state cursor, chain -/
def stA (ka : W) (o : Nat) (s : N × W) : Nat → N × W
  | 0 => s
  | j+1 => let y := stA ka o s j; let w := A.sub y.1 (A.bits [v.b (o+j)]); (w, A.sel (v.b (o+j)) (A.H 1044 [y.2, A.H DomainTagNumber.fin [ka, A.n w], A.n w]) y.2)
/-- after lane i: te, key, cursor, chain -/
def lnA (n : Nat) : Nat → (N × W) × N × W
  | 0 => ((v.n 20, v.w 20), stA A v (v.w 20) 32 (v.n 20, cw A E 9) n)
  | i+1 => let y := lnA n i; let o := 20 + (n + 12) * (i+1); let b := v.b o; let k := A.sel b y.1.2 (v.w o)
    ((A.selN b y.1.1 (v.n o), k), stA A v k (o+12) (A.selN b y.2.1 (v.n o), A.sel b y.2.2 (cw A E 9)) n)
def bdF (n i : Nat) : W := let y := lnA A E v n i; A.sel (v.b (21 + (n + 12) * i)) (A.H 1027 [A.n2 y.2.1 y.1.1, y.1.2]) A.z
def bdK (n i : Nat) : Ck × Chk W N B := let y := lnA A E v n i; (.slot 10, .eqW (v.b (21 + (n + 12) * i)) (A.climb 1026 (A.H 1028 [A.n2 y.2.1 y.1.1, y.2.2]) (pth v (22 + (n + 12) * i) 8)) (v.w 6))
end
variable (P : Par) (E : Nat → W4)
def hsR (sv : Bool) (n : Nat) : Rel Ck := ⟨fun A v => (.slot 0, .eqW A.tt (lfA A P v (v.w 4) n).2 (hsA A P v)) :: (lfA A P v (v.w 4) n).1, fun _ v => v.w 0,
  fun A v => [A.H 1025 [v.w 4, hsA A P v, padA A E (fullA A (hsF A v sv) 3 0) 5], A.H (if sv then 1042 else 1040) (v.w 1 :: pws A v)]⟩
def upR : Rel Ck := ⟨fun A v => (.slot 11, .eqW A.tt (A.sel (v.b 0) (v.w 2) (v.w 1)) (v.w 5)) :: (.slot 12, .eqW A.tt (A.climb 1026 (fullA A (fun i => v.w (20 + 12 * i)) 3 0) (pth v 10 5)) (A.sel (v.b 1) (cw A E 8) (v.w 6))) ::
    (range 8).flatMap fun i => slK A v (20 + 12 * i), fun _ v => v.w 0, fun A v => [A.H 1025 [A.sel (v.b 1) (v.w 2) (v.w 4), v.w 2, A.climb 1026 (fullA A (slO A v) 3 0) (pth v 10 5)], crA A v 1, crA A v 4]⟩
def valR : Rel Ck := ⟨fun A v => (.slot 0, .eqW A.tt (lfA A P v (v.w 5) 1).2 (v.w 2)) :: (lfA A P v (v.w 5) 1).1 ++ (range 8).flatMap (poK A v), fun _ v => v.w 0,
  fun A v => [A.H DomainTagNumber.it [v.w 1, v.w 2], crA A v 4, A.H 1041 (v.w 1 :: v.w 2 :: A.n (v.n 1) :: pws A v)]⟩
def bdR (n : Nat) : Rel Ck := ⟨fun A v => (.slot 13, .eqW A.tt (v.w 7) (v.w 4)) :: (.slot 13, .eqW A.tt (v.w 8) (v.w 5)) :: (range 8).map (bdK A E v n), fun _ v => v.w 0, fun A v => [A.H 1025 [v.w 7, v.w 8, padA A E (fullA A (bdF A E v n) 3 0) 5], crA A v 4]⟩
end LedgerRules.ChainCircuits.CachedHistory
namespace CompiledCircuits
open TowerField RowChecker Leaf LedgerRules.ChainCircuits
/-- the two calls with a free key: last block of Nf, step of the service's chain -/
def tmX (cv : Nat → Dg) : Alg (D Tm) Tm Tm := { tmAlg cv with H := fun
  | 68, [k, j] => callT 32 10 k ⟨j.a, cs 0, cs 0, cs 0⟩ (mapD cs Z) | 1044, [k, g, w] => callT 40 27 k g ⟨w.a, cs 0, cs 0, cs 0⟩ | t, xs => HT cv t xs }
def Rel.stmX (R : Rel ν) (cv : Nat → Dg) : Stm := ⟨(R.cks (tmX cv) vars).flatMap (zeros ·.2), (R.out (tmX cv) vars).l, (R.port (tmX cv) vars).flatMap D.l⟩
/-- more advice: a b = c gives the products with 1 + a, 1 + b; a sum of three linear rows -/
inductive Dw | neg (a b c : Kv) | sum (x y z : Kv)
def Dw.rows : Dw → List Rq × List Rq
  | neg a b c => ([([(a, b)], c)], [([(add (ck 1) a, b)], add b c), ([(add (ck 1) a, add (ck 1) b)], add (add (ck 1) a) (add b c))])
  | sum x y z => ([([], x), ([], y), ([], z)], [([], add x (add y z))])
def moreW (T : Array RowChecker.Row) (ds : List Dw) : Array RowChecker.Row := let i := index T
  T ++ (ds.flatMap fun e => if e.rows.1.all fun q => T[i.find (toRow q)]? = some (toRow q) then e.rows.2.map toRow else []).toArray
/-- bs: columns taken to hold bits (the be words, bits in the circuit that has the same hash) -/
def tabX (b : ByteArray) (bs : List Nat) (ds : List Dv) (es : List Dw) : Array RowChecker.Row := moreW (more (tableC b ++ (bs.map fun c => toRow ([(vr c, vr c)], vr c)).toArray) ds) es
def Rel.checkX (R : Rel ν) (cv : Nat → Dg) (b : ByteArray) (cap : Nat) (bs : List Nat) (ds : List Dv) (es : List Dw) (p : Prog) (L : Lay) : Bool := let T := tabX b bs ds es; CompiledCircuits.check T cap (R.stmX cv) (index T).find p L
end CompiledCircuits
