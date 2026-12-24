import RecursiveVerifier.CompressionPrimitives
import WideChildText.CopiedFileCheck
/-! The seam: proof calls as gates. What the blocks give (r) is dropped, extra words u take its place, and a term lists (r, u, key, message, block). -/
namespace TwinCircuits
open CompiledCircuits TowerField Leaf List RecursiveVerifier.NodeText RecursiveVerifier.NodeText.WideChildren
open CompiledCircuits.FrameRows (xr)
/-- md: key derivation; a = key, then message; the term has no row: it is a pair -/
def gate (md : Bool) (j : Nat) (a r : List Tm) : M (List Tm) := do let u ← vars false r; zeros [ap (.ext (4 * j + 2 * (r.length / 8) + md.toNat)) (r ++ u ++ a)]; pure u
def gt4 (k : D Tm) (m : List Tm) (r : D Tm) : M (D Tm) := do let u ← gate false 0 (k.l ++ m) r.l; pure (q4 u 0)
def sw (b x y : Tm) : Tm := xr x (ap .gate [xr x y, b])
/-- NodeText.node, with the eight message words -/
def nod (o : Nat) (t : Tm) (f : Nat) (x u : D Tm) (b : Tm) : M (D Tm × List Tm) := do
  let s ← news 4; let s := q4 s 0; let y ← outv o (.node f) 4 false true (t :: (x.l ++ b :: (u.l ++ s.l))); pure (q4 y 0, (zip (sw b) u s).l ++ (zip (sw b) s u).l)
/-- kg: the keys come from a gate too -/
@[reducible] def hpT (kg : Bool) (o : Nat) (tw : Tm) : RecursiveGate.Hp where
  Hd := Hd × List Tm
  Tp := List (D Tm) × List Tm
  h0 := ((hpC o tw).h0, [])
  t0 := ([], [])
  keys ky := do let t ← startP o tw ky; let y := t.km.l ++ t.key.l; let u ← (if kg then gate true 0 ((cW ctx).l ++ tw :: ky.l) y else pure y); pure (kx (q4 u 0), kx (q4 u 4))
  kh k m := do let y ← khS o k m; let u ← gt4 k m y.1; pure (u, y.2, k.l ++ m)
  xo h j hi := do let y ← (hpC o tw).xo h.1 j hi; gate false j h.2 y
  lf k m := do let y ← khP o k m; gt4 k m y
  nd k u b := do let y ← nod o (cs 0) 27 k u b; gt4 k y.2 y.1
  tp k j t s u b := do let y ← nod o (c64 (j / 16)) (lfk j (8 * t)).2 (if j % 16 = 0 then k else s.1.getD (j - 1) k) u b; pure (s.1 ++ [y.1], s.2 ++ y.2)
  te k t s := do let y ← (hpC o tw).te k t s.1; gt4 k s.2 y
def isG : Tm → Bool | .app (.ext _) _ => true | _ => false
/-- the text without its pairs -/
def rows (s : S) : S := { s with z := s.z.filter (!isG ·) }
/-- mode, output block, what the blocks give, the extra words, key and message -/
structure Pr where
  md : Bool
  j : Nat
  (r u a : List K)
def Pr.of (c : Nat) (x : List K) : Pr := let n := 4 + 4 * (c / 2 % 2); ⟨c % 2 = 1, c / 4, x.take n, (x.drop n).take n, x.drop (2 * n)⟩
/-- The pairs of a text on the values ρ -/
def pairs (ρ : Env) (s : S) : List Pr := s.z.filterMap fun | .app (.ext c) a => some (.of c (a.ev ρ)) | _ => none
/-- no call and no hint inside -/
def plain : Tm → Bool
  | .nil => true
  | .cons h t => plain h && plain t
  | .app o a => !(GenericNodeText.isC o || o matches .ext _ || o matches .tri _) && plain a
  | .out _ t => plain t
def args : Tm → List Tm | .cons h t => h :: args t | _ => []
def proper : Tm → Bool | .cons _ t => proper t | .nil => true | _ => false
/-- pairs read words of the table only, have all their outputs, a key and at most 2,048 words -/
def gOk : Tm → Bool
  | .app (.ext c) a => let n := 2 * (4 + 4 * (c / 2 % 2)) + 4; plain a && proper a && n ≤ (args a).length && (args a).length ≤ n + 2048 && c / 4 < 257
  | _ => true
/-- the variables among extra words, keys and messages of keyed pairs -/
def seen (s : S) : List Nat := s.z.flatMap fun | .app (.ext c) a => if c % 2 = 1 then [] else ((args a).drop (4 + 4 * (c / 2 % 2))).filterMap (fun | .app (.var v) _ => some v | _ => none) | _ => []
/-- the terms l are such variables -/
def shown (s : S) (l : List Tm) : Bool := let A := (seen s).foldl (fun A v => A.setIfInBounds v true) (Array.replicate s.nv false); l.all fun | .app (.var v) _ => A.getD v false | _ => false
/-- own header and digest; of each child header, digest, last state, both claims -/
def names (N : GenericNodeText.Nd) (y : D Tm × List GenericNodeText.Kd) : List Tm := GenericNodeText.hdr N.dm 0 ++ y.1.l ++ y.2.flatMap fun x => x.m ++ x.h.l ++ x.y.st.l ++ x.y.v1.l ++ x.y.v2.l
def vid : Tm → Nat | .app (.var v) _ => v + 1 | _ => 0
/-- the variables l stand side by side in the message of a keyed pair -/
def inMsg (s : S) (l : List Tm) : Bool := l.all (0 < vid ·) && s.z.any fun | .app (.ext c) a => c % 2 = 0 && l.map vid <:+: ((args a).drop (2 * (4 + 4 * (c / 2 % 2)) + 4)).map vid | _ => false
/-- GenericNodeText.checkC on the rows of the text -/
def checkT (kh : D Tm → List Tm → M (D Tm)) (H : Tm → Hl) (N : GenericNodeText.Nd) (b : ByteArray) (xb : Nat → Bool) (cap : Nat) (pc : List Nat) (a : S → GenericNodeText.AdC) : Bool :=
  let y := GenericNodeText.run kh H N; (y.2.z.all gOk && shown y.2 (names N y.1) && y.1.2.all fun x => inMsg y.2 x.y.st.l) && GenericNodeText.chkC b xb cap (rows y.2) (y.1.1.l ++ [FrameRows.v 0, FrameRows.v 1, cs 0]) (GenericNodeText.ports y.1.2) pc (a y.2)
end TwinCircuits
