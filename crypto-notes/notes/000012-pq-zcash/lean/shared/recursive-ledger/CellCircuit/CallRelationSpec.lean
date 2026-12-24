import CircuitAlgebra.WitnessTapes
import SealedCellLedger.SelfAuthorisedCell
/-! The statement: blocks as gates of a call relation Lg, the hash modes as relations over Lg, the signature row as a gadget, worlds. -/
namespace Leaf
open TowerField RowChecker
/-- Lg t lf cv m0 m1 lo hi: the call with counter t, length-and-flags word lf, chaining value cv, block (m0, m1) has the output block (lo, hi) -/
abbrev Calls := K → K → Dg → Dg → Dg → Dg → Dg → Prop
def d4 (z : Nat → K) (o : Nat) : Dg := ⟨z o, z (o + 1), z (o + 2), z (o + 3)⟩
/-- a switched-on block is a call; with bit 63 it also shows the second half -/
def Gate (Lg : Calls) (z : Nat → K) : Prop := (z 167).getLsbD 56 = true →
  ∃ hi, Lg (z 166) (z 167 &&& 0xff000000ff) (d4 z 176) (d4 z 168) (d4 z 172) (d4 z 184) hi ∧ ((z 167).getLsbD 63 = true → d4 z 180 = hi)
def BK (Lg : Calls) (z : Nat → K) : Prop := Gate Lg z ∧ Block.SelRel z ∧ Block.AluRel z
def C1 (Lg : Calls) (t : K) (len fl : Nat) (k : Dg) (m : List K) (lo hi : Dg) : Prop := Lg t (n64 (len + 2 ^ 32 * fl)) k (ofL m) (ofL (m.drop 4)) lo hi
/-- BLAKE3 keyed hash of one chunk: n full blocks, then nb bytes -/
def KR (Lg : Calls) (nb : Nat) : Nat → Bool → Dg → List K → Dg → Prop
  | 0, f, c, m, d => ∃ hi, C1 Lg 0 nb (26 + f.toNat) c m d hi
  | n + 1, f, c, m, d => ∃ y hi, C1 Lg 0 64 (16 + f.toNat) c m y hi ∧ KR Lg nb n false y (m.drop 8) d
def KH1 (Lg : Calls) (k : Dg) (m : List K) (d : Dg) : Prop := KR Lg (8 * (m.length - 8 * ((m.length - 1) / 8))) ((m.length - 1) / 8) true k m d
/-- the mask of nf: three 33-byte PRF calls, then 96 bytes of output under the sum of their values -/
def NF (Lg : Calls) (nk rcm bl lam : Dg) (s : Cell.Mask) : Prop := ∃ k0 k1 k2, (∃ h, C1 Lg 0 33 27 nk (lam.l ++ [0]) k0 h) ∧ (∃ h, C1 Lg 0 33 27 rcm (lam.l ++ [1]) k1 h) ∧
  (∃ h, C1 Lg 0 33 27 bl (lam.l ++ [2]) k2 h) ∧ C1 Lg 0 33 27 (Cell.xorD (Cell.xorD k0 k1) k2) (lam.l ++ [3]) s.1 s.2.1 ∧ ∃ h, C1 Lg 1 33 27 (Cell.xorD (Cell.xorD k0 k1) k2) (lam.l ++ [3]) s.2.2 h
/-! ## The signature row as a gadget (part of the statement)
Columns: 0 the constant, 1-4 ak, 5-8 msg, 256 (k+1) + j word j of the k-th hash (j < 188) or k-th adder (188 <= j), 2^24 + n the n-th fresh word. -/
structure Gd where
  (nh na nw : Nat)
  rows : List RowChecker.Row
def Gd.Sat (Γ : Gd) (BS : (Nat → K) → Prop) (ak msg : Dg) (w : Nat → K) : Prop := w 0 = 1#64 ∧ ak = ⟨w 1, w 2, w 3, w 4⟩ ∧ msg = ⟨w 5, w 6, w 7, w 8⟩ ∧
  (∀ k < Γ.nh, ∃ z, BS z ∧ ∀ j < 188, w (256 * (k + 1) + j) = z j) ∧ (∀ k < Γ.na, ∃ z, BS z ∧ ∀ j < 256, 188 ≤ j → w (256 * (k + 1) + j) = z j) ∧ ∀ r ∈ Γ.rows, r.Holds w
def names : List String := ["st", "td", "agg", "msg", "lk", "fg", "ow", "pk", "cm", "leaf", "nf", "nt", "pl", "pn0", "pn1", "pn2", "pn3", "pol"]
def hankD (P : Cell.Par) (s : Cell.Mask) : Dg := ⟨Cell.hank P 0 s.l, Cell.hank P 1 s.l, Cell.hank P 2 s.l, Cell.hank P 3 s.l⟩
/-- (E, Q) is what the calls Lg define: keys by name, Com's map, alg, depth, and the row Γ -/
structure Law (P : Cell.Par) (key : String → Dg) (Γ : Gd) (Lg : Calls) (E : SealedCell.Env) (Q : SealedCell.Qy → Prop) : Prop where
  kh : ∀ d m y, d ∈ names → m.length ≤ 128 → KH1 Lg (key d) m y → Q (d, m) ∧ y = E.H d m
  nf : ∀ a b c d s, NF Lg a b c d s → s = E.nfm a b c d
  T : E.T = hankD P
  vf : ∀ k m s, Γ.Sat (BK Lg) k m s → E.Vf k m s
  alg : E.alg = P.alg
  depth : E.depth = P.depth
/-- constant 1, blocks zb..cap-1, glue rows -/
def Sat (Lg : Calls) (o zb cap : Nat) (g : Glue) (w : Nat → K) : Prop := w o = 1#64 ∧ (∀ b, zb ≤ b → b < cap → BK Lg (blk w b)) ∧ g.Sat w
end Leaf
