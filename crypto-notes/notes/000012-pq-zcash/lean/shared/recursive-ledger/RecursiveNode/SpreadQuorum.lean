import WordProgramProof.LinkCheck
import LedgerRules.SpreadQuorum
/-! L with the spread quorum. Head row: kr, hv, z under zeta, z under the zeta before; t, b, b before. -/
namespace LedgerRules.ChainCircuits
variable {W N B : Type} (A : Alg W N B) (P : Par)
def riseX (e : B) (t : N) (kr : W) (b : N) : N → N → List (Row W N B) → Cks W N B
  | j, p, [] => [(.slot 60, .isT (A.lt j t) (A.le p b))]
  | j, p, r :: l => let g := A.and e (A.lt j t); r.up A g kr :: (.slot 59, .isT g (A.lt p (r.place A))) :: riseX e t kr b (A.inc j) (r.place A) l
def sqz (r : Nat) (z : W) (k b : N) : W := A.H DomainTagNumber.sq [z, A.pk k b (A.cN (.ofNat r)) (A.cN 0)]
def xMet (r d : Nat) (x : SPub W N) (w : LW W N B) : List (Row W N B) → Cks W N B
  | ⟨[kr, hv, z, zP], [t, b, bP], _, _⟩ :: y :: l =>
    let wide := A.lt (A.cN (.ofNat r)) t; let up := A.lt (A.cN 0) x.k; let j := A.selN wide (times A x.k r) (A.cN 0); let g := A.and wide (A.lt j t)
    (.slot 57, .eqW A.tt w.au (auOf A 1 d t [kr, hv])) :: (.slot 62, .eqW wide w.z (sqz A r z x.k b)) :: (.slot 63, .eqW wide w.zP (sqz A r zP (A.sub (A.selN up x.k w.hi) (A.cN 1)) bP)) ::
    (.slot 56, .eqW wide x.Ap (openA A P w.au w.zP w.restP w.blindsP w.lo w.hi)) :: (.slot 64, .isT wide (A.le t (times A w.hi r))) :: (.slot 61, .isT (A.and g up) (A.lt bP (y.place A))) ::
    y.up A (A.or w.hd g) kr :: riseX A (A.or w.hd wide) t kr b (A.inc j) (y.place A) l
  | _ => [(.slot 57, .isT A.tt (A.cB false))]
def OIn.cksX (r d : Nat) (i : OIn W N B) : Cks W N B :=
  (Lcore A P i.1 i.2.1 ++ [(.slot 41, .eqN i.2.1.hd i.1.k i.2.1.lo), (.slot 42, .isT A.tt (A.lt i.2.1.hi (A.cN 65536)))]) ++ xMet A P r d i.1 i.2.1 i.2.2
def OIn.blankX (r d : Nat) : OIn E E E := let i := OIn.blank P r d; (i.1, i.2.1, ((4, 3, 0, 0) :: List.replicate r (3, 0, 0, d)).map Row.blank)
end LedgerRules.ChainCircuits
namespace CompiledCircuits
open LedgerRules.ChainCircuits
def xR (P : LedgerRules.ChainCircuits.Par) (r d : Nat) : Rel Ck := relOf P .oin (OIn.blankX P r d) (fun A i => OIn.cksX A P r d i) (fun A _ => A.z) fun A i => OIn.blocks A i
end CompiledCircuits
