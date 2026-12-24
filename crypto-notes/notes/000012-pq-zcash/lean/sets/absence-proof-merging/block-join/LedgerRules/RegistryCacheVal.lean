import LedgerRules.RegistryIds
import ServiceJoin.CallLists
/-! Of the registry's ids, the cache (hs 1, up 2, hv 3, and 4, which holds dv) and val (10). One test an id; what is read off an assignment; the hypothesis Svc on the service's child. -/
namespace CompiledCircuits.DerivationTables
variable [S : CompiledCircuits.DerivationTables.Shp]
open TowerField LedgerRules.ChainCircuits LedgerRules.RecursiveRows LedgerRules.RecursiveRows.RecursiveSoundness LedgerRules.ChainCircuits.CachedHistory LedgerRules.Safe CompiledCircuits.FrameRows List
open CompiledCircuits.Cfg (Asg Lg)
set_option autoImplicit false
/-- advice: glue, its opening with whole words, derived rows, file H with the child, files G and O, a free variable -/
structure AdC where
  (g op fi : ℕ → Ad)
  ds : ℕ → List Dv
  es : ℕ → List Dw
  h : AdQ
  j : ℕ
variable (c : CompiledCircuits.Cfg) (b : ℕ → ByteArray) (f : ℕ → Ad) (e : AdC)
/-- empty trees -/
def cE (k : ℕ) : W4 := emp (opsQuadK c.nt c.chid c.chid QuadByteHash.p12) k
def glR (i : ℕ) : Rel Ck := if i = 2 then Jn.upR (cE c) else if i = 4 then Jn.dvR (cE c) S.lb else if i = 10 then valR c.P else if i = 3 then Jn.hvR c.P (cE c) S.lv else hsR c.P (cE c) false S.lh
def flR (i : ℕ) : Rel Ck := if i = 10 then oR c.P c.dQuad c.K else hR (i = 3)
def tagC (i : ℕ) : ℕ := if i = 10 then 1041 else if i = 3 then 1042 else 1040
def file (i : ℕ) : Ad := if i = 1 then e.h.p else e.fi i
/-- the be columns: second limbs of the opening's ports -/
def bes (i : ℕ) : List ℕ := if i = 2 ∨ i = 4 then [] else (range 8).map fun j => (pc (e.op i)).getD (4 * (j + 1) + 1) 0
/-- the file, and the opening that shows its word -/
def filOk (i : ℕ) : Bool := let p := file e i; let q := e.op i
  ((flR c i).moved e.j false).checkC c.cv (b i) (cap i) (pc p) p.1 p.2 && (opnR (tagC i)).checkC c.cv (b i) (cap i) (pc q) q.1 q.2 && ((pc q).length = 36 ∧ (pc q).take 4 = (pc p).take 4)
def cacOk (i : ℕ) : Bool := let F := pc (f i); let g := e.g i; let p := file e i; let H := F.take 8 ++ (F.drop 14).take 4
  (glR c i).checkGJ c.cv (b i) (cap i) (bes e i) (e.ds i) (e.es i) g.1 g.2 && if i = 2 ∨ i = 4 then pc g = H ++ [] else filOk c b e i &&
    if i = 10 then pc g = F.take 8 ++ pc p && (flR c i).checkCL c.cv [] (b i) (cap i) e.j false p.1 p.2 []
    else pc g = H ++ (pc p).take 4 && (i = 3 || okQ c (hR false) (b i) e.j e.h)
/-- val's V input -/
def vin (w : Asg) := (cutQuad c.P false true c.dQuad 8 c.K).inp (wit (e.fi 10).2 decW w)
/-- history root and port rows of file H (1), G (3) -/
def gq (i : ℕ) (w : Asg) := let u := wit (file e i).2 decW w; (u.w 0, (range 8).map (frow u))
section
variable (o : LedgerRules.Ops W4) (P : Par) (E : ℕ → W4) (v : Vars W4 U Bool)
def evL : W4 → Path W4 Bool → Cs W4 | _, [] => [] | x, s :: p => st x s :: evL (CachedHistory.hc o (st x s)) p
def fullL (g : ℕ → W4) : ℕ → ℕ → Cs W4 | 0, _ => [] | k + 1, i => ca (CachedHistory.full o g k (2 * i)) (CachedHistory.full o g k (2 * i + 1)) :: (fullL g k (2 * i) ++ fullL g k (2 * i + 1))
def pageL (g : ℕ → W4) : Cs W4 := fullL o g 3 0 ++ (range 5).map fun l => ca (CachedHistory.pad o (CachedHistory.full o g 3 0) l) (emp o (3 + l))
def hsL (sv : Bool) (n : ℕ) : Cs W4 := LedgerRules.ChainCircuits.ancC o (v.n 1) (v.w 2) (v.w 1) (v.w 3) :: (liftC o (lfL P o v (v.w 4) n) ++ (((range 8).map fun j => (port o (v.n 1) sv (prow v j)).c o) ++
  (pageL o (hsF (val o) v sv) ++ [cr (v.w 4) (hsA (val o) P v) (CachedHistory.pad o (CachedHistory.full o (hsF (val o) v sv) 3 0) 5)])))
def valL : Cs W4 := cr (v.w 4) (v.w 5) (v.w 6) :: (1041, v.w 1 :: v.w 2 :: (val o).n (v.n 1) :: pws (val o) v) :: (liftC o (lfL P o v (v.w 5) 1) ++ (range 8).flatMap fun j =>
  let s : CachedHistory.Un W4 := ⟨v.n (10 + 12 * j + 3), v.n (10 + 12 * j + 4), v.w (10 + 12 * j), false⟩; s.c o :: evL o (CachedHistory.hc o (s.c o)) (pth v (10 + 12 * j + 4) 8))
def opnL (t : ℕ) : Call W4 := (t, (if t = 1041 then [v.w 1, v.w 2, (val o).n (v.n 1)] else [v.w 1]) ++ (range 8).flatMap fun j => [v.w (10 + 12 * j), v.w (11 + 12 * j)])
def oL (i : VPub W4 U Bool × VWit W4 U Bool) : Call W4 := (1041, i.1.D (val o) :: i.1.anc :: (val o).n i.2.e :: (wordsQuad (val o) i.2.hr (i.2.hist.take 8)).tail)
end
variable (I : Inst)
/-- The calls of an object: a function of w and, for hs, of its decoded table T -/
def calC (T : ℕ → ℕ → UInt64) (i : ℕ) (w : Asg) : Cs W4 := let o := I.o; let v := wit (e.g i).2 decW w
  if i = 2 then ListInstance.upL o v else if i = 4 then ListInstance.dvL o c.P v S.lb else opnL o (wit (e.op i).2 decW w) (tagC i) ::
    if i = 10 then oL o (vin c e w) :: valL o c.P v
    else (tagC i, v.w 1 :: pws (val o) v) :: (tagC i, wordsQuad (val o) (gq e i w).1 (gq e i w).2) :: ((if i = 3 then ListInstance.hvL o c.P v S.lv else hsL o c.P v false S.lh) ++ if i = 1 then rowsC o c.dQuad (rowsT c e.h T w) else [])
/-- A hypothesis here, supplied in RegistryEndService: the runs of the service's child behind the ports of file G -/
def Svc (D : Cs W4) (w : Asg) : Prop := let u := wit (e.fi 3).2 decW w; ∀ j < 4, u.b j = true → Jn.Srv I.o c.dQuad D (u.n j) (u.w (1 + j)) (u.w 0) (u.w (1 + (j + 4)))
end CompiledCircuits.DerivationTables
