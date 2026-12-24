import LedgerRules.PerCellCircuitRun
/-! The consensus model on digests, for the standard mode. A hash input is (key name, words). -/
set_option linter.deprecated false
namespace Link
open TowerField Leaf
abbrev CAct := Cell.Act
abbrev Qy := String × List K
def ev (G : Cell.Par) (q : Qy) : Dg := Cell.H G q.1 q.2
/-- the two inputs of the commitment under domain dom to the hash of m with mask s -/
def comQ (P : Cell.Par) (dom : String) (m : List K) (s : Cell.Mask) : List Qy := [(dom, m), (dom, Cell.comIn P (Cell.H P dom m) s)]
def cmM (v : K) (rho rcm pk : Dg) : List K := [0, v] ++ rho.l ++ rcm.l ++ pk.l
def leafQ (c : Dg) (mode amt w2 w3 : K) : Qy := ("leaf", c.l ++ [mode, amt, w2, w3])
/-- the public-key inputs of an opening (the calls under witnessed keys are not needed) -/
def openQ (P : Cell.Par) (A : CAct) : List Qy := [("pol", A.polIn P), ("leaf", A.lamIn P), ("nf", Cell.comIn P (A.lam P) (Cell.xof96 (A.k P) (A.lam P)))] ++
  comQ P "ow" (A.owIn P) A.snk ++ comQ P "pk" (A.pkIn P) A.sbl ++ comQ P "cm" (A.cmIn P) A.srcm
def actQ (P : Cell.Par) (nf : Dg) (A : CAct) : List Qy := openQ P A ++ comQ P "cm" (cmM A.v' nf A.rcm' A.pk') A.srcm' ++
  (if A.val = 0 then [] else (List.range P.depth).map fun l => ("nt", Cell.nodeIn P (A.lam P) A.path l))
def cellQ (P P' : Cell.Par) (x : Cell.Stmt K) (u : Cell.Wit) : List Qy := actQ P x.nf0 u.a0 ++ actQ P' x.nf1 u.a1 ++
  (if x.i = 0 then [] else comQ P "lk" (Cell.lkW u.s0) u.saltIn) ++ (if x.i.toNat + 1 = x.m.toNat then [] else comQ P "lk" (Cell.lkW u.s2) u.saltOut)
structure CEnv where
  net : String
  a : Nat → K
  (kind depth : Nat)
  subsidy : Nat → Nat
  (bmin bX : Nat)
  /-- (alg, id): the registered circuit id lists the signature algorithm alg -/
  reg : List (Nat × Nat)
  Vf : Nat → Nat → Dg → Dg → (Nat → K) → Prop
  /-- "circuit id has a valid assignment with public words y, from which the algorithms g of the two actions and (x', u) are read" -/
  Acc : Nat × Nat → Nat → (Nat → K) → Cell.Stmt K → Cell.Wit → Prop
def CEnv.par (C : CEnv) (g id : Nat) : Cell.Par := ⟨C.net, C.kind, g, C.depth, id, C.a⟩
def CEnv.G (C : CEnv) : Cell.Par := C.par 0 0
def CEnv.lists (C : CEnv) (g : Nat × Nat) (id : Nat) : Prop := (g.1, id) ∈ C.reg ∧ (g.2, id) ∈ C.reg
structure CEnv.ok (C : CEnv) : Prop where
  alg : ∀ r ∈ C.reg, r.1 < 2 ^ 64
  sound : ∀ g id y x u, C.Acc g id y x u → Cell.PerCellCircuits.Accept2 (C.par g.1 id) (C.par g.2 id) (C.Vf g.1 id) (C.Vf g.2 id) y x u
/-- a cell: wire fields, the circuit, and what is read from its assignment -/
structure CC where
  (nf0 nf1 cm0 cm1 lkIn lkOut : Dg)
  /-- the signature algorithms of the two actions -/
  alg : Nat × Nat
  id : Nat
  y : Nat → K
  x' : Cell.Stmt K
  u : Cell.Wit
structure CTx where
  cells : List CC
  /-- the sighash: any value (not used for supply) -/
  sh : Dg
  (xin xout nX : K)
  h : Nat
  (s0 s1 : K)
def stmtQ (x : Cell.Stmt K) : Qy := ("st", x.l)
def tdQ (u : Cell.Wit) : Qy := ("td", u.td0.l ++ u.td1.l)
def emptyQ : Qy := ("leaf", [])
variable (C : CEnv)
namespace CTx
variable (tx : CTx)
def nfs : List Dg := tx.cells.flatMap fun c => [c.nf0, c.nf1]
def cms : List Dg := tx.cells.flatMap fun c => [c.cm0, c.cm1]
def pub : Int := (tx.xout.toNat : Int) - tx.xin.toNat
def phi (b : Nat) : Nat := 2 * (tx.cells.length * b) + tx.nX.toNat * C.bX
def share : Nat := tx.cells.length * C.bmin + tx.nX.toNat * C.bX
/-- x_i as the validator computes it -/
def stmt (k : Dg × Nat) (i : Nat) (c : CC) : Cell.Stmt K := ⟨n64 C.kind, n64 i, n64 tx.cells.length, n64 tx.h, n64 (tx.phi C k.2), .ofInt 64 tx.pub,
  k.1, tx.sh, c.nf0, c.nf1, c.cm0, c.cm1, c.lkIn, c.lkOut, tx.s0, tx.s1⟩
def Cells (k : Dg × Nat) : Nat → List CC → Prop
  | _, [] => True
  | i, c :: l => (C.lists c.alg c.id ∧ C.Acc c.alg c.id c.y c.x' c.u ∧ (⟨c.y 1, c.y 2, c.y 3, c.y 4⟩ : Dg) = Cell.Hstmt (C.par c.alg.1 c.id) (tx.stmt C k i c).l) ∧
      (∀ c' ∈ l.head?, c.lkOut = c'.lkIn) ∧ Cells k (i + 1) l
def cellsQ (k : Dg × Nat) : Nat → List CC → List Qy
  | _, [] => []
  | i, c :: l => [stmtQ c.x', stmtQ (tx.stmt C k i c), tdQ c.u] ++ cellQ (C.par c.alg.1 c.id) (C.par c.alg.2 c.id) (tx.stmt C k i c) c.u ++ cellsQ k (i + 1) l
end CTx
def outQ (phi : Nat) : List Dg → List Qy
  | [] => []
  | c :: l => leafQ c 0 (n64 phi) 0 0 :: l.map (leafQ · 0 0 0 0)
def mintQ (t : Nat) : Nat → List (Nat × Dg) → List Qy
  | _, [] => []
  | j, (mu, c) :: l => leafQ c 1 (n64 mu) (n64 t) (n64 j) :: mintQ t (j + 1) l
def tree : Nat → (Nat → Dg) → Nat → Dg
  | 0, f, o => f o
  | k+1, f, o => Cell.H C.G "nt" ((tree k f o).l ++ (tree k f (o + 2 ^ k)).l)
def treeQ : Nat → (Nat → Dg) → Nat → List Qy
  | 0, _, _ => []
  | k+1, f, o => ("nt", (tree C k f o).l ++ (tree C k f (o + 2 ^ k)).l) :: (treeQ k f o ++ treeQ k f (o + 2 ^ k))
structure CLed where
  ctx : List (Dg × Nat) := []
  leaves : List Dg := []
  filed : List Dg := []
  (pool ext fees burnt bburn issued : Int := 0)
  acc : List (Nat × (Dg × Nat) × CTx) := []
inductive CEvt
  | tx (tx : CTx)
  | openOnly (xin xout : Nat)
  | close (mints : List (Nat × Dg)) (xout : Nat) (lay : List Dg) (b : Nat) (claim : Nat)
def CLed.c (s : CLed) (h : Nat) : Dg × Nat := s.ctx.getD h (Z, 0)
def CLed.mints (s : CLed) (m : List (Nat × Dg)) : List Dg := (mintQ s.ctx.length 0 m).map (ev C.G)
/-- The validity test on digests. Native range tests: m (wire), |pub|, phi, height in a word; no other range test is assumed. -/
def CCore (s : CLed) : CEvt → Prop
  | .tx tx => tx.cells ≠ [] ∧ tx.h % 8 = 0 ∧ s.ctx.length ≤ tx.h + 64 ∧ tx.h + 11 ≤ s.ctx.length ∧
      (tx.cells.length ≤ 2048 ∧ tx.h < 2 ^ 64 ∧ tx.phi C (s.c tx.h).2 < 2 ^ 51 ∧ tx.pub.natAbs < 2 ^ 51) ∧ tx.Cells C (s.c tx.h) 0 tx.cells
  | .openOnly xin xout => xout ≤ xin
  | .close mints xout lay b claim => s.ctx.length < 2 ^ 64 ∧ mints.length ≤ 16 ∧ (∀ m ∈ mints, 0 < m.1 ∧ m.1 < 2^51) ∧
      C.bmin ≤ b ∧ (b < 2^36 ∧ 2 * claim ≤ s.bburn.toNat) ∧
      (xout : Int) + ((mints.map (·.1)).sum : Nat) = C.subsidy s.ctx.length + s.fees + claim ∧ lay.length ≤ 2 ^ C.depth ∧
      (∀ x ∈ lay, x ∈ s.leaves ++ s.mints C mints ∨ x = ev C.G emptyQ) ∧ (∀ x ∈ s.leaves ++ s.mints C mints, x ∈ lay)
def CFresh (s : CLed) : CEvt → Prop
  | .tx tx => tx.nfs.Nodup ∧ ∀ x ∈ tx.nfs, x ≠ Z ∧ x ∉ s.filed
  | _ => True
def capply (s : CLed) : CEvt → CLed
  | .tx tx => let phi := tx.phi C (s.c tx.h).2
      { s with leaves := s.leaves ++ (outQ phi tx.cms).map (ev C.G), filed := s.filed ++ tx.nfs,
               pool := s.pool - (tx.pub + phi), ext := s.ext + tx.pub,
               fees := s.fees + tx.share C, bburn := s.bburn + (phi - tx.share C : Int),
               acc := s.acc ++ [(s.ctx.length, s.c tx.h, tx)] }
  | .openOnly xin xout => { s with ext := s.ext + xout - xin, fees := s.fees + xin - xout }
  | .close mints xout lay b claim =>
      { s with ctx := s.ctx ++ [(tree C C.depth (lay.getD · (ev C.G emptyQ)) 0, b)], leaves := s.leaves ++ s.mints C mints,
               pool := s.pool + ((mints.map (·.1)).sum : Nat), ext := s.ext + xout, fees := 0,
               burnt := s.burnt + s.bburn - claim, bburn := 0, issued := s.issued + C.subsidy s.ctx.length }
/-- every hash input that the validator or a cell's assignment evaluates in the step -/
def evQ (s : CLed) : CEvt → List Qy
  | .tx tx => (tx.cellsQ C (s.c tx.h) 0 tx.cells ++ outQ (tx.phi C (s.c tx.h).2) tx.cms)
  | .openOnly .. => []
  | .close mints _ lay _ _ => emptyQ :: (mintQ s.ctx.length 0 mints ++ treeQ C C.depth (lay.getD · (ev C.G emptyQ)) 0)
inductive CReach : CLed → List Qy → Prop
  | init : CReach {} []
  | step {s l} (e) : CReach s l → CCore C s e → CFresh s e → CReach (capply C s e) (l ++ evQ C s e)

theorem nn {k : Nat} (h : k < 2 ^ 64) : (n64 k).toNat = k := by simp only [BitVec.toNat_ofNat]; omega
theorem H_par (g id) : Cell.H (C.par g id) = Cell.H C.G := by funext s m; unfold Cell.H Cell.kd; rfl
theorem Hstmt_par (g id) : Cell.Hstmt (C.par g id) = Cell.Hstmt C.G := by funext m; unfold Cell.Hstmt; rw [H_par]
theorem comIn_par (g id) : Cell.comIn (C.par g id) = Cell.comIn C.G := by
  have : ∀ s q, Cell.hank (C.par g id) q s = Cell.hank C.G q s := by intro s; induction s with
    | nil => exact fun _ => rfl
    | cons x s ih => intro q; simp only [Cell.hank, ih]; rfl
  funext m s; simp only [Cell.comIn, this]
theorem Com_par (g id) : Cell.Com (C.par g id) = Cell.Com C.G := by
  funext d m s; show Cell.H _ d (Cell.comIn _ m s) = Cell.H _ d (Cell.comIn _ m s); rw [H_par, comIn_par]
theorem comQ_par (g id) : comQ (C.par g id) = comQ C.G := by funext d m s; simp only [comQ, H_par, comIn_par]
variable {C}
theorem filed_nodup {s l} (r : CReach C s l) : s.filed.Nodup := by
  induction r with
  | init => exact .nil
  | step e _ _ f ih =>
    cases e with
    | tx t => exact List.nodup_append.2 ⟨ih, f.1, fun a m b n e => (f.2 b n).2 (e ▸ m)⟩
    | _ => exact ih
end Link
