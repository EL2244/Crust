import SigningProofs.ChainJoins
/-! The authority object: L_j = H_lk(A, kw, j, A_prev) free of m; R_j = (kw, f_j); Run with ax; clause keys. Definitions, statements.
    G is the class with all rules on and M = false; o lists the object's rules that are deleted. -/
namespace EitherOrderSigning.FreeLink
open LedgerRules LedgerRules.ChainCircuits LedgerRules.Safe List
inductive REither | dl_kw | au_tw | on_ax | p_ax | at_g | later | kw | r_kw | r_kd | d_au | d_row | base deriving DecidableEq
abbrev oxT := 203
variable {W : Type} [DecidableEq W] (E : Env W) (G : Cls W) (o : List REither)
def v (r : REither) (x : W) : W := if r ∈ o then z E else x
def okEither (l : List (REither × Bool)) : Bool := l.all fun c => c.1 ∈ o || c.2
def dlC (A kw : W) (k : Nat) (Ap : W) : Call W := (TermJoins.DL, [A, v E o .dl_kw kw, (val E.o).n (.ofNat k), Ap])
/-- The hash input of an account with threshold th. If sp = 0 it is the recursive design's, and th rows are required. Otherwise sp is the number of rows required (twOf), as for quorums by shared seeds. -/
def auEither (th sp : Nat) (pr xw : W) : Call W :=
  (TermJoins.au, [(val E.o).pk (.ofNat th) (.ofNat G.alg) (.ofNat G.d) (.ofNat (if .au_tw ∈ o then 0 else sp)), pr, xw])
def twOf (th sp : Nat) : Nat := max 1 (if sp = 0 then th else sp)
def side (ax : Bool) (au : W) : W := if ax then E.o.H oxT [au] else au
/-- ops: the places whose words (ak, uw) are known: honest keys' and pads (ak = 0) -/
structure Acc (W : Type) where
  (th sp : Nat)
  ks : List W
  xw : W
  ops : List (W × W)
def Acc.auC (a : Acc W) : Call W := auEither E G o a.th a.sp (AppendTrees.root (nd E.o TermJoins.pn) (z E) G.d a.ks) a.xw
def Acc.au (a : Acc W) : W := hs E (a.auC E G o)
def Acc.calls (a : Acc W) : List (Call W) := a.auC E G o :: (treeC E.o (z E) TermJoins.pn G.d a.ks ++ a.ops.flatMap fun p => pwC p.1 p.2)
structure Lw (E : Env W) where
  (Ap A kw : W)
  (k lo hi th sp : Nat)
  (cur prev : Open W)
  (pr xw bl pau : W)  -- pau: the word under prev's first handle
  ax : Bool
  row : Nat → LRow E
  vk : Nat → E.VK
def Lw.au (w : Lw E) : W := hs E (auEither E G o w.th w.sp w.pr w.xw)
def Lw.tw (w : Lw E) : Nat := twOf w.th w.sp
def Lw.real (w : Lw E) : List Nat := (range G.T).filter fun n => G.T * (w.k - w.lo) + n < w.tw E && (.later ∉ o || w.k == w.lo)
def Lw.kds (w : Lw E) : List W := (range G.T).map fun n => E.kd G.pid n (w.vk n)
def LFree (kt : List W → W) (item : W) (w : Lw E) : List (REither × Bool) :=
  [(.base, w.k < 2 ^ 16 && w.lo < 2 ^ 16 && w.hi < 2 ^ 16 && w.th < 2 ^ 16 && w.sp < 2 ^ 16 && w.cur.os.length == G.C),
   (.base, item == hs E (dlC E o w.A w.kw w.k w.Ap)), (.base, w.A == w.cur.word E),
   (.base, w.cur.os == w.cur.on E (side E w.ax (w.au E G o))), (.on_ax, w.ax == (G.T * (w.k - w.lo + 1) < w.tw E)),
   (.base, w.cur.al == hs E (alC E G w.cur.z w.lo w.hi)), (.base, w.lo ≤ w.k && w.k < w.hi),
   (.base, (range G.T).all fun n => (w.row n).path.length == G.d && E.lift (w.vk n) == E.up (w.row n).h + E.f (w.row n).x && E.P (w.row n).x),
   (.base, (w.real E G o).all fun n => climb E ((w.row n).pw E G) (w.row n).path == w.pr),
   (.base, G.T < w.tw E || ((w.real E G o).map fun n => AppendTrees.idx (w.row n).path).Pairwise (· < ·)),
   (.at_g, w.tw E ≤ G.T || (w.real E G o).all fun n => AppendTrees.idx (w.row n).path == G.T * (w.k - w.lo) + n),
   (.base, w.k == w.lo || w.Ap == w.prev.word E && w.prev.al == hs E (alC E G w.prev.z w.lo w.hi) &&
      w.prev.os.head? == some (hs E (owC w.pau w.bl))),
   (.p_ax, w.pau == side E false (w.au E G o) || w.pau == side E true (w.au E G o)),
   (.kw, w.kw == kt (w.kds E G))]
def Lw.calls (w : Lw E) : List (Call W) :=
  [dlC E o w.A w.kw w.k w.Ap, auEither E G o w.th w.sp w.pr w.xw, (oxT, [w.au E G o]), owC w.pau w.bl] ++
  w.cur.calls E G (side E w.ax (w.au E G o)) w.lo w.hi ++ w.prev.calls E G w.pau w.lo w.hi ++ (range G.T).flatMap fun n =>
    akC E G (w.row n).kap (w.row n).h :: (climbC E.o TermJoins.pn ((w.row n).pw E G) (w.row n).path ++ pwC ((w.row n).ak E G) (w.row n).uw)
structure Rw (E : Env W) where
  ks : List W
  vk : Nat → E.VK
  r : Nat → E.Wc × E.X
/-- one answered row (j, n) of a press; y.au is rebuilt from aw -/
structure RowPress (E : Env W) where
  y : Pz E
  j : Nat
  ax : Bool
  aw : List W
namespace RowPress
variable (p : RowPress E)
def vk : E.VK := E.rnd p.y.pid (E.t p.y.i + E.f (E.r p.y.pid (E.sr p.y.theta p.y.pid (E.kap0 p.y.i) (z E) (p.y.hd.As.getD p.j (z E)) p.y.n) p.y.a))
def mu : E.Z := muW E G p.y.kd p.y.pid p.y.n (p.y.hd.f E G p.j)
def logged : Bool := okEither o
  [(.base, p.y.hi < 2 ^ 16 && p.j < 2 ^ 16 && p.y.more && p.y.hi == p.y.lo + p.y.cells.length),
   (.base, p.y.cells.zipIdx.all fun c => p.y.hd.As[p.y.lo + c.2]? == some (c.1.word E) && c.1.al == hs E (alC E G c.1.z p.y.lo p.y.hi)),
   (.d_au, p.y.au == E.o.H TermJoins.au p.aw),
   (.d_row, p.y.lo ≤ p.j && p.y.cells[p.j - p.y.lo]?.any fun c => c.os == c.on E (side E p.ax p.y.au))]
def called : Bool := p.logged E G o && p.y.kd == E.kd p.y.pid p.y.n (p.vk E)
def calls : List (Call W) := [p.y.hd.fC E G p.j, (TermJoins.au, p.aw), (oxT, [p.y.au])] ++ p.y.cells.flatMap (·.calls E G (side E p.ax p.y.au) p.y.lo p.y.hi)
end RowPress
/-- kt: the hash of a cell's key digests that kw must equal -/
structure RunEither (E : Env W) where
  hist : List (RowPress E)
  shut : List E.I
  accts : List (Acc W)
  b : Head W
  kw : Nat → W
  l : Nat → Lw E
  r : Nat → Rw E
  ch : Ch E
  kt : List W → W
namespace RunEither
variable (x : RunEither E)
def c : Nat := x.b.As.length
def itC (k : Nat) : Call W := dlC E o (x.b.As.getD k (z E)) (x.kw k) k (x.b.As.getD ((if k = 0 then x.c E else k) - 1) (z E))
def mu (j n : Nat) : E.Z := muW E G ((x.r j).ks.getD n (z E)) G.pid n (x.b.f E G j)
def Accept : Prop := ∀ j < x.c E, okEither o (LFree E G o x.kt (hs E (x.itC E o j)) (x.l j) ++
  [(.r_kw, x.kw j == x.kt (x.r j).ks),
   (.r_kd, (range G.T).all fun n => (x.r j).ks.getD n (z E) == E.kd G.pid n ((x.r j).vk n)),
   (.base, (range G.T).all fun n => RW E G x.ch ((x.r j).ks.getD n (z E)) (x.b.f E G j) n ((x.r j).vk n) ((x.r j).r n))]) = true
def bad (a : Acc W) (w : W) : Bool :=
  w != z E && a.ops.all fun p => pwOf E p.1 p.2 != w || p.1 != z E && x.shut.all fun i => ak E G i != p.1
def pressed (a : Acc W) (w : W) (g : W × W × Nat × Nat) : Bool := a.ops.any fun p => pwOf E p.1 p.2 == w &&
  x.hist.any fun y => y.y.i ∈ x.shut && ak E G y.y.i == p.1 && y.logged E G o && y.y.log E == g
def good (a : Acc W) (m : W) (lo hi p : Nat) : Bool := x.bad E G a (a.ks.getD p (z E)) || x.pressed E G o a (a.ks.getD p (z E)) (a.au E G o, m, lo, hi)
def Met (a : Acc W) (m : W) (lo hi : Nat) : Prop := twOf a.th a.sp ≤ ((range (2 ^ G.d)).filter (x.good E G o a m lo hi)).length
def calls : List (Call W) := (range (x.c E)).flatMap (fun j => [x.itC E o j, x.b.fC E G j] ++ (x.l j).calls E G o) ++
  x.hist.flatMap (·.calls E G) ++ x.accts.flatMap (·.calls E G o) ++ x.shut.map (keyC E G)
def kcalls : List (KC E) := (range (x.c E)).flatMap (fun j => (range G.T).flatMap fun n =>
    .kd G.pid n ((x.r j).vk n) :: muK E G G.pid n ((x.l j).vk n) (x.b.f E G j)) ++
  x.hist.flatMap fun p => [.kd p.y.pid p.y.n (p.vk E), muC E G p.y.kd p.y.pid p.y.n (p.y.hd.f E G p.j)]
structure Clean (D : List (Call W)) (K : List (KC E)) : Prop where
  on : G.off = none' ∧ G.M = false
  num : NumInj E.o
  enc : ∀ h h', E.enc h = E.enc h' → h = h'
  C : 0 < G.C ∧ 0 < G.T
  len : x.c E ≤ 2 ^ 64 ∧ ∀ a ∈ x.accts, a.th < 2 ^ 64 ∧ a.sp < 2 ^ 64
  nc : NC E.o.H (z E) (x.calls E G o ++ D)
  nk : NK (x.kcalls E G ++ K)
  kt : ∀ j < x.c E, let a := (x.r j).ks; let b := (x.l j).kds E G; x.kt a = x.kt b → a = b
/-- m binds the cells; unused by the proofs, obeyed by the counter-models -/
def Bind : Prop := ∀ y ∈ x.hist, y.y.hd.m = x.b.m → y.y.hd.As = x.b.As
/-- the trial game is won by a row, with the reduction's x - c (x' - x_lo) -/
def Forged : Prop := ∃ j < x.c E, ∃ n < G.T, ∃ i ∈ x.shut, (∀ y ∈ x.hist, y.y.i = i → y.called E G o → y.mu E G ≠ x.mu E G j n) ∧
  ∃ c, x.ch (x.mu E G j n) ((x.r j).r n).1 = some c ∧ let s := ((x.r j).r n).2 - E.cX c (((x.l j).row n).x - E.low (E.t i))
    E.f s - E.cY c (E.t i) = E.rep ((x.r j).r n).1 ∧ (E.val (E.t i) → ∀ k, E.S k → E.Gam (s - E.cX c k))
def Good : Prop := ∀ j < x.c E, let w := x.l j
  x.b.As.getD j (z E) = w.cur.word E ∧ w.cur.os = w.cur.on E (side E w.ax (w.au E G o)) ∧ w.cur.al = hs E (alC E G w.cur.z w.lo w.hi) ∧
  w.lo ≤ j ∧ j < w.hi ∧ ∀ a ∈ x.accts, a.au E G o = w.au E G o →
    if w.ax then ∀ p < G.T, x.good E G o a x.b.m w.lo w.hi p else x.Met E G o a x.b.m w.lo w.hi
structure Holds (j : Nat) (p : Open W) (a : Acc W) (bl : W) : Prop where
  lt : j < x.c E
  acct : a ∈ x.accts
  word : x.b.As.getD j (z E) = p.word E
  mem : hs E (owC (a.au E G o) bl) ∈ p.os
def Approved (j : Nat) (a : Acc W) : Prop := ∃ lo hi, lo ≤ j ∧ j < hi ∧ x.Met E G o a x.b.m lo hi
end RunEither
def tgt (p : Open W) (a : Acc W) (bl : W) : List (Call W) := [p.rkC, p.aC E, owC (a.au E G o) bl]
/-- an opening of a cell word by an honest host: range, handles on H_au(aw) or its ax -/
structure Own (W : Type) where
  c : Open W
  aw : List W
  (lo hi : Nat)
  ax : Bool
def Own.au (q : Own W) : W := E.o.H TermJoins.au q.aw
def Own.Ok (D : List (Call W)) (q : Own W) : Prop := q.c.al = hs E (alC E G q.c.z q.lo q.hi) ∧ q.c.os = q.c.on E (side E q.ax (q.au E)) ∧
  q.c.blinds ≠ [] ∧ (q.lo < 2 ^ 16 ∧ q.hi < 2 ^ 16) ∧ (TermJoins.au, q.aw) :: (oxT, [q.au E]) :: q.c.calls E G (side E q.ax (q.au E)) q.lo q.hi ⊆ D

def RefineEither : Prop := ∀ (W : Type) [DecidableEq W] (E : Env W) (G : Cls W) (x : RunEither E) D K,
  x.Clean E G [] D K → x.Accept E G [] → x.Forged E G [] ∨ x.Good E G []
def AuthEither (o : List REither) : Prop := ∀ (W : Type) [DecidableEq W] (E : Env W) (G : Cls W) (x : RunEither E) j p a bl,
  x.Bind E → x.Clean E G o (tgt E G o p a bl) [] → x.Accept E G o → x.Holds E G o j p a bl → x.Forged E G o ∨ x.Approved E G o j a
def IdsEither (o : List REither) : Prop := ∀ (W : Type) [DecidableEq W] (E : Env W) (G : Cls W) (x : RunEither E),
  x.Clean E G o [] [] → x.Accept E G o → x.Forged E G o ∨ ∀ j < x.c E, ∀ n < G.T, ∀ i ∈ x.shut,
    ((x.l j).row n).ak E G = ak E G i → ∃ y ∈ x.hist, y.y.i = i ∧ y.called E G o ∧ y.vk E = (x.r j).vk n ∧ y.y.n = n ∧ y.j = j ∧ y.y.hd.m = x.b.m
end EitherOrderSigning.FreeLink
