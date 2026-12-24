import LedgerRules.SafeNum
import LedgerRules.Facts
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Basic
/-! The signing device of notes/keys/either-order-signing.md: the relations L and R, the device's checks, and the games, given witnesses.
    With the option M on, the link does not read the message. Definitions only.
    Rows and cells count from 0. Every check and every hash input has a name and can be switched off. -/
namespace EitherOrderSigning
open LedgerRules LedgerRules.ChainCircuits LedgerRules.Safe

inductive Rule
  | f_prev | f_A | f_m | f_j | al_lo | al_hi | au_th | salt | kap_tlo
  | mu_kd | mu_pid | mu_n | mu_f | sr_th | sr_pid | sr_kap | sr_bd | sr_f | sr_n | co_bd | co_salt | co_mu
  | l_shape | l_item | l_cell | l_h | l_al | l_lo | l_hi | l_au | l_th1 | l_thT | l_ring | l_rng | l_root | l_rise
  | l_pcell | l_prng | l_pau | r_eq | r_rng | kinds | alone | wire_f | wire_vk
  | d_shape | d_more | d_range | d_cell | d_al | d_h | d_kd
  deriving DecidableEq, Repr

/-- A linear signature with a shift. Ranges of vk, h, w are their types. -/
structure Lin where
  (X Y C VK Hh Wc : Type)
  [gX : AddCommGroup X] [gY : AddCommGroup Y] [dX : DecidableEq X] [dY : DecidableEq Y] [dV : DecidableEq VK]
  f : X →+ Y
  cX : C → X →+ X
  cY : C → Y →+ Y
  comm : ∀ c x, f (cX c x) = cY c (f x)
  lift : VK → Y
  up : Hh → Y
  rep : Wc → Y
  top : Y → Hh
  low : Y → X
  split : ∀ t, up (top t) = t - f (low t)
  (V P : X → Bool)          -- ranges of R and of the key link
  (S Gam : X → Prop)        -- keys; solutions
  val : Y → Prop := fun _ => True  -- ids that are keys
  g3 : ∀ c x x' t s, val t → V x = true → P x' = true → S s → Gam (x - cX c (x' - low t) - cX c s)
attribute [instance] Lin.gX Lin.gY Lin.dX Lin.dY Lin.dV

/-- Hashes, oracles, keys. Z = 64-byte strings. The parameter identifier pid fixes how points are read and how keys are rounded. -/
structure Env (W : Type) extends Lin where
  o : Ops W
  (Z I Rp : Type)
  [dZ : DecidableEq Z] [dI : DecidableEq I]
  z0 : Z
  enc : Hh → List W
  kd : W → Nat → VK → W                 -- pid, n, vk
  mu : W → W → Nat → W → Z              -- kd, pid, n, f
  sr : Z → W → Z → W → W → Nat → Z      -- theta, pid, kap0, bd, f, n
  r : W → Z → Nat → X                   -- the shift
  rnd : W → Y → VK
  slt : Z → X → W × W                   -- the salt
  sa : Z → Nat → Z                      -- the try's string
  co : Z → W → Z → Z                    -- the trial coins' key
  rh : Z → Z → Z                        -- rho''
  t : I → Y
  (K0 kap0 : I → Z)
  uw : I → W                            -- upgrade word of the key's place word
  core : I → W → W → X → Z → Z → Rp     -- key, build, class, r, mu, rho''
attribute [instance] Env.dZ Env.dI

/-- The class in force, and the rules switched off. -/
structure Cls (W : Type) where
  pid : W
  (T C d alg : Nat)
  M : Bool                  -- on: L and r read f0, free of m; mu reads H(f0, m)
  off : Rule → Bool

namespace TermJoins
abbrev au := 192      -- tags
abbrev pn := 193
abbrev kl := 194
abbrev ak := 196
abbrev fm := 197
end TermJoins

/-- an opening of a cell word -/
structure Open (W : Type) where
  (z al rest : W)
  (os blinds : List W)  -- blinds: the blinding words bl, one per handle; os: their ow digests
/-- the signed part: cell words and the native digest m -/
structure Head (W : Type) where
  m : W
  As : List W
structure Acct (W : Type) where
  th : Nat
  ks : List W
  xw : W

variable {W : Type} [DecidableEq W] (E : Env W) (G : Cls W)
def ok (l : List (Rule × Bool)) : Bool := l.all fun c => G.off c.1 || c.2
def u {α : Type} (r : Rule) (d x : α) : α := if G.off r then d else x
def hs (c : Call W) : W := E.o.H c.1 c.2
def z : W := (val E.o).z
def owC (au bl : W) : Call W := (DomainTagNumber.ow, [au, bl])
def alC (c : W) (lo hi : Nat) : Call W := (DomainTagNumber.al, [c, (val E.o).n2 (.ofNat (u G .al_lo 0 lo)) (.ofNat (u G .al_hi 0 hi))])
def dsC (Ap A m : W) (k : Nat) : Call W :=
  (DomainTagNumber.DS, [u G .f_A (z E) A, if G.M then z E else u G .f_m (z E) m, (val E.o).n (.ofNat (u G .f_j 0 k)), u G .f_prev (z E) Ap])
def gC (f m : W) : Call W := (TermJoins.fm, [f, u G .f_m (z E) m])
def gOf (f m : W) : W := if G.M then hs E (gC E G f m) else f
def auC (th : Nat) (pr xw : W) : Call W := (TermJoins.au, [(val E.o).pk (.ofNat (u G .au_th 0 th)) (.ofNat G.alg) (.ofNat G.d) 0, pr, xw])
/-- place word -/
def pwC (ak uw : W) : List (Call W) := [(TermJoins.kl, [ak, uw])]
def pwOf (ak uw : W) : W := E.o.H TermJoins.kl [ak, uw]
def akC (kap : W × W) (h : E.Hh) : Call W := (TermJoins.ak, u G .salt (z E) kap.1 :: u G .salt (z E) kap.2 :: E.enc h)
def climb (x : W) (p : List (Bool × W)) : W := AppendTrees.climb (nd E.o TermJoins.pn) x p
def Open.rkC (c : Open W) : Call W := (DomainTagNumber.rk, c.al :: c.os)
def Open.aC (c : Open W) : Call W := (DomainTagNumber.A, [hs E c.rkC, c.rest])
def Open.word (c : Open W) : W := hs E (c.aC E)
def Open.on (c : Open W) (au : W) : List W := c.blinds.map fun b => hs E (owC au b)
def Open.calls (c : Open W) (au : W) (lo hi : Nat) : List (Call W) := [c.rkC, c.aC E, alC E G c.z lo hi] ++ c.blinds.map (owC au)
def Head.fC (b : Head W) (k : Nat) : Call W :=
  dsC E G (b.As.getD ((if k = 0 then b.As.length else k) - 1) (z E)) (b.As.getD k (z E)) b.m k
/-- what L and r read of cell k (M off: the S item) -/
def Head.f (b : Head W) (k : Nat) : W := hs E (b.fC E G k)
/-- the S item, read by mu -/
def Head.g (b : Head W) (k : Nat) : W := gOf E G (b.f E G k) b.m
def Acct.auC (a : Acct W) : Call W := EitherOrderSigning.auC E G a.th (AppendTrees.root (nd E.o TermJoins.pn) (z E) G.d a.ks) a.xw
def Acct.au (a : Acct W) : W := hs E (a.auC E G)
def Acct.calls (a : Acct W) : List (Call W) := a.auC E G :: treeC E.o (z E) TermJoins.pn G.d a.ks
def kap (k0 : E.Z) (t : E.Y) : W × W := E.slt k0 (u G .kap_tlo 0 (E.low t))
/-- ak of an export (t, kap0) -/
def exC (k0 : E.Z) (t : E.Y) : Call W := akC E G (kap E G k0 t) (E.top t)
def keyC (i : E.I) : Call W := exC E G (E.kap0 i) (E.t i)
def ak (i : E.I) : W := hs E (keyC E G i)
def pw (i : E.I) : W := pwOf E (ak E G i) (E.uw i)

/-- calls of the signer's oracles -/
inductive KC (E : Env W)
  | kd (c : W) (n : Nat) (v : E.VK) | mu (k c : W) (n : Nat) (f : W)
  | sr (t : E.Z) (c : W) (k : E.Z) (b f : W) (n : Nat) | slt (k : E.Z) (x : E.X) | sa (s : E.Z) (a : Nat)
  | co (k : E.Z) (b : W) (s : E.Z) | rh (k m : E.Z)
variable {E} in
/-- one oracle, one output (kd: in one class and row) -/
def KC.Same : KC E → KC E → Prop
  | kd c n v, kd c' n' v' => c = c' ∧ n = n' ∧ E.kd c n v = E.kd c n v'
  | mu k c n f, mu k' c' n' f' => E.mu k c n f = E.mu k' c' n' f'
  | sr t c k b f n, sr t' c' k' b' f' n' => E.sr t c k b f n = E.sr t' c' k' b' f' n'
  | slt k x, slt k' x' => E.slt k x = E.slt k' x'
  | sa s a, sa s' a' => E.sa s a = E.sa s' a'
  | co k b s, co k' b' s' => E.co k b s = E.co k' b' s'
  | rh k m, rh k' m' => E.rh k m = E.rh k' m'
  | _, _ => False
variable {E} in
/-- no collision among the calls D -/
def NK (D : List (KC E)) : Prop := ∀ a ∈ D, ∀ b ∈ D, a.Same b → a = b
def muC (k pid : W) (n : Nat) (f : W) : KC E := .mu (u G .mu_kd (z E) k) (u G .mu_pid (z E) pid) (u G .mu_n 0 n) (u G .mu_f (z E) f)
def muW (k pid : W) (n : Nat) (f : W) : E.Z := E.mu (u G .mu_kd (z E) k) (u G .mu_pid (z E) pid) (u G .mu_n 0 n) (u G .mu_f (z E) f)
def muK (pid : W) (n : Nat) (v : E.VK) (f : W) : List (KC E) := [.kd pid n v, muC E G (E.kd pid n v) pid n f]
def muOf (pid : W) (n : Nat) (v : E.VK) (f : W) : E.Z := muW E G (E.kd pid n v) pid n f
def srC (th : E.Z) (pid : W) (k0 : E.Z) (bd f : W) (n : Nat) : KC E :=
  .sr (u G .sr_th E.z0 th) (u G .sr_pid (z E) pid) (u G .sr_kap E.z0 k0) (u G .sr_bd (z E) bd) (u G .sr_f (z E) f) (u G .sr_n 0 n)
def srOf (th : E.Z) (pid : W) (k0 : E.Z) (bd f : W) (n : Nat) : E.Z :=
  E.sr (u G .sr_th E.z0 th) (u G .sr_pid (z E) pid) (u G .sr_kap E.z0 k0) (u G .sr_bd (z E) bd) (u G .sr_f (z E) f) (u G .sr_n 0 n)

/-! Facts -/
structure LRow (E : Env W) where
  kap : W × W
  h : E.Hh
  x : E.X                   -- (r, -e')
  uw : W
  path : List (Bool × W)
structure LWit (E : Env W) where
  (Ap A m : W)
  (k lo hi th : Nat)
  (cur prev : Open W)
  (au pr xw bl : W)         -- bl opens the first handle of prev
  row : Nat → LRow E
def LRow.ak (y : LRow E) : W := hs E (akC E G y.kap y.h)
def LRow.pw (y : LRow E) : W := pwOf E (y.ak E G) y.uw
/-- rows that must open places -/
def LWit.real (w : LWit E) : List Nat := if w.k = w.lo then List.range (min (max (u G .l_th1 0 1) w.th) G.T) else []
def L (f : W) (vk : Nat → E.VK) (w : LWit E) : List (Rule × Bool) := let rs := List.range G.T
  [(.l_shape, w.k < 2 ^ 16 && w.lo < 2 ^ 16 && w.hi < 2 ^ 16 && w.th < 2 ^ 16 && w.cur.os.length == G.C && w.prev.os.length == G.C &&
      rs.all fun n => (w.row n).path.length == G.d),
   (.l_item, f == hs E (dsC E G w.Ap w.A w.m w.k)),
   (.l_cell, w.A == w.cur.word E), (.l_h, w.cur.os == w.cur.on E w.au), (.l_al, w.cur.al == hs E (alC E G w.cur.z w.lo w.hi)),
   (.l_lo, w.lo ≤ w.k), (.l_hi, w.k < w.hi),
   (.l_au, w.au == hs E (auC E G w.th w.pr w.xw)), (.l_thT, w.th ≤ G.T),
   (.l_ring, rs.all fun n => E.lift (vk n) == E.up (w.row n).h + E.f (w.row n).x), (.l_rng, rs.all fun n => E.P (w.row n).x),
   (.l_root, (w.real E G).all fun n => climb E ((w.row n).pw E G) (w.row n).path == w.pr),
   (.l_rise, ((w.real E G).map fun n => AppendTrees.idx (w.row n).path).Pairwise (· < ·)),
   (.l_pcell, w.k == w.lo || w.Ap == w.prev.word E),
   (.l_prng, w.k == w.lo || w.prev.al == hs E (alC E G w.prev.z w.lo w.hi)),
   (.l_pau, w.k == w.lo || w.prev.os.head? == some (hs E (owC w.au w.bl)))]
def LWit.calls (w : LWit E) : List (Call W) :=
  [dsC E G w.Ap w.A w.m w.k, auC E G w.th w.pr w.xw, owC w.au w.bl] ++ w.cur.calls E G w.au w.lo w.hi ++
  w.prev.calls E G w.au w.lo w.hi ++ (List.range G.T).flatMap fun n =>
    akC E G (w.row n).kap (w.row n).h :: (climbC E.o TermJoins.pn ((w.row n).pw E G) (w.row n).path ++
      pwC ((w.row n).ak E G) (w.row n).uw)
/-- SIB o Hc; none over the cap -/
abbrev Ch := E.Z → E.Wc → Option E.C
/-- one row of R; y = (w1, (z', -u)) -/
def R (ch : Ch E) (f : W) (n : Nat) (v : E.VK) (y : E.Wc × E.X) : List (Rule × Bool) :=
  [(.r_eq, (ch (muOf E G G.pid n v f) y.1).any fun c => E.f y.2 - E.cY c (E.lift v) == E.rep y.1), (.r_rng, E.V y.2)]
/-- evidence for one S item. fR, vkR: what R is checked on; other: a cell kind with another S -/
structure Ev (E : Env W) where
  vk : Nat → E.VK
  l : LWit E
  fR : W
  vkR : Nat → E.VK
  r : Nat → E.Wc × E.X
  other : Bool
def S (ch : Ch E) (f g : W) (e : Ev E) : Bool := if e.other then G.off .kinds else ok G (L E G f e.vk e.l ++
  [(.wire_f, e.fR == g), (.wire_vk, (List.range G.T).all fun n => e.vkR n == e.vk n),
   (.alone, (List.range G.T).all fun n => ok G (R E G ch e.fR n (e.vkR n) (e.r n)))])
def Ev.mu (e : Ev E) (n : Nat) : E.Z := muOf E G G.pid n (e.vkR n) e.fR

/-! The device -/
/-- One press: key, build, request. au is rebuilt from request words, so any word; more = the checks not modelled,
    which only refuse. -/
structure Pz (E : Env W) where
  i : E.I
  bd : W
  hd : Head W
  (lo hi : Nat)
  cells : List (Open W)
  more : Bool
  (pid au kd : W)
  n : Nat
  theta : E.Z
  a : Nat
namespace Pz
variable (y : Pz E)
def f : W := y.hd.f E G y.lo
def g : W := y.hd.g E G y.lo
def sr : E.Z := srOf E G y.theta y.pid (E.kap0 y.i) y.bd (y.f E G) y.n
def r : E.X := E.r y.pid (y.sr E G) y.a
def vk : E.VK := E.rnd y.pid (E.t y.i + E.f (y.r E G))
def mu : E.Z := muW E G y.kd y.pid y.n (y.g E G)
def co : E.Z := E.co (E.K0 y.i) (u G .co_bd (z E) y.bd) (u G .co_salt E.z0 (E.sa (y.sr E G) y.a))
def rho : E.Z := E.rh (y.co E G) (u G .co_mu E.z0 (y.mu E G))
def reply : E.Rp := E.core y.i y.bd y.pid (y.r E G) (y.mu E G) (y.rho E G)
/-- d_shape, d_more, d_range, d_cell, d_al and d_h pass: the display is shown and the press logged -/
def logged : Bool := ok G
  [(.d_shape, y.hi < 2 ^ 16 && !y.cells.isEmpty), (.d_more, y.more),
   (.d_range, y.hi == y.lo + y.cells.length), (.d_cell, y.cells.zipIdx.all fun c => y.hd.As[y.lo + c.2]? == some (c.1.word E)),
   (.d_al, y.cells.all fun c => c.al == hs E (alC E G c.z y.lo y.hi)), (.d_h, y.cells.head?.all fun c => c.os == c.on E y.au)]
/-- d_kd passes too: trials run at mu -/
def called : Bool := y.logged E G && ok G [(.d_kd, y.kd == E.kd y.pid y.n (y.vk E G))]
/-- account, message and range that the user was shown -/
def log : W × W × Nat × Nat := (y.au, y.hd.m, y.lo, y.lo + y.cells.length)
def calls : List (Call W) := y.hd.fC E G y.lo :: gC E G (y.f E G) y.hd.m :: y.cells.flatMap (·.calls E G y.au y.lo y.hi)
def kcalls : List (KC E) :=
  [.kd y.pid y.n (y.vk E G), muC E G y.kd y.pid y.n (y.g E G), srC E G y.theta y.pid (E.kap0 y.i) y.bd (y.f E G) y.n,
   .sa (y.sr E G) y.a, .co (E.K0 y.i) (u G .co_bd (z E) y.bd) (u G .co_salt E.z0 (E.sa (y.sr E G) y.a)),
   .rh (y.co E G) (u G .co_mu E.z0 (y.mu E G))]
end Pz

/-! Games on witnesses -/
/-- All presses; the shut keys (seed unopened); the enrolled accounts; the output; the table of Hc. -/
structure Run (E : Env W) where
  hist : List (Pz E)
  shut : List E.I
  accts : List (Acct W)
  b : Head W
  ev : Nat → Ev E
  ch : Ch E
namespace Run
variable (x : Run E)
def c : Nat := x.b.As.length
def bad (w : W) : Bool := w != z E && x.shut.all fun i => pw E G i != w
def pressed (w : W) (g : W × W × Nat × Nat) : Bool :=
  x.hist.any fun y => y.i ∈ x.shut && pw E G y.i == w && y.logged E G && y.log E == g
/-- max(1, th) places of a are each bad or hold a key that logged (au, m, lo, hi) -/
def Met (a : Acct W) (m : W) (lo hi : Nat) : Prop := max 1 a.th ≤ ((List.range (2 ^ G.d)).filter fun p =>
  x.bad E G (a.ks.getD p (z E)) || x.pressed E G (a.ks.getD p (z E)) (a.au E G, m, lo, hi)).length
def calls : List (Call W) := (List.range (x.c E)).flatMap (fun j => x.b.fC E G j :: gC E G (x.b.f E G j) x.b.m :: (x.ev j).l.calls E G) ++
  x.hist.flatMap (·.calls E G) ++ x.accts.flatMap (·.calls E G) ++ x.shut.flatMap fun i =>
    keyC E G i :: pwC (ak E G i) (E.uw i)
def kcalls : List (KC E) := (List.range (x.c E)).flatMap (fun j => (List.range G.T).flatMap fun n =>
    muK E G G.pid n ((x.ev j).vkR n) (x.ev j).fR ++ muK E G G.pid n ((x.ev j).vk n) (x.b.g E G j)) ++ x.hist.flatMap (·.kcalls E G)
/-- no collision, no preimage of 0, among the run's calls and the calls D -/
structure Clean (D : List (Call W)) : Prop where
  num : NumInj E.o
  enc : ∀ h h', E.enc h = E.enc h' → h = h'
  C : 0 < G.C ∧ 0 < G.T
  len : x.c E ≤ 2 ^ 64 ∧ ∀ a ∈ x.accts, a.th < 2 ^ 64
  nc : NC E.o.H (z E) (x.calls E G ++ D)
  nk : NK (x.kcalls E G)
/-- m binds the cells -/
def Bind : Prop := ∀ y ∈ x.hist, y.hd.m = x.b.m → y.hd.As = x.b.As
/-- the trial game is won by (i, mu, w, v) -/
def WinT (i : E.I) (mu : E.Z) (w : E.Wc) (v : E.X) : Prop :=
  i ∈ x.shut ∧ (∀ y ∈ x.hist, y.i = i → y.called E G → y.mu E G ≠ mu) ∧
  ∃ c, x.ch mu w = some c ∧ E.f v - E.cY c (E.t i) = E.rep w ∧ (E.val (E.t i) → ∀ s, E.S s → E.Gam (v - E.cX c s))
/-- the reduction's output from row n of cell j against key i: x - c (x' - x_lo) -/
def cand (j n : Nat) (i : E.I) : E.X := let e := x.ev j
  match x.ch (e.mu E G n) (e.r n).1 with
  | some c => (e.r n).2 - E.cX c ((e.l.row n).x - E.low (E.t i)) | none => 0
def Forged : Prop := ∃ j < x.c E, ∃ n < G.T, ∃ i, x.WinT E G i ((x.ev j).mu E G n) ((x.ev j).r n).1 (x.cand E G j n i)
def Accept : Prop := ∀ j < x.c E, S E G x.ch (x.b.f E G j) (x.b.g E G j) (x.ev j) = true
/-- cell j opens (in V, say) to p, which holds a handle of the enrolled account a -/
structure Holds (j : Nat) (p : Open W) (a : Acct W) (bl : W) : Prop where
  lt : j < x.c E
  kind : (x.ev j).other = false
  acct : a ∈ x.accts
  word : x.b.As.getD j (z E) = p.word E
  mem : hs E (owC (a.au E G) bl) ∈ p.os
def Approved (j : Nat) (a : Acct W) : Prop := ∃ lo hi, lo ≤ j ∧ j < hi ∧ x.Met E G a x.b.m lo hi
end Run
def tgtC (p : Open W) (a : Acct W) (bl : W) : List (Call W) := [p.rkC, p.aC E, owC (a.au E G) bl]
/-- two distinct points (sr, a) give one r or one vk -/
def Point (y y' : Pz E) : Prop := (y.sr E G, y.a) ≠ (y'.sr E G, y'.a) ∧ (y.r E G = y'.r E G ∨ y.vk E G = y'.vk E G)
end EitherOrderSigning
