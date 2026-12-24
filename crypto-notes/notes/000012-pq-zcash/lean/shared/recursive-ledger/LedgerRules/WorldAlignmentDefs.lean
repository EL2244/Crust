import LedgerRules.RecursiveGuardTable
import LedgerRules.LeakTerms
/-! simK for any number of runs in a bundle (a run = one party's cells), definitions. A world gives each ideal object its words in the allowed leakage and its names in the design.
    An alignment lists what two executions show at equal places. The design's view is widened: descriptors a, aF are shown, and an opened run shows all its coins. -/
namespace LedgerRules.Priv.PlanLayout
open LedgerRules.ChainCircuits LedgerRules.Priv
abbrev Nt := AllowedLeakage.Note
inductive Role | th (t : Nat) | s (t : Nat) | bo (t : Nat) | z (j : Nat) | tr | rf | tm deriving DecidableEq
inductive Src | out (r t : Nat) | fee (r : Nat) | adv
abbrev uu (n : Nat) : U := .ofNat n

structure LeakWd extends Wd where
  C : Nat
  pl : Nat → AllowedLeakage.Plan   -- the run's own actions in wire order; cap = chg.v = w
  hf : Nat → Bool                  -- holds the fee slot
  tf : Nat → Bool                  -- runs under a one-plan account
  kc : Nat → Nat                   -- the design's cap (= w when own = false)
  rs : Nat → Option Nat            -- honest run that supplies rho
  rng : Nat → Int                  -- (lo, hi)
  cf : Nat → Nat → Nt              -- change note at a fee
  own : Nat → Nat
  ci : Nat → Role → U              -- coin index
  src : Nat → Src                  -- by class
  (psi rcm hk : Nat → Term)        -- psi, rcm by class; hk: key words of the coalition
  sd : Nat → Nat × Nat             -- note seed, by class
  gnd : Nat → Option Nat
  nums : Nat → Nat → Int           -- s, owed, x0, x1 of a cell
  sc : Nt → Prop                   -- notes that occur
  run : Nat → Prop

namespace LeakWd
variable (X : LeakWd)
def n (r : Nat) : Nat := (X.pl r).acts.length
def c (r : Nat) : Nat := (X.n r + X.C - 1) / X.C
def at_ (r t : Nat) : AllowedLeakage.Act := (X.pl r).acts.getD t default
def pkw (m : Nt) : Term := match m.key with | some a => pkT a.1 a.2 | none => X.hk m.hk
def cmN (m : Nt) : Ix := .cm (X.rcm m.cls) (X.pkw m) (X.psi m.cls) (uu m.v)
def nfN (m : Nt) (e : Nat) : Ix := .nf (m.key.getD (0, 0)).1 (m.key.getD (0, 0)).2 (X.rcm m.cls) (X.psi m.cls) (uu e)
def g0 (r t e : Nat) : Ix := if (X.at_ r t).spend then X.nfN (X.at_ r t).n e else X.cmN (X.at_ r t).n
def g1 (r t e : Nat) : Ix := if (X.at_ r t).spend then X.nfN (X.at_ r t).n (e + 1) else .pad r (X.ci r (.s t))
def h0 (r t e : Nat) : Term := if (X.at_ r t).spend then AllowedLeakage.SymbolicName.nf (X.at_ r t).n e else AllowedLeakage.SymbolicName.cm (X.at_ r t).n
def h1 (r t e : Nat) : Term := if (X.at_ r t).spend then AllowedLeakage.SymbolicName.nf (X.at_ r t).n (e + 1) else AllowedLeakage.SymbolicName.pad (X.at_ r t).n
def psiN : Src → Ix | .out r t => .pad r (X.ci r (.s t)) | .fee r => .A r (X.ci r (.z (X.c r - 1))) | .adv => .seed 0
def rcmN (k : Nat) : Ix := match X.src k with
  | .out .. => .rcm (.coin (X.sd k).1 (X.sd k).2) (X.psi k) | .fee r => .co r (X.ci r .rf) | .adv => .seed 0
def sp (r t : Nat) : Prop := t < X.n r ∧ (X.at_ r t).spend = true
def ok (r : Nat) : Role → Prop
  | .th t => t < X.n r | .s t => t < X.n r ∧ (X.at_ r t).spend = false | .bo t => t < X.c r * X.C ∧ ¬X.sp r t
  | .z j => j < X.c r | .tr => X.rs r = some r | .rf | .tm => True
open Classical in
noncomputable def hdl (r t : Nat) : Term := if X.sp r t then
  oT ((X.at_ r t).n.key.getD (0, 0)).1 ((X.at_ r t).n.key.getD (0, 0)).2 else X.val (.oo r (X.ci r (.bo t)))
def aw (r t : Nat) : Term := if t < X.n r then X.val (.a r (X.ci r (.th t))) else n2 0 0
def slots (j : Nat) : List Nat := (List.range X.C).map (j * X.C + ·)

/-- What Build makes, and that names are those of one execution. -/
structure WF : Prop where
  ci : ∀ r a b, X.ok r a → X.ok r b → X.ci r a = X.ci r b → a = b
  pos : ∀ r, X.run r → 0 < X.c r
  au : ∀ r, X.au r = if X.tf r then X.val (.tau r (X.ci r .tm)) else auT (X.own r)
  act : ∀ r t, t < X.n r → X.act r (X.ci r (.th t)) = ((X.at_ r t).spend, X.val (X.cmN (X.at_ r t).n))
  C : 0 < X.C
  desc : ∀ r t s u, X.run r → X.run s → t < X.n r → u < X.n s → AllowedLeakage.SymbolicName.pw (X.at_ r t) = AllowedLeakage.SymbolicName.pw (X.at_ s u) → r = s ∧ t = u
  rho : ∀ r s, X.rs r = some s → X.rs s = some s ∧ X.rho r = X.val (.rho s (X.ci s .tr))
  gr : ∀ r, X.rs r = some r → match X.gnd r with
    | some g => g < X.n r ∧ X.gr r = X.val (X.cmN (X.at_ r g).n) | none => X.gr r = H DomainTagNumber.u [.num (X.pl r).ext.coin]
  cell : ∀ r j, j < X.c r → X.cell r (X.ci r (.z j)) = (.num (X.rng r), (X.slots j).map (X.hdl r),
    H DomainTagNumber.L [H DomainTagNumber.B ((X.slots j).map (X.aw r) ++ [if j + 1 = X.c r ∧ X.hf r = true then X.val (.aF r (X.ci r .rf)) else n2 0 0]), X.rho r, .num (X.nums r j)])
  fee : ∀ r, X.fee r (X.ci r .rf) = (X.pkw (X.pl r).chg, n2 (uu (X.pl r).cap) (uu (X.kc r)))
  out : ∀ r t, X.run r → t < X.n r → (X.at_ r t).spend = false → X.src (X.at_ r t).n.cls = .out r t
  chg : ∀ r, X.run r → X.src (X.pl r).chg.cls = .fee r
  cf : ∀ r f, (X.cf r f).cls = (X.pl r).chg.cls
  srcO : ∀ m r t, X.sc m → X.src m.cls = .out r t → X.run r ∧ X.ok r (.s t) ∧ m.cls = (X.at_ r t).n.cls ∧
    AllowedLeakage.SymbolicName.pkn m = AllowedLeakage.SymbolicName.pkn (X.at_ r t).n ∧ m.grp = (X.at_ r t).n.grp
  srcF : ∀ m r, X.sc m → X.src m.cls = .fee r → X.run r ∧ m.cls = (X.pl r).chg.cls ∧ AllowedLeakage.SymbolicName.pkn m = AllowedLeakage.SymbolicName.pkn (X.pl r).chg ∧ m.grp = (X.pl r).chg.grp ∧ X.hf r = true
  hon : ∀ k, X.src k ≠ .adv → X.psi k = X.val (X.psiN (X.src k)) ∧ X.rcm k = X.val (X.rcmN k)
  cls : ∀ m m', X.sc m → X.sc m' → m.key = m'.key → X.rcm m.cls = X.rcm m'.cls → X.psi m.cls = X.psi m'.cls → m.cls = m'.cls
  scA : ∀ r t, X.run r → t < X.n r → X.sc (X.at_ r t).n ∧ ((X.at_ r t).spend = true → (X.at_ r t).n.key.isSome)
  scF : ∀ r f, X.run r → X.hf r = true → X.sc (X.pl r).chg ∧ X.sc (X.cf r f)
  bnd : ∀ m, X.sc m → m.v < 2 ^ 64
end LeakWd

/-- What is shown at equal places. ky: 0 pk, 1 ak (o), 2 nk, 3 bl. ac: the account words au, hk. -/
structure Al where
  (am cl lk cd : Nat → Nat → Nat → Nat → Prop)  -- r t r' t': actions; cells; a cell's opening; an output as condition
  pr : Nat → Nat → Nat → Nat → Nat → Prop       -- pairs at index e
  ff : Nat → Nat → Nat → Prop                   -- change at a fee
  (fe rh op prs pa ac : Nat → Nat → Prop)       -- fee slots; rho; coins of a run; a device request; a seed; au
  (pf kf : Nat → Nat → Prop)                    -- a plan file; the coin key of a run
  nt : Nt → Nt → Prop
  ls : Nt → Nt → Nat → Prop              -- a listed nullifier
  ky : Nat → Acct → Acct → Prop
  atm : Nat × Nat → Nat × Nat → Prop     -- memo words, note seeds, decoys
def Al.symm (A : Al) : Al := ⟨fun r t r' t' => A.am r' t' r t, fun r t r' t' => A.cl r' t' r t, fun r t r' t' => A.lk r' t' r t,
  fun r t r' t' => A.cd r' t' r t, fun r t r' t' => A.pr r' t' r t, fun r r' => A.ff r' r, flip A.fe, flip A.rh, flip A.op,
  flip A.prs, flip A.pa, flip A.ac, flip A.pf, flip A.kf, flip A.nt, fun m m' => A.ls m' m, fun l => flip (A.ky l), flip A.atm⟩
def kyN (l : Nat) (a : Acct) : Ix := match l with
  | 0 => .pk a.1 a.2 | 1 => .o a.1 a.2 | 2 => .key a.1 2 a.2 | _ => .key a.1 1 a.2
def kyLeak (l : Nat) (a : Acct) : Term := match l with
  | 0 => AllowedLeakage.SymbolicName.pk (some a) | 2 => AllowedLeakage.SymbolicName.nk (some a) | _ => AllowedLeakage.SymbolicName.ak (some a)

variable (X Y : LeakWd) (A : Al)
/-- the design's words at equal places -/
inductive M : Ix → Ix → Prop
  | a {r t r' t'} : A.am r t r' t' → M (.a r (X.ci r (.th t))) (.a r' (Y.ci r' (.th t')))
  | A {r j r' j'} : A.cl r j r' j' → M (.A r (X.ci r (.z j))) (.A r' (Y.ci r' (.z j')))
  | rk {r j r' j'} : A.lk r j r' j' → M (.rk r (X.ci r (.z j))) (.rk r' (Y.ci r' (.z j')))
  | th {r t r' t'} : A.cd r t r' t' → M (.co r (X.ci r (.th t))) (.co r' (Y.ci r' (.th t')))
  | rho {r r'} : A.rh r r' → M (.rho r (X.ci r .tr)) (.rho r' (Y.ci r' .tr))
  | aF {r r'} : A.fe r r' ∧ (∃ j j', A.lk r j r' j') → M (.aF r (X.ci r .rf)) (.aF r' (Y.ci r' .rf))
  | g0 {r t r' t' e} : A.pr r t r' t' e → M (X.g0 r t e) (Y.g0 r' t' e)
  | g1 {r t r' t' e} : A.pr r t r' t' e → M (X.g1 r t e) (Y.g1 r' t' e)
  | cmF {r r' f} : A.ff r r' f → M (X.cmN (X.cf r f)) (Y.cmN (Y.cf r' f))
  | ls {m m' e} : A.ls m m' e → M (X.nfN m e) (Y.nfN m' e)
  | co {r r' q} : A.op r r' → X.ok r q → q ≠ .rf → ((∃ t, q = .bo t) → A.prs r r') ∧ (q = .tm → A.pf r r') →
      M (.co r (X.ci r q)) (.co r' (Y.ci r' q))
  | ck {r r'} : A.kf r r' → M (.ck r) (.ck r')
  | tau {r r'} : A.prs r r' → X.tf r = true → M (.tau r (X.ci r .tm)) (.tau r' (Y.ci r' .tm))
  | oo {r r' t} : A.op r r' → X.ok r (.bo t) → M (.oo r (X.ci r (.bo t))) (.oo r' (Y.ci r' (.bo t)))
  | clW {m m'} : A.nt m m' → X.src m.cls ≠ .adv → Y.src m'.cls ≠ .adv → M (X.psiN (X.src m.cls)) (Y.psiN (Y.src m'.cls))
  | rcm {m m'} : A.nt m m' → X.src m.cls ≠ .adv → Y.src m'.cls ≠ .adv → M (X.rcmN m.cls) (Y.rcmN m'.cls)
  | ky {l a a'} : A.ky l a a' → M (kyN l a) (kyN l a')
  | pa {p p'} : A.pa p p' → M (.seed p) (.seed p')
  | ac {p p'} : A.ac p p' → M (.au p) (.au p')
  | hk {p p'} : A.ac p p' → M (.key p 3 0) (.key p' 3 0)
  | atm {x x'} : A.atm x x' → M (.atom x.1 x.2) (.atom x'.1 x'.2)
/-- the words of the allowed leakage at the same places -/
inductive MLeak : Term → Term → Prop
  | plnW {r t r' t'} : A.am r t r' t' → MLeak (AllowedLeakage.SymbolicName.pw (X.at_ r t)) (AllowedLeakage.SymbolicName.pw (Y.at_ r' t'))
  | feW {r r'} : A.fe r r' → MLeak (AllowedLeakage.SymbolicName.feW (X.pl r)) (AllowedLeakage.SymbolicName.feW (Y.pl r'))
  | g0 {r t r' t' e} : A.pr r t r' t' e → MLeak (X.h0 r t e) (Y.h0 r' t' e)
  | g1 {r t r' t' e} : A.pr r t r' t' e → MLeak (X.h1 r t e) (Y.h1 r' t' e)
  | cmF {r r' f} : A.ff r r' f → MLeak (AllowedLeakage.SymbolicName.cm (X.cf r f)) (AllowedLeakage.SymbolicName.cm (Y.cf r' f))
  | ls {m m' e} : A.ls m m' e → MLeak (AllowedLeakage.SymbolicName.nf m e) (AllowedLeakage.SymbolicName.nf m' e)
  | clW {m m'} : A.nt m m' → MLeak (AllowedLeakage.SymbolicName.clW m) (AllowedLeakage.SymbolicName.clW m')
  | rcm {m m'} : A.nt m m' → MLeak (AllowedLeakage.SymbolicName.rcm m) (AllowedLeakage.SymbolicName.rcm m')
  | ky {l a a'} : A.ky l a a' → MLeak (kyLeak l a) (kyLeak l a')
  | pa {p p'} : A.pa p p' → MLeak (.seed p) (.seed p')

abbrev Pairs (R : α → α → Prop) := {p : α × α // R p.1 p.2}
def fK : Pairs (M X Y A) → Ix := (·.1.1)
def gK : Pairs (M X Y A) → Ix := (·.1.2)
def RK : Term → Term → Prop := Rel (X.fr (fK X Y A)) (Y.fr (gK X Y A))
def SELeak : Prop := SE (fun x : Pairs (MLeak X Y A) => x.1.1) (fun x => x.1.2)

/-- rho comes from matched runs, or from the coalition by one recipe -/
def RhoOK (r r' : Nat) : Prop := match X.rs r, Y.rs r' with
  | some s, some s' => A.rh s s' | none, none => RK X Y A (X.rho r) (Y.rho r') | _, _ => False
/-- One side of the alignment conditions: equal public numbers, closure of what events show, the coalition's words. -/
structure GoodR (Rk : Term → Term → Prop) : Prop where
  C : X.C = Y.C
  am : ∀ r t r' t', A.am r t r' t' → X.run r ∧ t < X.n r
  pr : ∀ r t r' t' e, A.pr r t r' t' e → A.am r t r' t' ∧ e + 1 < 2 ^ 64
  cl : ∀ r j r' j', A.cl r j r' j' → j < X.c r ∧ A.am r (j * X.C) r' (j' * X.C) ∧
    (j + 1 = X.c r ∧ X.hf r = true → A.fe r r' ∧ j' + 1 = Y.c r')
  fe : ∀ r r', A.fe r r' → X.run r ∧ X.hf r = true ∧
    ((∃ d d', A.nt d d' ∧ d.cls = (X.pl r).chg.cls) → (X.pl r).cap = (Y.pl r').cap → (∃ j j', A.lk r j r' j') → X.kc r = Y.kc r')
  ff : ∀ r r' f, A.ff r r' f → A.fe r r'
  rh : ∀ r r', A.rh r r' → X.rs r = some r ∧ ∀ s, A.rh r s ∨ A.op r s → r' = s
  lk : ∀ r j r' j', A.lk r j r' j' → A.cl r j r' j' ∧ RhoOK X Y A r r' ∧ X.nums r j = Y.nums r' j' ∧
    ∀ i, i < X.C → j * X.C + i < X.n r → A.am r (j * X.C + i) r' (j' * X.C + i)
  cd : ∀ r t r' t', A.cd r t r' t' → A.am r t r' t' ∧ (X.at_ r t).spend = false ∧ A.nt (X.at_ r t).n (Y.at_ r' t').n
  op : ∀ r r', A.op r r' → (X.hf r = true → A.nt (X.pl r).chg (Y.pl r').chg) ∧ X.gnd r = Y.gnd r' ∧ (X.run r ∧ X.n r = Y.n r' ∧
    X.rng r = Y.rng r' ∧ ∀ j, j < X.c r → A.lk r j r' j) ∧
    (X.pl r).ext.coin = (Y.pl r').ext.coin ∧ ∀ t, t < X.n r → (X.at_ r t).spend = (Y.at_ r' t).spend ∧
      A.nt (X.at_ r t).n (Y.at_ r' t).n ∧ (∀ a a', (X.at_ r t).spend = true → (X.at_ r t).n.key = some a →
        (Y.at_ r' t).n.key = some a' → A.ky 1 a a') ∧ A.am r t r' t
  prs : ∀ r r', A.prs r r' → A.op r r' ∧ X.tf r = Y.tf r'
  pf : ∀ r r', A.pf r r' → A.prs r r'
  /-- the coin key shows the request index of each action and the shuffle -/
  kf : ∀ r r', A.kf r r' → A.pf r r' ∧ ∀ q, X.ok r q → All2 (RK X Y A) (X.arg r (X.ci r q)) (Y.arg r' (Y.ci r' q))
  nt : ∀ m m', A.nt m m' → X.sc m ∧ m.v = m'.v ∧ match m.key, m'.key with
    | some a, some a' => A.ky 0 a a' | none, none => m.hk = m'.hk ∧ Rk (X.hk m.hk) (Y.hk m'.hk) | _, _ => False
  ls : ∀ m m' e, A.ls m m' e → X.sc m ∧ m.key.isSome ∧ e < 2 ^ 64
  ky : ∀ l a a', A.ky l a a' → l ≤ 3 ∧ (2 ≤ l → A.ky 1 a a') ∧ (l = 2 → A.ky 0 a a')
  adv : ∀ m, X.sc m → X.src m.cls = .adv → ∃ d d', A.nt d d' ∧ d.cls = m.cls ∧ d.key = m.key ∧ Y.src d'.cls = .adv ∧
    Rk (X.psi d.cls) (Y.psi d'.cls) ∧ Rk (X.rcm d.cls) (Y.rcm d'.cls)
  atm : ∀ x x' y', A.atm x x' → A.atm x y' → x' = y'
  /-- a shown note seed: the note is listed as opened once its pair is seen and its key is known, with the matched seed -/
  sd : ∀ m r t x', X.sc m → X.src m.cls = .out r t → A.atm (X.sd m.cls) x' →
    (∀ m', A.nt m m' → x' = Y.sd m'.cls ∧ ∃ r' t', Y.src m'.cls = .out r' t') ∧
    ((∃ r' t' e, A.pr r t r' t' e) → (∃ d d', A.nt d d' ∧ d.cls = m.cls) ∨ ∃ a, m.key = some a ∧ (∀ a', ¬A.ky 0 a a') ∧ ∀ p', ¬A.pa a.1 p')
  pa : ∀ p p', A.pa p p' → A.ac p p'
  /-- a holder of au sees which pressed keys and runs are the account's -/
  ac : ∀ p p', A.ac p p' → (∀ q', A.ac p q' → p' = q') ∧ (∀ a a', A.ky 3 a a' → a.1 = p → a'.1 = p') ∧
    (∀ r r', A.prs r r' → X.tf r = false → X.own r = p → Y.own r' = p')
  fresh : Fresh X.toWd (fK X Y A)
abbrev Good : Prop := GoodR X Y A (RK X Y A)
end LedgerRules.Priv.PlanLayout
