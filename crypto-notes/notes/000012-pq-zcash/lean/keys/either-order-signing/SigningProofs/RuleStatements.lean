import RerandomisableKeys.DeviceSpec
/-! The statements, as functions of the set of deleted rules. Theorems: all rules on. Mutants: the negation. -/
namespace EitherOrderSigning
open LedgerRules LedgerRules.ChainCircuits LedgerRules.Safe
def none' : Rule → Bool := fun _ => false
def del (l : List Rule) : Rule → Bool := fun r => l.contains r

/-- AUTH is lost by the adversary: each L witness opens its cell on one au and one range, with Met -/
def Run.Good {W : Type} [DecidableEq W] (E : Env W) (G : Cls W) (x : Run E) : Prop := ∀ j < x.c E, let w := (x.ev j).l
    x.b.As.getD j (z E) = w.cur.word E ∧ w.cur.os = w.cur.on E w.au ∧ w.cur.os.length = G.C ∧
    w.cur.al = hs E (alC E G w.cur.z w.lo w.hi) ∧ w.lo ≤ j ∧ j < w.hi ∧ w.hi < 2 ^ 16 ∧
    ∀ a ∈ x.accts, a.au E G = w.au → x.Met E G a x.b.m w.lo w.hi
/-- AUTH on witnesses, as a refinement -/
def Refine (off : Rule → Bool) : Prop := ∀ (W : Type) [DecidableEq W] (E : Env W) (G : Cls W) (x : Run E) (D : List (Call W)),
  G.off = off → x.Clean E G D → x.Accept E G → x.Forged E G ∨ x.Good E G
/-- AUTH on witnesses, as no theft: a cell with a handle of an enrolled account lies in a range with Met. -/
def Auth (off : Rule → Bool) : Prop := ∀ (W : Type) [DecidableEq W] (E : Env W) (G : Cls W) (x : Run E) j p a bl,
  G.off = off → x.Bind E → x.Clean E G (tgtC E G p a bl) → x.Accept E G → x.Holds E G j p a bl → x.Forged E G ∨ x.Approved E G j a
/-- logged ranges on one head are equal or disjoint -/
def Ranges (off : Rule → Bool) : Prop := ∀ (W : Type) [DecidableEq W] (E : Env W) (G : Cls W) (y y' : Pz E) (k : Nat),
  G.off = off → NumInj E.o → NC E.o.H (z E) (y.calls E G ++ y'.calls E G) → y.logged E G → y'.logged E G → y.hd = y'.hd →
  y.lo ≤ k → k < y.lo + y.cells.length → y'.lo ≤ k → k < y'.lo + y'.cells.length →
  y.lo = y'.lo ∧ y.cells.length = y'.cells.length ∧ (y.au = y'.au ∨ ∃ c, y.cells[0]? = some c ∧ c.os = [])
/-- two requests that pass d_kd and share vk, r or mu are one, off Point. No host rule. -/
def One (off : Rule → Bool) : Prop := ∀ (W : Type) [DecidableEq W] (E : Env W) (G : Cls W) (y y' : Pz E),
  G.off = off → NK (y.kcalls E G ++ y'.kcalls E G) → (E.kap0 y.i = E.kap0 y'.i → y.i = y'.i) → y.called E G → y'.called E G →
  y.vk E G = y'.vk E G ∨ y.r E G = y'.r E G ∨ y.mu E G = y'.mu E G → Point E G y y' ∨
    (y.i = y'.i ∧ y.bd = y'.bd ∧ y.pid = y'.pid ∧ y.sr E G = y'.sr E G ∧ y.a = y'.a ∧ y.f E G = y'.f E G ∧ y.n = y'.n ∧
      y.theta = y'.theta ∧ y.vk E G = y'.vk E G ∧
      (G.M = false ∨ y.hd.m = y'.hd.m → y.mu E G = y'.mu E G ∧ y.reply E G = y'.reply E G))
/-- one nonce seed, one (key, build, class, r, mu) -/
def Nonce (off : Rule → Bool) : Prop := ∀ (W : Type) [DecidableEq W] (E : Env W) (G : Cls W) (y y' : Pz E),
  G.off = off → NK (y.kcalls E G ++ y'.kcalls E G) → (E.K0 y.i = E.K0 y'.i → y.i = y'.i) → y.called E G → y'.called E G →
  y.rho E G = y'.rho E G → y.i = y'.i ∧ y.bd = y'.bd ∧ y.pid = y'.pid ∧ y.r E G = y'.r E G ∧ y.mu E G = y'.mu E G
/-- any row that opens the ak of a shut key has a (vk, f, n) at which that key was called -/
def Ids (off : Rule → Bool) : Prop := ∀ (W : Type) [DecidableEq W] (E : Env W) (G : Cls W) (x : Run E),
  G.off = off → x.Bind E → x.Clean E G [] → x.Accept E G → x.Forged E G ∨ ∀ j < x.c E, ∀ n < G.T, ∀ i ∈ x.shut,
    ((x.ev j).l.row n).ak E G = ak E G i → ∃ y ∈ x.hist, y.i = i ∧ y.called E G ∧ y.vk E G = (x.ev j).vk n ∧ y.n = n ∧
      y.pid = G.pid ∧ y.hd.m = x.b.m ∧ y.lo = j ∧ y.f E G = x.b.f E G j
/-- an export that loads (its ak is the listed one) is the true (t, kap0) -/
def Load (off : Rule → Bool) : Prop := ∀ (W : Type) [DecidableEq W] (E : Env W) (G : Cls W) (k k' : E.Z) (t t' : E.Y),
  G.off = off → (∀ h h', E.enc h = E.enc h' → h = h') → NC E.o.H (z E) [exC E G k t, exC E G k' t'] →
  NK [.slt k (u G .kap_tlo 0 (E.low t)), .slt k' (u G .kap_tlo 0 (E.low t'))] → hs E (exC E G k t) = hs E (exC E G k' t') → k = k' ∧ t = t'
/-- On a list with no nonzero word twice, Met names th - (bad places) DISTINCT shut keys of the list that logged the range. -/
def Honest : Prop := ∀ (W : Type) [DecidableEq W] (E : Env W) (G : Cls W) (x : Run E) a m lo hi,
  (∀ i ∈ x.shut, pw E G i ≠ z E) → (∀ p p', a.ks.getD p (z E) = a.ks.getD p' (z E) → a.ks.getD p (z E) = z E ∨ p = p') →
  x.Met E G a m lo hi → ∃ ys : List (Pz E), (ys.map (·.i)).Nodup ∧
    max 1 a.th ≤ ys.length + ((List.range (2 ^ G.d)).filter fun p => x.bad E G (a.ks.getD p (z E))).length ∧
    ∀ y ∈ ys, y ∈ x.hist ∧ y.i ∈ x.shut ∧ pw E G y.i ∈ a.ks ∧ y.logged E G ∧ y.log E = (a.au E G, m, lo, hi)
end EitherOrderSigning
