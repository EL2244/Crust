import LedgerRules.Wallet
/-! The light host: Scan and the spent test from the pruned state; path and rows are advice. -/
namespace LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist)
def birth (q : Path W Bool) : U := (val o).bits ((q.drop (P.dI + P.lgE)).map (·.1))
def probe (mk : W) (x : Nat) : View W := ⟨[(x, Hs.Nf (val o) mk (.ofNat x), Hs.Nf (val o) mk (.ofNat x + 1))], zero o⟩
/-- the window test: the node's sets would let the pair of mk at index x pass -/
def liveL (s : St W (Hs.S W)) (x : Nat) (mk : W) : Bool := (Hs.step o s.hs s.n (probe o Hs mk x)).toBool
def psOne (mk : W) (b : U) : List (Bool × W × U) := (true, mk, b) :: List.replicate (P.C - 1) (false, zero o, 0)
def acceptL (s : St W (Hs.S W)) (k : PK W) (m : Note W) (q : Path W Bool) (rows : List (Row W U Bool)) : Bool :=
  m.pk == k.pk o P && q.length == P.dI + P.dH && (val o).climb DomainTagNumber.nd (m.cm o) q == s.fr.root o DomainTagNumber.nd && rows.map Row.shape == Hs.shape &&
  P.ok (Hs.chk (val o) (Hs.root o s.hs) (.ofNat (P.x s.n)) (psOne o P (k.mkk o P m) (birth o P q)) rows) && liveL o Hs s (P.x s.n) (k.mkk o P m)
end LedgerRules.ChainCircuits
