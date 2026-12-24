import LedgerRules.DeviceAccounts
import LedgerRules.CircuitMaps
/-! Spread quorum. t <= r: the plain S. t > r (wide): the cells of the whole bundle share the quorum; row i of cell k has number r k + i and is
    live below t; zeta_k = H_sq(z, (k, b_k, r)), b_k bounds the places used so far; each cell opens the one before, round the ring.
    Tag 211; 9 calls more at C = 4. Press, V, items and wire are as for the plain S.
    S is a fact of the bundle: a branch has one authority file, or its other files test t <= r in all cells. -/
namespace LedgerRules.ChainCircuits
abbrev DomainTagNumber.sq := 211
section
variable {W N B : Type} (A : Alg W N B) (P : Par)
def times (x : N) : Nat → N | 0 => A.cN 0 | 1 => x | n + 2 => A.add (times x (n + 1)) x
def riseS (t : N) (kr : W) (b : N) : N → N → List (Row W N B) → Cks W N B
  | j, p, [] => [(.slot 60, .isT (A.lt j t) (A.le p b))]
  | j, p, r :: l => r.under A kr :: (.slot 59, .isT (A.lt j t) (A.lt p (r.place A))) :: riseS t kr b (A.inc j) (r.place A) l
def gam (r : Nat) (z : W) (k b lo hi : N) : W := A.H DomainTagNumber.al [A.H DomainTagNumber.sq [z, A.pk k b (A.cN (.ofNat r)) (A.cN 0)], A.n2 lo hi]
/-- head row: kr, hv, z, then z, rest, first blind and other handles of the cell before; t, b, b of the cell before -/
def spreadMet (r d : Nat) (alg : UInt64) (x : SPub W N) (w : SWit W N B) : Cks W N B := match w.auth with
  | ⟨kr :: hv :: z :: zP :: rP :: bl :: hs, [t, b, bP], _, _⟩ :: y :: l =>
    let wide := A.lt (A.cN (.ofNat r)) t; let up := A.lt (A.cN 0) x.k; let j := A.selN wide (times A x.k r) (A.cN 0)
    [(.slot 57, .eqW A.tt w.au (auOf A alg d t [kr, hv])), (.slot 62, .eqW wide w.al (gam A r z x.k b w.lo w.hi)),
     (.slot 63, .eqW wide x.Ap (cellOf A (rkOf A P (gam A r zP (A.sub (A.selN up x.k w.hi) (A.cN 1)) bP w.lo w.hi) (owOf A w.au bl :: hs)) rP)),
     (.slot 64, .isT wide (A.le t (times A w.hi r))), (.slot 61, .isT (A.and (A.and wide up) (A.lt j t)) (A.lt bP (y.place A))),
     y.under A kr] ++ riseS A t kr b (A.inc j) (y.place A) l
  | _ => [(.slot 57, .isT A.tt (A.cB false))]
end
/-- shape and ports; as a slot of the plain S or a leaf it accepts nothing: the checks read the cell (SS, RS) -/
def spreadAu (C r d : Nat) (alg : UInt64 := 1) : Auth :=
  { quorum r d alg with shape := (5 + C, 3, 0, 0) :: .replicate r (2, 0, 0, d), met := fun A _ _ _ => [(.slot 57, .isT A.tt (A.cB false))] }
def SS {W N B : Type} (A : Alg W N B) (P : Par) (r d : Nat) (alg : UInt64) (x : SPub W N) (w : SWit W N B) : Cks W N B :=
  S A P box x w ++ spreadMet A P r d alg x w
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) (Hs : Hist) (r d : Nat) (alg : UInt64)
def RS : Fact W → Wit W → Option (List (W × W))
  | .s x, .s w => if SIn.shape P (spreadAu P.C r d alg) (x, w) && P.ok (SS (val o) P r d alg x w) then
      some (if P.off .sSig then [] else ports (val o) (w.msg (val o) P x) w.auth) else none
  | f, w => R o P Hs box f w
/-- Host. Bounds bs enter the coins of a closed plan of a wide account (one range, t <= r c). -/
def Plan.spread (bs : Nat → U) (p : Plan W) : Plan W :=
  let cells := p.q.cells.mapIdx fun k c => { c with z := o.H DomainTagNumber.sq [c.z, (val o).pk (.ofNat k) (bs k) (.ofNat r) 0] }
  let lks := cells.map (·.link o P p.au (.ofNat p.q.lo) (.ofNat p.q.hi))
  { p with q := { p.q with cells, hd.As := lks.map (·.cell (val o) P) }, prev := lks.getLastD p.prev }
/-- rows of cell k; s n = place of signer n (any signer's from t on); narrow: k = 0 and the other words are free -/
def Quo.spreadRows (p : Quo W) (s : Nat → Nat) (k : Nat) (ws : List W) (b bP : U) : List (Row W U Bool) :=
  ⟨root o DomainTagNumber.kn d (p.lv o) :: p.hv :: ws, [p.t, b, bP], [], []⟩ :: (List.range' (k * r) r).map fun n => p.row o d (s n)
/-- p: the plan before spread -/
def Plan.rowsAt (p : Plan W) (Q : Quo W) (s : Nat → Nat) (bs : Nat → U) (k : Nat) : List (Row W U Bool) :=
  let j := (if k = 0 then p.q.cells.length else k) - 1
  match p.q.cells[k]?, p.q.cells[j]? with
  | some c, some e => Q.spreadRows o r d s k (c.z :: e.z :: (e.link o P p.au 0 0).rest (val o) P :: e.blinds.headD c.z :: e.blinds.tail.map (owOf (val o) p.au)) (bs k) (bs j)
  | _, _ => []
/-- Device: enrolment takes t up to the roster (enrol with 2^d for r); a wide account presses one range over all cells, t <= r c (for liveness only). -/
def Card.fits (c : Card W) (q : SReq W) : Bool := c.t.toNat ≤ r || q.lo == 0 && q.hi == q.hd.As.length && c.t.toNat ≤ r * q.hi
end LedgerRules.ChainCircuits
