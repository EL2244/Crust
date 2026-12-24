import LedgerRules.Facts
/-! The instance virtLock of the slot Virt: LOCK, and STEP with ROOT = STEP at y = 0.
    Row: ws = [th, s, y, R], s = kappa (LOCK) or lam (STEP); ns = [n, w, i, j], j the parent slot; bs = [lock]; path under R. -/
namespace LedgerRules.ChainCircuits
namespace DomainTagNumber
abbrev lock := 128
abbrev op := 129
abbrev vst := 130
abbrev mu := 131
abbrev lf := 132
abbrev vn := 133
abbrev vw := 134
abbrev vc := 135   -- wallet coins of the payment protocol
end DomainTagNumber
abbrev Rw (W : Type) := Row W UInt64 Bool
namespace VirtSlotLock
variable {W N B : Type} (A : Alg W N B)
def lockOf (ka : W) (n : N) : W := A.H DomainTagNumber.lock [ka, A.n n]
def muOf (q lam : W) : W := A.H DomainTagNumber.mu [q, lam]
def lfOf (mu : W) (x w : N) : W := A.H DomainTagNumber.lf [mu, A.n2 x w]
def wOf (mu : W) (x i : N) (b : UInt64) : W := A.H DomainTagNumber.vw [mu, A.pk x i (A.cN b) (A.cN 0)]
variable (r : Row W N B)
def lk : B := r.bs.getD 0 (A.cB false)
def th : W := r.ws.getD 0 A.z
def s : W := r.ws.getD 1 A.z
def y : W := r.ws.getD 2 A.z
def R : W := r.ws.getD 3 A.z
def n : N := r.ns.getD 0 (A.cN 0)
def w : N := r.ns.getD 1 (A.cN 0)
def i : N := r.ns.getD 2 (A.cN 0)
def j : N := r.ns.getD 3 (A.cN 0)
/-- y is not 0 -/
def nz : B := A.or (A.ltW A.z (y A r)) (A.ltW (y A r) A.z)
/-- a STEP that is no ROOT -/
def step : B := A.and (A.not (lk A r)) (nz A r)
/-- c of a LOCK, mu of a STEP -/
def key (q : W) : W := A.Hb (lk A r) DomainTagNumber.lock DomainTagNumber.mu [A.sel (lk A r) (s A r) q, A.sel (lk A r) (A.n (n A r)) (s A r)]
def a (q : W) : W := A.Hb (lk A r) DomainTagNumber.op DomainTagNumber.vst [th A r, A.sel (lk A r) (key A r q) (R A r), A.sel (lk A r) A.z (y A r)]
def xp (x : N) : N := A.selN (nz A r) x (A.cN 0)
def ip : N := A.selN (nz A r) (i A r) (A.cN 0)
def word (q : W) (x : N) (b : UInt64) : W := wOf A (key A r q) (xp A r x) (ip A r) b
def g (q : W) (x : N) : W × W := (word A r q x 0, word A r q x 1)
def leaf (q : W) (x : N) : W := A.sel (A.lt (A.cN 0) (j A r)) (wOf A (key A r q) x (j A r) 0) (y A r)
def chk (age : UInt64) (q : W) (x : N) : Cks W N B :=
  [(.slot 32, .isT (lk A r) (A.le (n A r) x)), (.slot 33, .isT (lk A r) (A.lt (A.sub x (n A r)) (A.cN age))),
   (.slot 34, .eqW (A.not (lk A r)) (A.climb DomainTagNumber.vn (lfOf A (key A r q) (xp A r x) (w A r)) r.path) (R A r)),
   (.slot 35, .isT (step A r) (A.lt (j A r) (i A r))), (.slot 36, .isT (step A r) (A.le (A.sub (i A r) (j A r)) (w A r))),
   (.slot 37, .isT A.tt (A.lt (w A r) (A.cN 8))), (.slot 38, .isT A.tt (A.lt (i A r) (A.cN 4294967296)))]
end VirtSlotLock
/-- age: life of a LOCK in epochs; d: depth of R. The core shows Nf(c, x), Nf(c, x + 1) for a keyed action. -/
def virtLock (age : UInt64 := 16) (d : Nat := 3) : Virt where
  on := true
  shape := (4, 4, 1, d)
  a A q r := VirtSlotLock.a A r q
  g A q x r := VirtSlotLock.g A r q x
  leaf A q x r := (VirtSlotLock.step A r, VirtSlotLock.leaf A r q x)
  key A q _ r := (VirtSlotLock.lk A r, VirtSlotLock.key A r q, VirtSlotLock.n A r)
  chk A q x r := VirtSlotLock.chk A r age q x
/-! The fixed dials. dW is the largest w that V takes. -/
abbrev VirtSlotLock.dAge : UInt64 := 16
abbrev VirtSlotLock.dDepth : Nat := 3
abbrev VirtSlotLock.dW : UInt64 := 7
abbrev VirtSlotLock.dVer : UInt64 := 1
/-- the word that enters the chain id and the address version -/
def VirtSlotLock.pid : UInt64 := VirtSlotLock.dAge + 2 ^ 16 * .ofNat VirtSlotLock.dDepth + 2 ^ 24 * VirtSlotLock.dW + 2 ^ 32 * VirtSlotLock.dVer
abbrev virtLock0 : Virt := virtLock VirtSlotLock.dAge VirtSlotLock.dDepth
end LedgerRules.ChainCircuits
