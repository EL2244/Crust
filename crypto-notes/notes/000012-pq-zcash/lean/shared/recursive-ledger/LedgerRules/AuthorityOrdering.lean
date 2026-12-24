import LedgerRules.EitherOrderShift
import LedgerRules.CircuitMaps
import LedgerRules.AuthorityQuorumRows
/-! Hash part of the authority ordering: Lcore, the account, T rows (ak, uw; path). In a signed cell row 0 and the rows below t
    stand at rising places; all other rows are free. Every row shows ak at a port, where the key row and the link lane read it. -/
namespace LedgerRules.ChainCircuits
abbrev DomainTagNumber.ak := 196
abbrev OIn (W N B : Type) := SPub W N × LW W N B × List (Row W N B)
section
variable {W N B : Type} (A : Alg W N B)
def Row.snd (r : Row W N B) : W := r.ws.tail.headD A.z
/-- place word H_kl(ak, uw), the key leaf on ak; uw, the upgrade word, is a free word -/
def Row.pw (r : Row W N B) : W := A.H DomainTagNumber.kl r.ws
def Row.below (r : Row W N B) (g : B) (kr : W) : Ck × Chk W N B := (.slot 58, .eqW g (A.climb DomainTagNumber.kn (r.pw A) r.path) kr)
def riseW (hd : B) (t : N) (kr : W) : Nat → N → List (Row W N B) → Cks W N B
  | j, _, [] => [(.slot 60, .isT (A.lt (A.cN (.ofNat j)) t) (A.cB false))]
  | j, p, r :: l => let g := A.and hd (A.lt (A.cN (.ofNat j)) t)
    r.below A g kr :: (.slot 59, .isT g (A.lt p (r.place A))) :: riseW hd t kr (j + 1) (r.place A) l
def ordMet (alg : UInt64) (d : Nat) (hd : B) (au : W) : List (Row W N B) → Cks W N B
  | h :: r :: l => let t := h.ns.headD (A.cN 0)
    (.slot 57, .eqW A.tt au (auOf A alg d t h.ws)) :: r.below A hd (h.key A) :: riseW A hd t (h.key A) 1 (r.place A) l
  | _ => [(.slot 57, .isT A.tt (A.cB false))]
/-- the fact; its item is itemS. Slots 41 and 42 fix the signed cell to cell lo and numbers to 16 bits -/
def OIn.cks (P : Par) (d : Nat) (alg : UInt64) (i : OIn W N B) : Cks W N B :=
  (Lcore A P i.1 i.2.1 ++ [(.slot 41, .eqN i.2.1.hd i.1.k i.2.1.lo), (.slot 42, .isT A.tt (A.lt i.2.1.hi (A.cN 65536)))]) ++ ordMet A alg d i.2.1.hd i.2.1.au i.2.2
def OIn.ports (i : OIn W N B) : List (W × W) := i.2.2.tail.map fun r => (r.key A, A.z)
end
/-- rows of two words, (ak, uw) -/
def linkShape (T d : Nat) : List (Nat × Nat × Nat × Nat) := (2, 1, 0, 0) :: .replicate T (2, 0, 0, d)
def OIn.blankL (P : Par) (T d : Nat) : OIn E E E := (⟨(), (), (), ()⟩, ⟨(), (), (), (), (), .replicate P.C (), .replicate P.C (), (), (), ()⟩, (linkShape T d).map Row.blank)
/-- rows of three words, for the account fact -/
def ordShape (T d : Nat) : List (Nat × Nat × Nat × Nat) := (2, 1, 0, 0) :: .replicate T (3, 0, 0, d)
def OIn.blank (P : Par) (T d : Nat) : OIn E E E := (⟨(), (), (), ()⟩, ⟨(), (), (), (), (), .replicate P.C (), .replicate P.C (), (), (), ()⟩, (ordShape T d).map Row.blank)
def LW.map (f : Fn W N B W' N' B') (w : LW W N B) : LW W' N' B' := ⟨f.w w.au, f.w w.z, f.w w.rest, f.w w.zP, f.w w.restP, w.blinds.map f.w, w.blindsP.map f.w, f.n w.lo, f.n w.hi, f.b w.hd⟩
namespace Tr
local infixr:35 " ⊗ " => prod
def lw : Tr LW := iso (w ⊗ w ⊗ w ⊗ w ⊗ w ⊗ w.list ⊗ w.list ⊗ n ⊗ n ⊗ b) LW.map (fun x => (x.au, x.z, x.rest, x.zP, x.restP, x.blinds, x.blindsP, x.lo, x.hi, x.hd))
  fun (a, b, c, d, e, f, g, h, i, j) => ⟨a, b, c, d, e, f, g, h, i, j⟩
def oin : Tr OIn := spub ⊗ lw ⊗ row.list
end Tr
variable {W : Type} (o : Ops W)
def headW (d : Nat) (p : Quo W) : Row W UInt64 Bool := ⟨[root o DomainTagNumber.kn d (p.lv o), p.hv], [p.t], [], []⟩
end LedgerRules.ChainCircuits
