import Faest.Spec.Instances
import Faest.Proof.CSExpr
import Faest.Proof.AESForm
/-! Byte-level shadows of the constraint gadgets: what they compute on bit-valued witnesses. -/
namespace Faest

/-- Inverse of `sboxAffine`. -/
def invAffine (x : B8) : B8 :=
  ⟨bvOfFn 8 fun j => x.val.getLsbD ((j + 7) % 8) ^^ x.val.getLsbD ((j + 5) % 8) ^^
    x.val.getLsbD ((j + 2) % 8) ^^ (j == 0 || j == 2)⟩

def invSbox (x : B8) : B8 := invAffine x ^ 254

def invShiftRowsB (Nst : Nat) (s : List B8) : List B8 :=
  tab (4 * Nst) fun i => s.getD (4 * ((i / 4 + Nst - rowShift Nst (i % 4)) % Nst) + i % 4) 0

namespace OWF
variable (p : OWF)

def keyFwdB (w : List B8) : List B8 :=
  ((List.range' p.Nk (4 * (p.R + 1) - p.Nk)).foldl (init := (w.take (4 * p.Nk), p.Nk)) fun (y, iwd) j =>
    if j % p.Nk = 0 ∨ (p.Nk > 6 ∧ j % p.Nk = 4) then (y ++ word w iwd, iwd + 1)
    else (y ++ addBytes (word y (j - p.Nk)) (word y (j - 1)), iwd)).1

def keyBkwdB (x xkey : List B8) : List B8 :=
  let rconEvry := 4 * (p.lam / 128)
  tab p.Ske fun j =>
    let t := x.getD j 0 + xkey.getD (4 * (p.step * (j / 4)) + j % 4) 0
    let t := if j % rconEvry = 0 then t + rcon (j / rconEvry) else t
    invAffine t

def keyCstrB (w : List B8) : List B8 :=
  let k := p.keyFwdB w
  let wbar := p.keyBkwdB (w.drop (p.lam / 8)) k
  (tab (p.Ske / 4) fun j =>
    let kw := word k (p.Nk - 1 + p.step * j)
    let kw := if p.lam = 256 ∧ j % 2 = 1 then kw else rotWord kw
    (tab 4 fun r =>
      let kb := kw.getD r 0
      let wb := wbar.getD (4 * j + r) 0
      [kb * kb * wb + kb, kb * (wb * wb) + wb]).flatten).flatten

def encMidB (out w k : List B8) (r : Nat) : List B8 :=
  if r = p.R / 2 - 1 then addBytes out (roundKey p.Nst k p.R) else roundKey p.Nst w r

def encStateB (inp out w k : List B8) : Nat → List B8
  | 0 => addBytes inp (roundKey p.Nst k 0)
  | r + 1 => addBytes (mixColumns p.Nst (p.encMidB out w k r)) (roundKey p.Nst k (2 * r + 2))

def encCstrB (inp out w k : List B8) : List B8 :=
  (tab (p.R / 2) fun r =>
    addBytes ((invShiftRowsB p.Nst (p.encMidB out w k r)).map invSbox)
      (addBytes (mixColumns p.Nst (subShift p.Nst (p.encStateB inp out w k r)))
        (roundKey p.Nst k (2 * r + 1)))).flatten

/-- Length side conditions of `encCstrnts`. -/
structure EncLen (inp out w k : List B8) : Prop where
  nst : p.Nst = 4 ∨ p.Nst = 6 ∨ p.Nst = 8
  r : p.R = 10 ∨ p.R = 12 ∨ p.R = 14
  inp : inp.length = 4 * p.Nst
  out : out.length = 4 * p.Nst
  w : w.length = 4 * p.Nst * (p.R / 2 - 1)
  k : k.length = 4 * p.Nst * (p.R + 1)

/-- The six one-way functions. -/
def Std : Prop := p.lam = 128 ∨ p.lam = 192 ∨ p.lam = 256
end OWF

/-- The plain evaluation environment. -/
abbrev pz (n : Nat) : ZK n (GF n × Nat) := mkZK (plainAlg n)

/-- The embedding of GF(2⁸). -/
abbrev emb (n : Nat) (c : B8) : GF n := (pz n).lift8 c

end Faest
