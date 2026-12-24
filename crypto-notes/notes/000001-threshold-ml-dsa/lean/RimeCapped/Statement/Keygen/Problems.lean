import RimeCapped.Statement.Keygen.Game
import Rime.Proof.Tools.BoxSpec
/-! # The problems of key generation

Forgery under an identity key (euf, with rnd named by the forger) and IND-CCA of the key encapsulation (cca) are those of Rime/Proof/Problems.lean, with
the layers toSigner and toPair from many keys to one (Rime/Proof/Tools/BoxSpec.lean). This file restates the problem for F at the uses of this form. -/
noncomputable section
namespace RimeCapped.Keygen
open Classical Function Common
export Rime (Signed Forger euf cca rank Signing toSigner Pairing Pairing.Reply Pairing.key Pairing.enc Pairing.dec toPair)

/-- A random function answers each use of F uniformly. -/
def Use.law : (u : Use) → PMF u.Ans | id .. | piece _ | token _ | check _ => unif _
/-- F under a hidden uniform key against a random function, where the distinguisher asks for whole uses of F by classical calls. One use for a key check
gives 3 · 2^30 blocks, of which a check reads three for each sample. -/
def prf (F : Prf) (D : Prog Use Use.Ans Bool) : ℝ :=
  |odds (do let K ← sample (unif Key); D.via fun u => pure (F.use K u)) - (lazy Use.law D (fun _ => none) true).toReal|
/-- The distinguisher for F at the index i. Keys before i are private random functions, key i is the problem's, and later keys are drawn and used
with F. -/
def toKey {ι : Type} [Fintype ι] (F : Prf) (i : ι) : Layer Unit (fun c : ι × Use => c.2.Ans) Bool Unit Use.Ans Bool where
  σ := ι → Key
  Z := ι × Use
  V c := c.2.Ans
  ν c := c.2.law
  first _ := ((), ·) <$> sample (unif (ι → Key))
  host c K := if c.1 = i then .ask (.inl c.2) fun y => .ret (y, K)
    else if rank ι c.1 < rank ι i then .ask (.inr c) fun y => .ret (y, K) else .ret (F.use (K c.1) c.2, K)
  last b _ := pure b
end RimeCapped.Keygen
