import Graupel.Proof.SignSetLayer
import Graupel.Proof.TwoSignSetStop
namespace Graupel.Proof.Two.Sign
export Graupel.Proof.Sign (Caps Given Holder InReply Inner Output Tries hosting)
export Graupel (firstGood)
end Graupel.Proof.Two.Sign
namespace Graupel.Proof.Two.Sign.SetAt
export Graupel.Proof.Sign.SetAt (Good Table setting)
end Graupel.Proof.Two.Sign.SetAt
noncomputable section
namespace Graupel.Proof.Two.Sign.SetAt
open Classical Function Graupel.Proof.Games Common
open Common (Layer)
open Common.Hop.Redraw (write)
open Graupel.Lock (with_bind with_map with_pure with_sample with_call)
variable {Q α δ σ : Type} (C : Caps) (E : Engine)
attribute [local irreducible] Signer.least offsetPoint firstGood

def toRedraw : Layer Given InReply Output Unit (Hop.Redraw.Call.Reply (X := Bytes) (S := Pair) Out) Bool where
  σ := Holder × Tries E.Block × Unit
  Z := Inner
  V := Sign.Inner.Ans
  ν := Sign.Inner.dist
  first _ := (fun k => (k.given, k, .start, ())) <$> sample (holders E)
  host := hosting C (setting C E) (·.pk)
  last o s := (· && decide (Good s.1.pk.A)) <$> (setting C E s.1).forges s.1.pk o s.2

end Graupel.Proof.Two.Sign.SetAt
