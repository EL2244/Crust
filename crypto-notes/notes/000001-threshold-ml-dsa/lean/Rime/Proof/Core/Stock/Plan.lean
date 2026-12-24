import Rime.Proof.Core.Stock.Spec
noncomputable section
namespace Shared.Games.Roster.Core.Stock
open Classical Finset Function Common
open Shared.Games.Groups.Stock (ball)

def Decodes : Prop := ∀ (ct : Bytes) (z : Vec 7 Fq) (h : Vec 8 Bool), ct.length = 64 → size (centred z) < 524288 - 120 →
  #{i | h i} ≤ 75 → Standard.sigDecode Standards.Fips204.ML_DSA_87 (sigEncode ct (centred z) h) = some (ct, z, h)
def Keys : Prop := ∀ pk : Groups.Stock.Key, pk.encode.length = 2592 ∧ (fun i : Fin 32 => pk.encode.getD i 0) = pk.1 ∧
  Roster.Stock.decode (fun _ => pk.2.1) pk.encode = pk
def Highs : Prop := ∀ (A : Big) (s1 y : Vec 7 ℤ) (s2 : Vec 8 ℤ) (o : Out), (∀ i, |s2 i| ≤ 2) →
  let t := app A (modq s1) + modq s2
  let t0 : Vec 8 ℤ := fun i => modpm (t i).val 8192
  let t1 : Vec 8 (Fin 1024) := fun i => .ofNat _ (((t i).val - t0 i) / 8192).toNat
  let w := app A (modq y)
  let c := ball o
  let u := w - scale c (modq s2)
  let ct0 := scale c (modq t0)
  size (fun i => (decompose (u i)).2) < 261888 - 120 → size (centred ct0) < 261888 → ∀ i,
    useHint (decide (useHint false (u i + ct0 i) ≠ useHint false (u i)))
      ((app A (modq y + scale c (modq s1)) - scale c fun i => ((t1 i).val * 2 ^ 13 : Fq)) i) = useHint false (w i)
end Shared.Games.Roster.Core.Stock
