import LedgerRules.QuadHistorySlot
/-! A slot that reads words in the order with ends: 0 first, all-ones last, else as given. Where the order has these ends (bytes) nothing changes
    (ended_same). Meets asks every order, so this form of the built history slot is the one that meets the liveness games. -/
namespace LedgerRules.ChainCircuits
def Alg.ended (A : Alg W N B) : Alg W N B := let ne x y := A.or (A.ltW x y) (A.ltW y x)
  { A with ltW := fun x y => A.and (ne x y) (A.or (A.or (A.not (ne x A.z)) (A.not (ne y (oneQuad A)))) (A.and (A.and (ne y A.z) (ne x (oneQuad A))) (A.ltW x y))) }
def oE (o : Ops W) : Ops W := { o with lt := (val o).ended.ltW }
def Hist.ended (Hs : Hist) : Hist :=
  { Hs with Nf := fun A => Hs.Nf A.ended, chk := fun A => Hs.chk A.ended, step := fun o => Hs.step (oE o), root := fun o => Hs.root (oE o)
            build := fun o => Hs.build (oE o), store := fun o => Hs.store (oE o), pub := fun o => Hs.pub (oE o) }
end LedgerRules.ChainCircuits
