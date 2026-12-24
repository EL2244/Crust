import Moulin.Proof.Renyi.ChaosL2Main

namespace Moulin.Proof.Renyi

theorem l2S {ι : Type} [Fintype ι] [DecidableEq ι] (hA : Alg ι) (hW : WickS ι) : L2S ι where
  FrK_eq d U r K hU := L2P.FrK_eq hW d U r K hU
  FP_hom d U r K := L2P.FP_hom hA d U r K
  nsq_dS := L2P.nsq_dS
  poly U S K p hU hS hp := L2P.poly hA U S K p hU hS hp
  one U S K a hU := L2P.one hA hW U S K a hU
  main d U r K β hd hU hβ hb := L2P.main hA hW d U r K β hd hU hβ hb
  group d U R K hd hU := L2P.group hA hW d U R K hd hU
  orth d U r r' K K' hU hK := L2P.orth hA hW d U r r' K K' hU hK
  gen := L2P.gen

end Moulin.Proof.Renyi
