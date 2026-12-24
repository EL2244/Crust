import Ml87.Glaze.Common.Tools.SpectrumChain
/-! # The certificate for the row 17 of 25 with 25 signers -/
namespace Glaze.Game.Rate.Cert17of25All
open Common.Spectrum
def job : Job := ⟨60, 549/10, 3423649797197500000/46356184438266553641, 33108468576487971952/33108832133860689801, 3/5, 3937/2, 57043, 8322287/10000, 1124⟩
def chain : Common.Spectrum.Chain := ⟨1/48, 284, 1/12, 71, ⟨11/4, 941/500000, 253/25, 859/200, 29/50000000, 8394227/10000⟩, 1871/1000000, 1001/100, 169/40,
    [(2119437/100000000, -223/500), (785569/5000000, -54/125), (1303079/100000000, -123/1000), (5815401/10000000, -109/1000), (1127987/100000000, 13/100), (1079433/10000000, 18/125), (5123757/10000000000, 383/1000), (192439/125000000, 397/1000), (7645427/10000000000000, 691/1000)], 422516373/500000000,
    [],
    ⟨319/100, 8/5, 24, [(1, 0)], [(268317/250000, -79/1250), (2084517/5000000, -32/625), (401421/20000000, 223/1000)], 53331/5000000, 65443/50000, 5863/50000, 874393/100000000, 0, 3861/125000000000⟩, (26349/12500000000000000, 96/125)⟩
theorem first : job.first chain = true := by decide +kernel
theorem close : job.close chain.δ' chain.n' chain.last chain.S.s = true := by decide +kernel
theorem later : job.Later chain.δ' chain.n' chain.last chain.S.s chain.links := close
theorem total : job.total chain ≤ 2811/50000000 := by decide +kernel
end Glaze.Game.Rate.Cert17of25All
