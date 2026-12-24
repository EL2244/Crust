import Ml87.Glaze.Common.Tools.SpectrumChain
/-! # The certificate for the row 17 of 17 -/
namespace Glaze.Game.Rate.Cert17of17
open Common.Spectrum
def job : Job := ⟨60, 549/10, 625000000/8171041983, 23443680000/23443971983, 3/20, 2058, 56951, 1901029/2500, 899⟩
def chain : Common.Spectrum.Chain := ⟨1/48, 292, 1/12, 73, ⟨3, 37/31250, 9533/1000, 1777/500, 11/20000000, 3827453/5000⟩, 37/31250, 2359/250, 1769/500,
    [(7827967/10000000, -3/20), (340559/2500000, 439/5000), (43257/400000, 977/10000), (5284719/10000000000, 153/500), (5421683/1000000000, 79/250), (8617143/1000000000000, 267/500), (1997603/10000000000000, 633/1000)], 236365269/250000000,
    [],
    ⟨329/100, 43/50, 24, [(1, 0)], [(9098399/10000000, -193/10000), (97063/400000, -13/1250), (3322011/5000000000, 283/1000), (1507783/1000000000, 73/250)], 142803/25000000, 319347/250000, 28047/250000, 328141/50000000, 0, 14727/10000000000⟩, (145507/500000000000000000, 39/50)⟩
theorem first : job.first chain = true := by decide +kernel
theorem close : job.close chain.δ' chain.n' chain.last chain.S.s = true := by decide +kernel
theorem later : job.Later chain.δ' chain.n' chain.last chain.S.s chain.links := close
theorem total : job.total chain ≤ 287/250000 := by decide +kernel
end Glaze.Game.Rate.Cert17of17
