import Ml87.Glaze.Common.Tools.SpectrumChain
/-! # The certificate for the row 8 of 8 -/
namespace Glaze.Game.Rate.Cert8of8
open Common.Spectrum
def job : Job := ⟨60, 549/10, 160000000000/2216541385131, 2758080000/2758165831, 3/20, 18761/10, 53822, 1879003/2500, 1124⟩
def chain : Common.Spectrum.Chain := ⟨1/48, 288, 1/12, 72, ⟨37/12, 1217/1000000, 1997/200, 997/250, 61/100000000, 514181/625⟩, 1119/1000000, 9313/1000, 439/125,
    [(7682567/10000000, -3/20), (5145469/100000000, 439/5000), (2019431/10000000, 977/10000), (231307/125000000, 163/500), (2229179/1000000000, 42/125), (899487/10000000000000, 593/1000), (1616279/2000000000000, 603/1000)], 475710971/500000000,
    [],
    ⟨67/20, 22/25, 24, [(1, 0)], [(1124469/1000000, -977/100000), (1301073/100000000000, 103/200), (1506969/100000000000, 523/1000)], 402453/50000000, 1243093/1000000, 112729/1000000, 698803/100000000, 0, 4827/20000000000⟩, (792179/1000000000000000000, 387/500)⟩
theorem first : job.first chain = true := by decide +kernel
theorem close : job.close chain.δ' chain.n' chain.last chain.S.s = true := by decide +kernel
theorem later : job.Later chain.δ' chain.n' chain.last chain.S.s chain.links := close
theorem total : job.total chain ≤ 1789/1000000 := by decide +kernel
end Glaze.Game.Rate.Cert8of8
