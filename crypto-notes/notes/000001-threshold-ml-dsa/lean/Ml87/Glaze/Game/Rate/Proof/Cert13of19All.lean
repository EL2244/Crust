import Ml87.Glaze.Common.Tools.SpectrumChain
/-! # The certificate for the row 13 of 19 with 19 signers -/
namespace Glaze.Game.Rate.Cert13of19All
open Common.Spectrum
def job : Job := ⟨60, 549/10, 76789631907105800/1052081958129511617, 30685813697340191032/30686979428918938125, 3/5, 9187/5, 53592, 8133723/10000, 1124⟩
def chain : Common.Spectrum.Chain := ⟨1/48, 280, 1/12, 70, ⟨5/2, 841/500000, 1007/100, 47/10, 31/50000000, 531511/625⟩, 43/25000, 197/20, 81/20,
    [(4977799/500000000, -403/1000), (1958907/10000000, -389/1000), (1223653/5000000, -109/1000), (3547161/10000000, -947/10000), (337249/10000000, 13/100), (180811/2000000, 18/125), (2693887/10000000000, 369/1000), (66443/31250000, 383/1000), (256773/200000000000, 663/1000)], 436051747/500000000,
    [],
    ⟨319/100, 8/5, 24, [(1, 0)], [(1303547/1000000, -159/1000), (2670287/5000000, -147/1000), (2447083/10000000, 459/5000), (4784861/100000000000000000000, 171/200)], 64881/5000000, 1301771/1000000, 61247/500000, 728113/100000000, 0, 16409/2500000000000⟩, (567399/100000000000000000, 761/1000)⟩
theorem first : job.first chain = true := by decide +kernel
theorem close : job.close chain.δ' chain.n' chain.last chain.S.s = true := by decide +kernel
theorem later : job.Later chain.δ' chain.n' chain.last chain.S.s chain.links := close
theorem total : job.total chain ≤ 517/5000000 := by decide +kernel
end Glaze.Game.Rate.Cert13of19All
