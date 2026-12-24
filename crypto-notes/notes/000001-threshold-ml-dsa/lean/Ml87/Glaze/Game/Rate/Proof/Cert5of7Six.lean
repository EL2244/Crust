import Ml87.Glaze.Common.Tools.SpectrumChain
/-! # The certificate for the row 5 of 7 with 6 signers -/
namespace Glaze.Game.Rate.Cert5of7Six
open Common.Spectrum
def job : Job := ⟨60, 549/10, 48603260000000/708322214988603, 57198377843840/57201387181929, 1/4, 2021, 60263, 7614679/10000, 1498⟩
def chain : Common.Spectrum.Chain := ⟨1/48, 296, 1/12, 74, ⟨37/12, 83/62500, 279/25, 1039/200, 7/12500000, 8888579/10000⟩, 309/250000, 4693/500, 903/250,
    [(4101003/10000000, -1/4), (284953/2500000, -67/2000), (1029247/2500000, -227/10000), (707447/25000000, 43/250), (2168851/50000000, 183/1000), (1438309/2000000000, 313/1000), (2479507/25000000000, 389/1000), (6582381/10000000000, 2/5), (3877723/10000000000000, 319/500)], 937883479/1000000000,
    [],
    ⟨327/100, 6/5, 24, [(1, 0)], [(2042213/5000000, -199/10000), (1804799/2500000, -53/5000), (7928617/10000000000, 353/1000)], 137109/25000000, 1281941/1000000, 13157/125000, 874411/100000000, 0, 31847/1000000000000⟩, (50289/500000000000000000, 787/1000)⟩
theorem first : job.first chain = true := by decide +kernel
theorem close : job.close chain.δ' chain.n' chain.last chain.S.s = true := by decide +kernel
theorem later : job.Later chain.δ' chain.n' chain.last chain.S.s chain.links := close
theorem total : job.total chain ≤ 2849/10000000 := by decide +kernel
end Glaze.Game.Rate.Cert5of7Six
