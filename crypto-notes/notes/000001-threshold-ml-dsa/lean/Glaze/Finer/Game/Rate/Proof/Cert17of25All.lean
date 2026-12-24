import Common.Tools.SpectrumChain
/-! # The certificate for the row 17 of 25 with 25 signers -/
namespace Glaze.Game.Rate.Cert17of25All
open Common.Spectrum
def job : Job := ⟨49, 1119/25, 523546047914710280/734167956711914109, 20478109118269075990/20478181790749313169, 3/5, 11338/5, 61183, 7681071/10000, 642⟩
def chain : Common.Spectrum.Chain := ⟨1/48, 296, 1/12, 74, ⟨41/12, 2079/1000000, 559/50, 1009/250, 7/12500000, 3638857/5000⟩, 1849/1000000, 1037/100, 4563/1000,
    [(3829189/10000000, -333/5000), (1867863/5000000, -263/5000), (22917/3906250, 107/500), (2817003/100000000, 57/250), (1153043/10000000000, 481/1000), (1895101/50000000000000, 733/1000)], 867201667/1000000000,
    [],
    ⟨171/50, 17/10, 24, [(1, 0)], [(2779849/10000000, -13/2500), (7314387/10000000, 0), (3874931/50000000000, 449/1000)], 41889/25000000, 1396043/1000000, 916749/10000000, 55423/6250000, 393343/500000000, 3321/125000000000⟩, (16549/250000000000000000, 399/500)⟩
theorem first : job.first chain = true := by decide +kernel
theorem close : job.close chain.δ' chain.n' chain.last chain.S.s = true := by decide +kernel
theorem later : job.Later chain.δ' chain.n' chain.last chain.S.s chain.links := close
theorem total : job.total chain ≤ 379/25000000 := by decide +kernel
end Glaze.Game.Rate.Cert17of25All
