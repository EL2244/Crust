import Common.Tools.SpectrumChain
/-! # The certificate for the row 13 of 19 with 19 signers -/
namespace Glaze.Game.Rate.Cert13of19All
open Common.Spectrum
def job : Job := ⟨49, 1119/25, 824623440655114037500/1172477033004848273703, 138431507165228575000/138432315220609941531, 3/5, 10581/5, 56385, 3662247/5000, 642⟩
def chain : Common.Spectrum.Chain := ⟨1/48, 296, 1/12, 74, ⟨13/4, 239/125000, 1093/100, 973/250, 3/5000000, 1419359/2000⟩, 227/125000, 1051/100, 4637/1000,
    [(302813/500000, -403/5000), (32461/156250, -333/5000), (1363477/100000000, 93/500), (2056473/50000000, 1/5), (2168771/10000000000, 453/1000), (42709/3125000000, 467/1000), (1238791/50000000000000, 733/1000)], 178457549/200000000,
    [],
    ⟨339/100, 17/10, 24, [(1, 0)], [(9028711/10000000, -31/2000), (2358917/10000000, -359/100000), (697963/5000000000, 207/500), (9096069/100000000000, 213/500)], 216981/50000000, 1392499/1000000, 10013/100000, 828437/100000000, 649239/10000000000, 5491/500000000000⟩, (613481/10000000000000000000, 4/5)⟩
theorem first : job.first chain = true := by decide +kernel
theorem close : job.close chain.δ' chain.n' chain.last chain.S.s = true := by decide +kernel
theorem later : job.Later chain.δ' chain.n' chain.last chain.S.s chain.links := close
theorem total : job.total chain ≤ 273/25000000 := by decide +kernel
end Glaze.Game.Rate.Cert13of19All
