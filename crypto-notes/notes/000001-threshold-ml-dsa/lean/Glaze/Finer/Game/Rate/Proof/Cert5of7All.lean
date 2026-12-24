import Common.Tools.SpectrumChain
/-! # The certificate for the row 5 of 7 with 7 signers -/
namespace Glaze.Game.Rate.Cert5of7All
open Common.Spectrum
def job : Job := ⟨49, 1119/25, 208744854969280/290017391561739, 35112293256880/35112885478353, 3/10, 10623/5, 56398, 6736227/10000, 899⟩
def chain : Common.Spectrum.Chain := ⟨1/48, 292, 1/12, 73, ⟨13/4, 1381/1000000, 269/25, 3943/1000, 3/5000000, 1408813/2000⟩, 1403/1000000, 209/20, 451/125,
    [(2831089/10000000, -3/10), (7441933/100000000, -27/250), (345437/625000, -969/10000), (1868071/50000000, 611/10000), (828009/5000000, 837/10000), (2544093/10000000000, 121/500), (1228967/100000000, 253/1000), (3024923/100000000000, 211/500), (9939527/100000000000, 433/1000), (7686569/100000000000000, 637/1000)], 29626111/31250000,
    [],
    ⟨341/100, 3/2, 24, [(1, 0)], [(550461/500000, -139/10000), (1073159/25000000, -223/50000), (406897/1250000000, 49/125)], 60651/12500000, 139531/100000, 25241/250000, 804157/100000000, 0, 1241/62500000000⟩, (193697/1000000000000000000, 791/1000)⟩
theorem first : job.first chain = true := by decide +kernel
theorem close : job.close chain.δ' chain.n' chain.last chain.S.s = true := by decide +kernel
theorem later : job.Later chain.δ' chain.n' chain.last chain.S.s chain.links := close
theorem total : job.total chain ≤ 553/500000 := by decide +kernel
end Glaze.Game.Rate.Cert5of7All
