import Ml87.Glaze.Common.Tools.SpectrumChain
/-! # The certificate for the row 5 of 5 -/
namespace Glaze.Game.Rate.Cert5of5
open Common.Spectrum
def job : Job := ⟨60, 549/10, 20000000000/289096138311, 46887360000/46887769621, 3/20, 10041/5, 59496, 1861243/2500, 1498⟩
def chain : Common.Spectrum.Chain := ⟨1/48, 288, 1/12, 72, ⟨37/12, 1241/1000000, 1123/100, 4669/1000, 57/100000000, 2193621/2500⟩, 211/200000, 231/25, 3463/1000,
    [(7504649/10000000, -3/20), (2483969/10000000, 439/5000), (316733/12500000, 977/10000), (506833/125000000, 79/250), (988629/1000000000, 163/500), (1102929/1000000000000, 583/1000), (663117/5000000000000, 593/1000)], 957251499/1000000000,
    [],
    ⟨331/100, 87/100, 24, [(1, 0)], [(1103529/1000000, -969/100000), (4948133/50000000000, 461/1000)], 560013/100000000, 315761/250000, 108253/1000000, 809733/100000000, 0, 33233/50000000000⟩, (95521/125000000000000000, 31/40)⟩
theorem first : job.first chain = true := by decide +kernel
theorem close : job.close chain.δ' chain.n' chain.last chain.S.s = true := by decide +kernel
theorem later : job.Later chain.δ' chain.n' chain.last chain.S.s chain.links := close
theorem total : job.total chain ≤ 1959/500000 := by decide +kernel
end Glaze.Game.Rate.Cert5of5
