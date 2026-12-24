import Ml87.Glaze.Common.Tools.SpectrumChain
/-! # The certificate for the row 5 of 7 with 5 signers -/
namespace Glaze.Game.Rate.Cert5of7
open Common.Spectrum
def job : Job := ⟨60, 549/10, 109214326250000/1458680819163093, 128276831867080/128279024919999, 1/4, 18663/10, 54397, 3837783/5000, 1124⟩
def chain : Common.Spectrum.Chain := ⟨1/48, 304, 1/12, 76, ⟨37/12, 1399/1000000, 1029/100, 2167/500, 61/100000000, 8492143/10000⟩, 317/250000, 9459/1000, 911/250,
    [(2108823/5000000, -1/4), (6228131/100000000, -67/2000), (4513213/10000000, -227/10000), (50037/2000000, 161/1000), (2274601/50000000, 183/1000), (2116489/1000000000, 81/250), (597313/5000000000, 54/125), (585521/5000000000, 443/1000), (113963/1000000000000, 67/100), (483237/50000000000000, 681/1000)], 933976507/1000000000,
    [],
    ⟨331/100, 6/5, 24, [(1, 0)], [(2685293/5000000, -11/500), (3129037/5000000, -127/10000), (9747321/10000000000, 171/500)], 502/78125, 254087/200000, 26283/250000, 785297/100000000, 0, 35853/10000000000000⟩, (125551/10000000000000000000, 399/500)⟩
theorem first : job.first chain = true := by decide +kernel
theorem close : job.close chain.δ' chain.n' chain.last chain.S.s = true := by decide +kernel
theorem later : job.Later chain.δ' chain.n' chain.last chain.S.s chain.links := close
theorem total : job.total chain ≤ 807/5000000 := by decide +kernel
end Glaze.Game.Rate.Cert5of7
