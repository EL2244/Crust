import Ml87.Glaze.Common.Tools.SpectrumChain
/-! # The certificate for the row 5 of 7 with 7 signers -/
namespace Glaze.Game.Rate.Cert5of7All
open Common.Spectrum
def job : Job := ⟨60, 549/10, 578477536000/8722274754159, 895133693397944/895191027793875, 1/4, 1785, 54282, 3797971/5000, 1498⟩
def chain : Common.Spectrum.Chain := ⟨1/48, 288, 1/12, 72, ⟨5/2, 211/200000, 54/5, 1409/250, 1/1562500, 9244589/10000⟩, 123/100000, 2341/250, 1801/500,
    [(2036601/5000000, -1/4), (792977/5000000, -67/2000), (3684469/10000000, -227/10000), (872153/25000000, 43/250), (3888251/100000000, 183/1000), (4631187/10000000000, 189/500), (6796789/10000000000, 389/1000), (190873/500000000000, 77/125), (3170019/10000000000000, 627/1000)], 58679859/62500000,
    [],
    ⟨13/4, 6/5, 24, [(1, 0)], [(1564499/1000000, -561/10000), (2547081/1000000000, 67/200), (63471/50000000, 43/125)], 20873/1250000, 1259817/1000000, 6277/50000, 639021/100000000, 0, 11189/500000000000⟩, (95521/125000000000000000, 31/40)⟩
theorem first : job.first chain = true := by decide +kernel
theorem close : job.close chain.δ' chain.n' chain.last chain.S.s = true := by decide +kernel
theorem later : job.Later chain.δ' chain.n' chain.last chain.S.s chain.links := close
theorem total : job.total chain ≤ 3391/10000000 := by decide +kernel
end Glaze.Game.Rate.Cert5of7All
