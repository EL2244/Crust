import Common.Tools.SpectrumChain
/-! # The certificate for the row 5 of 7 with 6 signers -/
namespace Glaze.Game.Rate.Cert5of7Six
open Common.Spectrum
def job : Job := ⟨49, 1119/25, 83410575599200/117492037319169, 21030531194800/21030554859507, 1/4, 12056/5, 63483, 6699799/10000, 899⟩
def chain : Common.Spectrum.Chain := ⟨1/48, 300, 1/12, 75, ⟨15/4, 713/500000, 531/50, 731/200, 53/100000000, 6929703/10000⟩, 699/500000, 1039/100, 3591/1000,
    [(4742303/10000000, -1/4), (1216177/25000000, -443/10000), (1044027/2000000, -67/2000), (4579199/500000000, 151/1000), (3392917/50000000, 161/1000), (9609631/10000000000, 69/200), (1073719/2500000000, 89/250), (70747/10000000000, 243/500), (28517/12500000000, 497/1000), (29839/250000000000, 627/1000)], 3794629/4000000,
    [],
    ⟨94/25, 7/5, 24, [(1, 0)], [(208327/2500000, -401/50000), (9246833/10000000, 0), (496157/200000000000, 11/20)], 79361/125000000, 1268383/1000000, 381723/5000000, 6339/1000000, 97597/250000000, 29987/1000000000000⟩, (27567/1250000000000000000, 161/200)⟩
theorem first : job.first chain = true := by decide +kernel
theorem close : job.close chain.δ' chain.n' chain.last chain.S.s = true := by decide +kernel
theorem later : job.Later chain.δ' chain.n' chain.last chain.S.s chain.links := close
theorem total : job.total chain ≤ 1187/1000000 := by decide +kernel
end Glaze.Game.Rate.Cert5of7Six
