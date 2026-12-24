import Sylvanite.Spec.Math.Cost.Samp
import Sylvanite.Spec.Math.Protocol.Final
import Sylvanite.Spec.Lemmas.Math.Protocol.InstancesMore
/-! The constants of the reductions' Gaussian sampler. Written by tools/gen/gauss.py. -/
set_option maxRecDepth 8000
namespace Sylvanite.Cost
open Suites Nizk

def gaussB_P192T : ℕ := 20
def gaussC_P192T : List ℕ := [
  0xfffffff615248a35, 0xffffffec2a4914cd, 0xffffffd854922b22, 0xffffffb0a9245c69,
  0xffffff615248d169, 0xfffffec2a492052d, 0xfffffd85492593c4, 0xfffffb0a92514d36,
  0xfffff61524bb3124, 0xffffec2a49d8bd28, 0xffffd854953ae5c1, 0xffffb0a9309b78d2,
  0xffff615279cda313, 0xfffec2a555f5ed6a, 0xfffd854c3555840d, 0xfffb0a9e904a0e34,
  0xfff61555b6d33eff, 0xffec2b0dc4bb622d, 0xffd857a4d68da7e7, 0xffb0b56e6799b781,
  0xff61836beac7fd0b, 0xfec368f5d8f9f571, 0xfd885970ec213c3b, 0xfb16c96859f44a5b,
  0xf645b0f9dcc98796, 0xecea0319155cd8ac, 0xdb404b9fe947d62e, 0xbbc711897f6ca2f1,
  0x89bc6e6b25205db7, 0x4a1b38e10abb6c97, 0x1573bfc7264fd8d6, 0x01cc31cc88e04b68,
  0x00033b4300bbd5e0, 0x0000000a7149f847, 0x000000000000006e, 0x0000000000000001,
  0x0000000000000001, 0x0000000000000001, 0x0000000000000001]
def gaussB_V192 : ℕ := 28
def gaussC_V192 : List ℕ := [
  0xfffffffffff78593, 0xffffffffffef0b26, 0xffffffffffde164b, 0xffffffffffbc2c96,
  0xffffffffff78592c, 0xfffffffffef0b258, 0xfffffffffde164af, 0xfffffffffbc2c95d,
  0xfffffffff78592ba, 0xffffffffef0b2573, 0xffffffffde164ae6, 0xffffffffbc2c95cc,
  0xffffffff78592b98, 0xfffffffef0b2572f, 0xfffffffde164ae5f, 0xfffffffbc2c95cc2,
  0xfffffff78592b995, 0xffffffef0b257371, 0xffffffde164ae800, 0xffffffbc2c95d47e,
  0xffffff78592bbaf4, 0xfffffef0b257bdc9, 0xfffffde164b09b17, 0xfffffbc2c965b443,
  0xfffff78592dd60dd, 0xffffef0b2602a317, 0xffffde164d24cb9e, 0xffffbc2c9ec7acb0,
  0xffff78594f87accc, 0xfffef0b2e6f0943f, 0xfffde166ed657ac5, 0xfffbc2d258d77bd6,
  0xfff785b6a9bafabe, 0xffef0bb532755508, 0xffde1889d7630910, 0xffbc35912c82fe6c,
  0xff787d15ef1bc601, 0xfef141e73407ebe2, 0xfde3a223f186e838, 0xfbcbb8e3fdd47ef9,
  0xf7a91eadd2dbc7eb, 0xef97c8ecf211b567, 0xe03cc3291135b725, 0xc46a63f3ee25a87d,
  0x96b3154471b173cd, 0x58b65a32f4b73ed0, 0x1ebddfe76879cdf2, 0x03b10d4e9c01c951,
  0x000da0c33f0cd92c, 0x000000b9b8c90b08, 0x00000000000086bd, 0x0000000000000001,
  0x0000000000000001, 0x0000000000000001, 0x0000000000000001]
def gaussB_V192T : ℕ := 28
def gaussC_V192T : List ℕ := [
  0xfffffffffff78593, 0xffffffffffef0b26, 0xffffffffffde164b, 0xffffffffffbc2c96,
  0xffffffffff78592c, 0xfffffffffef0b258, 0xfffffffffde164af, 0xfffffffffbc2c95d,
  0xfffffffff78592ba, 0xffffffffef0b2573, 0xffffffffde164ae6, 0xffffffffbc2c95cc,
  0xffffffff78592b98, 0xfffffffef0b2572f, 0xfffffffde164ae5f, 0xfffffffbc2c95cc2,
  0xfffffff78592b995, 0xffffffef0b257371, 0xffffffde164ae800, 0xffffffbc2c95d47e,
  0xffffff78592bbaf4, 0xfffffef0b257bdc9, 0xfffffde164b09b17, 0xfffffbc2c965b443,
  0xfffff78592dd60dd, 0xffffef0b2602a317, 0xffffde164d24cb9e, 0xffffbc2c9ec7acb0,
  0xffff78594f87accc, 0xfffef0b2e6f0943f, 0xfffde166ed657ac5, 0xfffbc2d258d77bd6,
  0xfff785b6a9bafabe, 0xffef0bb532755508, 0xffde1889d7630910, 0xffbc35912c82fe6c,
  0xff787d15ef1bc601, 0xfef141e73407ebe2, 0xfde3a223f186e838, 0xfbcbb8e3fdd47ef9,
  0xf7a91eadd2dbc7eb, 0xef97c8ecf211b567, 0xe03cc3291135b725, 0xc46a63f3ee25a87d,
  0x96b3154471b173cd, 0x58b65a32f4b73ed0, 0x1ebddfe76879cdf2, 0x03b10d4e9c01c951,
  0x000da0c33f0cd92c, 0x000000b9b8c90b08, 0x00000000000086bd, 0x0000000000000001,
  0x0000000000000001, 0x0000000000000001, 0x0000000000000001]
def gaussB_B192 : ℕ := 28
def gaussC_B192 : List ℕ := [
  0xfffffffffff78593, 0xffffffffffef0b26, 0xffffffffffde164b, 0xffffffffffbc2c96,
  0xffffffffff78592c, 0xfffffffffef0b258, 0xfffffffffde164af, 0xfffffffffbc2c95d,
  0xfffffffff78592ba, 0xffffffffef0b2573, 0xffffffffde164ae6, 0xffffffffbc2c95cc,
  0xffffffff78592b98, 0xfffffffef0b2572f, 0xfffffffde164ae5f, 0xfffffffbc2c95cc2,
  0xfffffff78592b995, 0xffffffef0b257371, 0xffffffde164ae800, 0xffffffbc2c95d47e,
  0xffffff78592bbaf4, 0xfffffef0b257bdc9, 0xfffffde164b09b17, 0xfffffbc2c965b443,
  0xfffff78592dd60dd, 0xffffef0b2602a317, 0xffffde164d24cb9e, 0xffffbc2c9ec7acb0,
  0xffff78594f87accc, 0xfffef0b2e6f0943f, 0xfffde166ed657ac5, 0xfffbc2d258d77bd6,
  0xfff785b6a9bafabe, 0xffef0bb532755508, 0xffde1889d7630910, 0xffbc35912c82fe6c,
  0xff787d15ef1bc601, 0xfef141e73407ebe2, 0xfde3a223f186e838, 0xfbcbb8e3fdd47ef9,
  0xf7a91eadd2dbc7eb, 0xef97c8ecf211b567, 0xe03cc3291135b725, 0xc46a63f3ee25a87d,
  0x96b3154471b173cd, 0x58b65a32f4b73ed0, 0x1ebddfe76879cdf2, 0x03b10d4e9c01c951,
  0x000da0c33f0cd92c, 0x000000b9b8c90b08, 0x00000000000086bd, 0x0000000000000001,
  0x0000000000000001, 0x0000000000000001, 0x0000000000000001]
end Sylvanite.Cost
