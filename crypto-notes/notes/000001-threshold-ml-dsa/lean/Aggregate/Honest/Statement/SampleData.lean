import Aggregate.Circuit.Statement.Fidelity.ModRecorder
import Aggregate.Honest.Statement.Test

/-!
# One aggregate of the prover's code, and the test on its table

Three keys with unit weights are registered, and keys 0 and 2 sign one message. The words below are those of the prover's code: run/aggregate-forms.sh compares
them with the header and the table that the code writes.
This file imports no library, so that the test can be compiled.
-/

namespace Aggregate.Honest.Sample
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Tie

/-- The commitment to the list of keys. -/
def header : List UInt64 := [0x30000017d, 0xb98430071b6d4f3, 0xf9b8e1672b12e496, 0x612eeb4faaf55369, 0x8b3288746bbcda9d, 0x9674ef791d84f9a9,
  0x22f63c77f6a1cf1d, 0x1676443d3594a5a5, 0x706050403020100, 0xf0e0d0c0b0a0908, 0x1716151413121110,
  0x1f1e1d1c1b1a1918, 0x2726252423222120, 0x2f2e2d2c2b2a2928, 0x3736353433323130]
/-- The string that is signed: a zero byte, the context with its length, and the message. -/
def message : List (Fin 256) := [0, 4, 100, 101, 109, 111, 98, 108, 111, 99, 107, 32, 55]
/-- The statement of the circuit. Words 2 to 8 are the key of system 18, and the accumulated claim begins at word 32. -/
def words : List UInt64 := [0x1, 0xffff, 0x7fa14f737659fe3c, 0x4ee769e47d521c93, 0xca05f9f23d658c20, 0xb41a97230122a4c, 0x7782baf8cf7a71a4,
  0x6a52670c8e88ff9, 0x690c909fd2ae3235, 0xb98430071b6d4f3, 0xf9b8e1672b12e496, 0x612eeb4faaf55369,
  0x8b3288746bbcda9d, 0x9674ef791d84f9a9, 0x22f63c77f6a1cf1d, 0x1676443d3594a5a5, 0x706050403020100,
  0xf0e0d0c0b0a0908, 0x1716151413121110, 0x1f1e1d1c1b1a1918, 0x2726252423222120, 0x2f2e2d2c2b2a2920,
  0x3736353433323130, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, 0x0, 0x0, 0x0, 0xbc8ef9a625f0b513,
  0x237ac90903be3353, 0xf8b763b9eb6f4194, 0xb04825a6fc46c6bb, 0x29cd285772d7e234, 0xc7213973f88ce67d,
  0xcb79097ef6b4d846, 0xe27a3da98c500509, 0xd6c5e9c3da5c30d4, 0x6f30968ef7008f2, 0xc0af8c224510b430,
  0xa01c6a7a64c704dc, 0xf09953b3592a12ee, 0x7fb4bb64aa20c450, 0xfe67e64c82b66e8d, 0x2ff07d822fbedbf2,
  0x1b9574c5f5376b3c, 0x60603a1ec6bfde04, 0x824d3cc14bcf4f50, 0xdd0fa38d62d1a18, 0x0, 0x0, 0x0, 0x0,
  0x86d9739695b3153c, 0x645240a95d5613e6, 0x4cd823d575aefbc2, 0x9493ef5be7eda77b, 0xbbba93e99f67c1d2,
  0x778621847a4ee06b, 0xa224b8f4ba32358f, 0x619b907862825d41, 0xe429442ff3d39a56, 0x933d0f3674a9ddb2,
  0x53f6cb2451cd5517, 0xf063a4e4a73318f6, 0x71b28c596eb565e6, 0xc81be05945b59bf7, 0x99f052d5d7122386,
  0xf418b845c8f1dce5, 0x4840cd0bd03f9d2e, 0x84d0b8c041aab434, 0x264441ff24d721d8, 0xe5d8d8bd33fabac,
  0xd7073c1af7ab1c58, 0xdfc98c94e661e5cb, 0x5125753beccfb65a, 0xafb7fb37b05aa366, 0xb1106e1ef351c3fc,
  0xec02ea7f921e989d, 0x103d9ecc40809ee4, 0x3eca5268b249f6cb, 0x4045ea2aa814a33e, 0x5123a9929c2e1fca,
  0x2b6310fb91cd57c6, 0xdd66ad86d8b6071b, 0xbe8a2a311cfcb059, 0x2f573f0e78a6a2d9, 0xf78b5722b5774a2f,
  0xea23d9918b392802, 0x630b49cbcd4bf59f, 0x17f82982e16ec0a7, 0x3f4b98b55f4602a7, 0x96158299c1a7a754,
  0x5b968340e708d4e5, 0x49ca64fd275f1f3e, 0x102fd056e1c1032d, 0xcd17236170078556, 0xc9753a7fc86547a7,
  0x1fa46ea02c5f0ca0, 0xbf474b62ab64f6cc, 0x356bf93fdf2aaec1, 0x1fefd2fc38d2607, 0x6cf26e64c57c56eb,
  0x11d05c0530676a12, 0x76e3f5061d99ff3b, 0xa556edd4661f3200, 0x6157f7613d58bb15, 0x2da4cee93e67566d,
  0x99f01b38ab66460f, 0xf819cc693f01086, 0xbd440728bf1cb611, 0x1b714b0af986dfbf, 0x415c70fd25a275de,
  0x3ce1a01d98d2c023, 0x2bb733aa3264774a, 0x2b41cb296e5b39de, 0xc55e28a183354165, 0x4fdf0786d10bf471,
  0x3c4c926c92eb556b, 0x80faa1282a25d315, 0x82c3e21350c8279b, 0xd7aa3f3190a28d39, 0xb4f0c3eaf2f4cd65,
  0x16c2546e741bf213, 0x579bd2440181a050, 0x0, 0x0, 0x0, 0x0, 0xa6f641a01d69e10b, 0xfe1501aa38e1cb17,
  0xbf421ce179252d3b, 0xd47a8df2b97f0972, 0x598e2f9290ddcfe6, 0x767972a417190f9d, 0x81e608d52135284c,
  0xbf65752243bd4606, 0x4ae1f1769a9737b4, 0xea4368f450d1d4b0, 0xd4efb104e64be051, 0x23b6510ef2335a3b,
  0xba00a14919d4a191, 0xdda3e6e895a814b9, 0x2a981ba05ec67968, 0x60603383d0d0b821, 0xd51d6f8bf78cba59,
  0x83e2554ba0b1576c, 0x31604a4a9c1b0c0f, 0x9409d35a5465f042, 0x86e64c93b9d3e271, 0xaa11635d88c0f329,
  0xcdecfbe9e8a4bd03, 0xbf64cc66d924aa16, 0xc8ae65748507ffb7, 0x9075483db2fdd6ed, 0x847cc619bf18dafb,
  0x553b383d4f92aae6, 0xbcdd248541dd545, 0x92de402d8644122f, 0xce8c3573b6d11e96, 0xc14b5d3485de9cb4,
  0xe16f6cf174cf300b, 0x5dc9114738f18be5, 0xa0010394ad5476ec, 0x9fb46c3b6cf90ee8, 0xb6ba8d648a0c7a4e,
  0xe835bfee712b7244, 0x9179d178da837bb6, 0x55f5a782f80a2e6f, 0x4e8437fa70dcb279, 0x458d05a8734427b3,
  0x8473317c4c61505d, 0xab1047f25f82451, 0xed7ae6683fcf65a7, 0xaa84051eea09ee6b, 0x6d81fddb096e9e4e,
  0x62f26472e8d06121, 0x6fb90aa70d9f58eb, 0x18bd167402e9e722, 0x893aefe4803a7cba, 0x8144b1a47c5a34f2,
  0xdeed2e5df0ac1fc6, 0xda21a23aa5d2de79, 0x49e64ee08f3dc82c, 0x9e21b91779f51ed2, 0x4253ea619d95ab37,
  0x202765f7229f25b8, 0x7604ea5bcaaa6ca3, 0x8400295ff74ff1c4, 0x4ca45ee572b669a8, 0x298d7d6c3cd2b46e,
  0xd812447509e6fe73, 0xff84e5df0eefdde0, 0x85d31f03b1d7d284, 0xec2e2975dc9816dd, 0xc87b235df98e3b0a,
  0x9162b32dc25be95e, 0x1a198777c3a2897b, 0x22f4b3a1e1c5df2b, 0xe06fc3262998da27, 0x490ab5b0cfc73673,
  0x770e15e608d63159, 0x2dd795738df888df, 0xc0c90030fb9c68f6, 0x48ab0b7702a918b3, 0x8a4bc9636d929655,
  0xd00b50030b5b3abd, 0xb503d2631dcbc431, 0x835b61abbd8fe59e, 0x5, 0x0, 0x0, 0x0, 0x1bebfb68ee45050f,
  0xd0c0ebde29ab0adf, 0x30f8b53472dcc127, 0x1955ae2f6df2ea63, 0xf4d709e7b1ebbc12, 0xedc3119abdde583c,
  0x8399db477297a990]

/-- The tests on the list of terms of system 18 and a table: type 0, and one inner proof of 2^8 slots, where 64 spare
slots and two signers hold the message. -/
def test (list : List UInt8) (W : Array UInt64) : Bool :=
  match Iop.Mod.Fidelity.Tie.lays.lookup 18, Tie.read list with
  | some ly, some L => Run.witness ly W L 0 words &&
      Run.claim ly L 8 1 (fun _ j i => if j < 66 then (Value.wordsOf message).getD i 0 else 0) words
  | _, _ => false

end Aggregate.Honest.Sample
