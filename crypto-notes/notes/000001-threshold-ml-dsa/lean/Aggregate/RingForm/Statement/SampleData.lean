import Aggregate.Honest.Statement.Test
import Aggregate.RingForm.Statement.Recorder

/-!
# One aggregate of the ring form from the prover's code, and the test on its table

Four keys with unit weights are registered, and keys 0 and 2 sign one message. The words below are those of the prover's code: run/aggregate-forms.sh compares
them with the header and the table that the code writes.
This file imports no library, so that the test can be compiled.
-/

namespace Aggregate.RingForm.Sample
open Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Tie Aggregate.Honest

/-- The header of the list of keys. -/
def header : List UInt64 := [0x400000177, 0x840322ee43cb12d9, 0x4842682dbbdcfa0b, 0x5597391b6958f126, 0x8f66fe0ed3ddf7b8, 0x47c43595afaf285a,
  0x734e5d615eba357c, 0xefcc68ae0841efe1, 0x706050403020100, 0xf0e0d0c0b0a0908, 0x1716151413121110,
  0x1f1e1d1c1b1a1918, 0x2726252423222120, 0x2f2e2d2c2b2a2928, 0x3736353433323130]
/-- The string that is signed: a zero byte, the context with its length, and the message. -/
def message : List (Fin 256) := [0, 5, 99, 97, 115, 101, 115, 98, 108, 111, 99, 107, 32, 55]
/-- The statement of the circuit. Words 2 to 8 are the key of system 19, and the accumulated claim begins at word 32. -/
def words : List UInt64 := [0x1, 0xffff, 0x3fffd382dfd7d00, 0x31bfe112a2f0f1e8, 0xe1974465e96a9e10, 0x3f2b5c90c879b222, 0xd5293fae92738884,
  0x5c76638ed293181d, 0x3139586217ba15bd, 0x840322ee43cb12d9, 0x4842682dbbdcfa0b, 0x5597391b6958f126,
  0x8f66fe0ed3ddf7b8, 0x47c43595afaf285a, 0x734e5d615eba357c, 0xefcc68ae0841efe1, 0x706050403020100,
  0xf0e0d0c0b0a0908, 0x1716151413121110, 0x1f1e1d1c1b1a1918, 0x2726252423222120, 0x2f2e2d2c2b2a2920,
  0x3736353433323130, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x0, 0x1, 0x0, 0x0, 0x0, 0xdff34be3fc1b4f92,
  0xed2142b2a8ab6e27, 0x517ef8968e060db4, 0x28d6309d6c7ad031, 0x86b03a1444f2315f, 0x4d0b94b92389daba,
  0xd43ec2f0c311373f, 0x96c5278181ba60fc, 0xb60b75358c7858b4, 0x1e7326a711f1b20, 0xd98f8c7db3026e44,
  0xf7c60277c8a4d2e7, 0xc822f42d7b3e984c, 0x5d85c9abc3c1adc0, 0xfe1a2cb38778c3a1, 0xbf474ca0f6780b69,
  0xf75b81753e8d704b, 0x35963831c666e6a5, 0x4f6b7e1e87fbaa3f, 0x8404e026431bf776, 0xb6d49934cc0c4155,
  0x485bc2f17782e73f, 0x639662407b51a08b, 0xae0adb7038e55b86, 0xd62064fa0a6bf305, 0xef7e08538ad3e0fb,
  0x3caf6567a3bbd655, 0xcb08afdaa618945e, 0x7089fc25b4a7a221, 0x10a13aa363ce5167, 0xa21772140c297cf4,
  0x347f78da6722e9b5, 0x5f9c37a5ff0ba4ed, 0x869e6a2d4eddc60f, 0x9af81ea67373e9ab, 0x5bcc0172df985a44,
  0xb1a4eb8b1c8f5a2b, 0x96789ff840602722, 0xc619a0579dd4d156, 0x7a7e7d7adf82a478, 0xa7d3570d3e877e3c,
  0x5b46192069f53030, 0x7203297f95a17904, 0x6fe2847d67fdee3b, 0x9ead38332ff6360a, 0xa6c8f77be7af6bb1,
  0x74ea25dfb2e3273f, 0xf7886a727ee13b00, 0x9dc19377bafbb5b8, 0x86c7bb7dd755dc6d, 0x865ecd70d1c7caa,
  0x439889c12317125b, 0x910a3dd78fe415e3, 0xe4cf83a65a7a8e65, 0xefb9ff3fee585438, 0x80cf4c31a66b7c19,
  0x5b1a8804a7202c22, 0xbad5e29a49c9b86b, 0x36c9e09aaf1baf3f, 0x8ebcd8bcdb72b654, 0x683b806945931967,
  0x2f7707e06dc31216, 0xb0f8cd6a3b529ff1, 0x1d326860359c7c7b, 0xe7eed354ccbcbf25, 0x3a2cfaeb1843ade,
  0x3223f2581819a5d3, 0x5ed5025c8c6202b7, 0x182396c11a474e6, 0xe4dd0ae8fc7ac0bb, 0x7e475d613b92d73d,
  0x78dd90aaeea348af, 0xebac10526c3a5420, 0xe16fa589b88140e5, 0xa0af4dfba6aa5bb8, 0xa1b6431e1fdbcdf1,
  0x7e2efcae7c140593, 0x845e43cee3ab1d60, 0x63d261edd3c113f3, 0x77bf9c784a512af1, 0x79ead952d402e261,
  0xbd25d0cf888ce343, 0x8e4d907bd5d57047, 0xc2c76004715d333a, 0xf46b98f98cc8a0af, 0xc81e58dd4a2dfae8,
  0xea2c3af1c2785030, 0x92ea1e33d578958c, 0x333b0e3798ded297, 0x73d134a74bb8784f, 0xfa4e323a517fca9d,
  0x965a55c706b5068c, 0x0, 0x0, 0x0, 0x0, 0x9d6b07fa39a12f12, 0x66ac8da9c1dec53e, 0xe34daf53af6ad185,
  0xacc7ef556de83591, 0x46ceabace2c9c06c, 0x1f715c69f9d7ae53, 0x90d757ded6473356, 0xfa6d259444ed85e1,
  0x52dd4480c48708d6, 0xf1943b059f73fe3b, 0xa89adcb06687616f, 0x79025e3eb66fe0a6, 0x7643fac1ee84716b,
  0x4df1762dbb1c0ced, 0xdbd3504195a4e155, 0xdff565e09968833, 0x60fa9fd2a3968a26, 0xd1f386376169683f,
  0xfbd917ea40604d3a, 0x31b63aa0d6c5ab38, 0x54b57abd2fe794e4, 0x5ee46274510e963f, 0x3d9634f1bb2e6afe,
  0x23028bdd26cd1431, 0x6cbb1d66dc113387, 0x386b0d55deee57ca, 0xd211f6cd2fe541b, 0x48e7620547ab91b7,
  0x983101075da8f0cd, 0x136efbefdb158403, 0x2642e74109ad3d96, 0xa0dfca7950223a7a, 0x32eccc298f2734a8,
  0x404e4992f0b38053, 0x24bb8ce2ba9551cc, 0xd2d836e59e78937a, 0xa45e4fc3047353ed, 0x3c72bd4ed2239aba,
  0xc9ff028932f797a8, 0x72d014e3fa4e493, 0x8c4afb524ead4bba, 0x6d2c2311a60b7e72, 0x8a572487318fc7de,
  0x281b1bf8f0f3b0b2, 0xe5e238a795b1e0f7, 0x2a75e186478f7124, 0xac93fb2cfb52d27, 0xbb7b074ecfffea0e,
  0x1b945b94e8af5189, 0x50632040899ffdc, 0x28fe3ec6cf616934, 0x577da6056eb0ca30, 0xe72b56f908f324fe,
  0xfd925596b421aee9, 0xbf9e0a75d564dd98, 0xcd2372c8ac31968d, 0x8e2308ed270aa1f9, 0x272c9349a70b9046,
  0x61f1c8e4a4bc07ed, 0xe43933ce987a253, 0x9eec73866fdd267, 0x10a92ed4b92996f0, 0xcb1ef494f6c63d87,
  0xef31293c9339a13c, 0xe43d3df66263e6ca, 0x51d5bc83d78b4d1f, 0x7e0039b62fe07883, 0xb5c702bcccc2cd0,
  0x855e82b53f8469ce, 0x27651fcdcce3d81e, 0x50c586d1a4e5249b, 0x56f7e1701bd40026, 0x56728f967c5620fa,
  0x883f06ee139f101a, 0xc3af4332e04ea875, 0xea2777fa6a6eddbf, 0x986fb0b33c4b82b, 0xd4bb71bcf2214fd3,
  0xf2e0ef3d698b1bf6, 0xb076d5ae9b9d21b8, 0x5, 0x0, 0x0, 0x0, 0x4846aabe75c96edb, 0xebd8b5ebad822816,
  0xcad731f6dd404f2a, 0xf69fdc1033fcf550, 0x5defeebdb0d43cfc, 0xe2ef1c4b44ab1a17, 0x93d58f3739ae58db]

/-- The test on the list of terms of system 19 and a table. -/
def test (list : List UInt8) (W : Array UInt64) : Bool :=
  match Rec.lays.lookup 19, Tie.read list with
  | some ly, some L => Run.witness ly W L 0 words &&
      Run.claim ly L 8 1 (fun _ j i => if j < 18 then (Value.wordsOf message).getD i 0 else 0) words
  | _, _ => false

end Aggregate.RingForm.Sample
