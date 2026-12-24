import NistP.Spec.P384
import NistP.Spec.P521
import NistP.Protocol.Shell
import NistP.Protocol.SchnorrBatch
import NistP.Protocol.SchnorrSecurity
import NistP.Protocol.Rfc6979Thm

/-!
# The two curves

The theorems of this directory hold for every `Curve`. Here some are stated for the numbers of P-384
and P-521, without hypotheses on the curve, and the executable specification is run on published
vectors.
-/
namespace NistP
open Api

/-- The parameters of one of the two curves. -/
def IsNist (c : Params) : Prop := c = params384 ∨ c = params521

theorem IsNist.exists_curve {c : Params} (h : IsNist c) : ∃ C : Curve, C.toParams = c :=
  h.elim (fun e => ⟨P384, e.symm⟩) fun e => ⟨P521, e.symm⟩

/-- STATUS: On P-384 and P-521, every signature that `ecdsa_sign` writes is accepted by `ecdsaVerify`
under the public key that `mul_base` writes. -/
theorem nist_sign_verify {c : Params} (hc : IsNist c) {d k e rs : Bytes}
    (h : ecdsaSign c d k e = (.ok, rs)) :
    (mulBase c d).1 = .ok ∧ ecdsaVerify c rs (mulBase c d).2 e = .ok := by
  obtain ⟨C, rfl⟩ := hc.exists_curve
  exact Curve.api_sign_verify h

/-- STATUS: On P-384 and P-521, two parties whose keys are not zero modulo `n` get the same status OK
and the same bytes from `ecdh`. -/
theorem nist_ecdh_agree {c : Params} (hc : IsNist c) {a b : Bytes} (ha : beNat a % c.n ≠ 0)
    (hb : beNat b % c.n ≠ 0) :
    (ecdh c a (mulBase c b).2).1 = .ok ∧ ecdh c a (mulBase c b).2 = ecdh c b (mulBase c a).2 := by
  obtain ⟨C, rfl⟩ := hc.exists_curve
  have nz {k : Bytes} (h : beNat k % C.n ≠ 0) : C.scalar k ≠ 0 := fun e =>
    h (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 e))
  have dec {k : Bytes} (h : beNat k % C.n ≠ 0) :
      C.decodeXY (mulBase C.toParams k).2 = some (C.scalar k • C.G) := by
    have := smul_ne_zero (nz h) C.G_ne_zero
    rw [Curve.api_mulBase, Curve.result, ite_eq_right this]
    exact Curve.decodeXY_eq_some_iff.2 ⟨this, rfl⟩
  obtain ⟨z, hz⟩ := (Curve.exists_ecdhSecret_iff (C := C)).2
    ⟨nz ha, smul_ne_zero (nz hb) C.G_ne_zero⟩
  rw [Curve.api_ecdh a (dec hb) hz, Curve.api_ecdh b (dec ha) ((Curve.ecdh_agree _ _ _).1 hz)]
  exact ⟨rfl, rfl⟩

/-- STATUS: On P-384 and P-521, a string of `2 L` zero bytes is refused as a point. -/
theorem nist_zeros_invalid {c : Params} (hc : IsNist c) :
    pointCheck c (zeros (2 * c.bytes)) = .invalid := by
  rcases hc with rfl | rfl <;> decide +kernel

/-- STATUS: On P-384 and P-521, a deterministic signature by RFC 6979 passes verification under the
public key, whatever the keyed hash function is. -/
theorem nist_rfc6979 {c : Params} (hc : IsNist c) {mac : Bytes → Bytes → Bytes} {hlen d r s : ℕ}
    {h : Bytes} {Q : ℕ × ℕ} (hQ : c.mul d c.g = some Q)
    (hs : Exec.Rfc6979.Signs c mac hlen d h (r, s)) :
    Exec.ecdsaVerify c Q (Exec.bits2int c h) r s = true := by
  obtain ⟨C, rfl⟩ := hc.exists_curve
  exact Curve.rfc6979_sign_verifies hQ hs

open Exec.Schnorr in
/-- STATUS: On P-384 and P-521, every Schnorr signature made under a seed and its public key is
accepted. -/
theorem nist_schnorr {c : Params} (hc : IsNist c) (S : Suite) (seed ctx m : Bytes) :
    verify c S (publicKey c S seed) ctx m (sign c S seed (publicKey c S seed) ctx m) = true := by
  obtain ⟨C, rfl⟩ := hc.exists_curve
  exact Curve.Schnorr.verify_sign seed ctx m

open Exec.Schnorr Curve.Schnorr in
/-- STATUS: With the label and SHAKE256 of the suite of the example scheme, `verify` accepts exactly
if key and signature encode finite points `A`, `R` and a reduced scalar `s` with `s G = R + c A`. -/
theorem nist_schnorr_verify (pk ctx m sig : Bytes) :
    verify params521 suite521 pk ctx m sig = true ↔ Valid P521 suite521 pk ctx m sig :=
  verify_iff (C := P521)

open Exec.Schnorr Curve.Schnorr Vartime in
/-- STATUS: On P-384 and P-521, for any suite, a list with a signature that `verify` refuses passes the
batch verifier for at most a share `2^-127` of the values of the hash that gives the weights. -/
theorem nist_schnorr_batch {c : Params} (hc : IsNist c) (S : Suite) {ctx : Bytes} {items : List Item}
    (hbad : ∃ i ∈ items, verify c S i.pk ctx i.m i.sig = false) (rnd : Bytes) :
    share (fun z : Fin items.length → Fin (2 ^ 128) =>
      verifyBatch c (withWeightHash S (List.ofFn fun i => beBytes 16 (z i)).flatten) rnd ctx
        items = true) ≤ 1 / 2 ^ 127 := by
  obtain ⟨C, rfl⟩ := hc.exists_curve
  obtain ⟨i, hi, h⟩ := hbad
  exact verifyBatch_sound ⟨i, hi, fun hv => by simp [verify_iff.2 hv] at h⟩ rnd

/-! ## Test vectors

From RFC 6979 (A.2.6, A.2.7), RFC 5903 (8.2, 8.3) and the NIST CAVP file SigVer.rsp for FIPS 186-3 (SHA-1). These are
tests, run by the compiler's evaluator; `tools/Vectors.lean` runs all the published vectors of the method. -/
section
open Hash

#guard ecdsaSign params384
  (hex "6b9d3dad2e1b8c1c05b19875b6659f4de23c3b667bf297ba9aa47740787137d896d5724e4c70a825f872c9ea60d2edf5")
  (hex "180ae9f9aec5438a44bc159a1fcb277c7be54fa20e7cf404b490650a8acc414e375572342863c899f9f2edf9747a9b60")
  (digestToE params384 (hex "af2bdbe1aa9b6ec1e2ade1d694f41fc71a831d0268e9891562113d8a62add1bf")) = (.ok,
  (hex "21b13d1e013c7fa1392d03c5f99af8b30c570c6f98d4ea8e354b63a21d3daa33bde1e888e63355d92fa2b3c36d8fb2cdf3aa443fb107745bf4bd77cb3891674632068a10ca67e3d45db2266fa7d1feebefdc63eccd1ac42ec0cb8668a4fa0ab0"))
#guard ecdsaSign params521
  (hex "00fad06daa62ba3b25d2fb40133da757205de67f5bb0018fee8c86e1b68c7e75caa896eb32f1f47c70855836a6d16fcc1466f6d8fbec67db89ec0c08b0e996b83538")
  (hex "01546a108bc23a15d6f21872f7ded661fa8431ddbd922d0dcdb77cc878c8553ffad064c95a920a750ac9137e527390d2d92f153e66196966ea554d9adfcb109c4211")
  (digestToE params521 (hex "9a9083505bc92276aec4be312696ef7bf3bf603f4bbd381196a029f340585312313bca4a9b5b890efee42c77b1ee25fe")) = (.ok,
  (hex "01ea842a0e17d2de4f92c15315c63ddf72685c18195c2bb95e572b9c5136ca4b4b576ad712a52be9730627d16054ba40cc0b8d3ff035b12ae75168397f5d50c6745101f21a3cee066e1961025fb048bd5fe2b7924d0cd797babe0a83b66f1e35eeaf5fde143fa85dc394a7dee766523393784484bdf3e00114a1c857cde1aa203db65d61"))
#guard mulBase params384
  (hex "099f3c7034d4a2c699884d73a375a67f7624ef7c6b3c0f160647b67414dce655e35b538041e649ee3faef896783ab194") = (.ok,
  (hex "667842d7d180ac2cde6f74f37551f55755c7645c20ef73e31634fe72b4c55ee6de3ac808acb4bdb4c88732aee95f41aa9482ed1fc0eeb9cafc4984625ccfc23f65032149e0e144ada024181535a0f38eeb9fcff3c2c947dae69b4c634573a81c"))
#guard ecdh params384
  (hex "099f3c7034d4a2c699884d73a375a67f7624ef7c6b3c0f160647b67414dce655e35b538041e649ee3faef896783ab194")
  (hex "e558dbef53eecde3d3fccfc1aea08a89a987475d12fd950d83cfa41732bc509d0d1ac43a0336def96fda41d0774a3571dcfbec7aacf3196472169e838430367f66eebe3c6e70c416dd5f0c68759dd1fff83fa40142209dff5eaad96db9e6386c") = (.ok,
  (hex "11187331c279962d93d604243fd592cb9d0a926f422e47187521287e7156c5c4d603135569b9e9d09cf5d4a270f59746"))
#guard ecdh params521
  (hex "0037ade9319a89f4dabdb3ef411aaccca5123c61acab57b5393dce47608172a095aa85a30fe1c2952c6771d937ba9777f5957b2639bab072462f68c27a57382d4a52")
  (hex "00d0b3975ac4b799f5bea16d5e13e9af971d5e9b984c9f39728b5e5739735a219b97c356436adc6e95bb0352f6be64a6c2912d4ef2d0433ced2b6171640012d9460f015c68226383956e3bd066e797b623c27ce0eac2f551a10c2c724d9852077b87220b6536c5c408a1d2aebb8e86d678ae49cb57091f4732296579ab44fcd17f0fc56a") = (.ok,
  (hex "01144c7d79ae6956bc8edb8e7c787c4521cb086fa64407f97894e5e6b2d79b04d1427e73ca4baa240a34786859810c06b3c715a3a8cc3151f2bee417996d19f3ddea"))
#guard ecdsaVerify params384
  (hex "8d9d3e3d0b2b2871ea2f03f27ba8699f214be8d875c0d770b0fff1c4ce341f0c834ac11f9ec12bfdb8320b1724c8c22062150dfba8e65c0c7be7ef81c87241d2c37a83c27eb31ccc2b3c3957670a744c81be6d741340b5189cc0c547df81b0d2")
  (hex "0874a2e0b8ff448f0e54321e27f4f1e64d064cdeb7d26f458c32e930120f4e57dc85c2693f977eed4a8ecc8db981b4d91f69446df4f4c6f5de19003f45f891d0ebcd2fffdb5c81c040e8d6994c43c7feedb98a4a31edfb35e89a30013c3b9267")
  (digestToE params384 (hex "a871caf9fff9856031a79a55b96753c1a34ccb73")) = .ok
#guard ecdsaVerify params384
  (hex "2112385a75d4edda89ae2bc3c74524dc792544a3a52fdb588da3f0feaee6a11623db275e2ab8abdd998cc42a29c608568d308a3987b81c595f8cec19898b1a42da8eda97496af280033b0f915283f171fed7e2a221fa9c78927962189333f437")
  (hex "6881154cfe3f09affbee04cd387b27b7854326faf8906c4b9c9e6ac2c632e0d59717b3f33f6d747d7b7cbb4e4dc01fb8ba295ae0966f06ad9d84b3bb4da7f99b56044c99f88d71082cfea6964ea3c63bb79806a6a41fcc314b55b3f64f82b68a")
  (digestToE params384 (hex "8a6429d55885146f7aab582a1aa9360fa9591b0a")) = .invalid
#guard ecdsaVerify params521
  (hex "0144c1a1e075aced5e10f50ab7ab0f795bac07439c953ca0c749dc12d50a7e4dce21850dac1fd773e46576335a555f20d266842a8bb47fb464fe3fe297e9ee356e480125f3b6f1cf7eb704bd37391a43034df9260c4d5fdccd583bf65dd5ab4b007c8f837a31a0b7c5a0be3743a187b2569841fc4c69f816c8234d8ae845b92fb9263242")
  (hex "01939b25d13ee8e04203643ba3709526a92912b0e98f06962fb217ed18d1ba52bff192640f980d3f7f92c116b5d94dfd48c25a26b72acb9425e316b3d2ac130a69430122d0809c5de123c6e5373c1680a4d566c565408b6750d942c024d56c0d6761807adf9dab454b84254671dc68f6917f09a442643e6db1bb35e6796816dd3e5c6a7a")
  (digestToE params521 (hex "6f89ccb8daf6d4ee583b04786812da9e2960a6e5")) = .invalid
#guard ecdsaVerify params521
  (hex "001e7cbb20c9a66abf149c79d11859051d35cfddd04f420dd23bd3206c82b29e782453cabfefe792e4e3e68c9bf6bf50d5a00ba5dd73b41378fb46e91ca797dbb25000f1e9252573c003cb77f22c8c6d56f2149f7e8d88d699983da9250c8edfd4b9f864a46c48819524651886e3fd56492f4b6c75fb50a1d59e8bfc25f9fd42dc4e1d37")
  (hex "00f50a08703250c15f043c8c46e99783435245cf98f4f2694b0e2f8d029a514dd6f0b086d4ed892000cd5590107aae69c4c0a7a95f7cf74e5770a07d5db55bce4ab400f2c770bab8b9be4cdb6ecd3dc26c698da0d2599cebf3d904f7f9ca3a55e64731810d73cd317264e50baba4bc2860857e16d6cbb79501bc9e3a32bd172ea8a71dee")
  (digestToE params521 (hex "ca6b94a2773e9b7392b2a6b2863efb113fea8bba")) = .ok

end

end NistP
