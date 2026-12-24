import Frm.SigVrf
import Frm.SigCurve
import Frm.VecSha
namespace Frm.Vec
open Skel Skel.Dist Lean.Grind Arith Frm.Sig Standards.Rfc8032

abbrev L := Zp Ed25519.L
/-- The logarithm of the point Q is not known. The group is therefore Zp n × Zp n, where (a, b) stands for a B + b Q, and these are
its 32 bytes. -/
def edAt (Q : Nat × Nat) (R : L × L) : Bytes := ⟨32, edEnc (Standards.Rfc7748.edwards25519.add
  (Ed25519.mul (R.1 : Fin _).val Ed25519.B) (Ed25519.mul (R.2 : Fin _).val (point _ Q)))⟩
/-- ECVRF-EDWARDS25519-SHA512-ELL2 with the nonce k, where the key and the message hash to Q. That hash is not computed, and Q is
given. The challenge is the first 16 bytes of the hash of
the suite 04, the byte 02, the five points and the byte 00. -/
def ecvrf (Q : Nat × Nat) (k : L) : Vrf L (L × L) Unit Bytes Nat where
  P := (1, 0)
  gen := .pure 0
  uK := [k]
  encQ _ _ := ⟨0, 0⟩
  point _ := (0, 1)
  encC y q Γ U V := (⟨2, 0x0402⟩ : Bytes) ++ edAt Q y ++ edAt Q q ++ edAt Q Γ ++ edAt Q U ++ edAt Q V ++ ⟨1, 0⟩
  chal h := res _ (swap 16 (h / 2 ^ 384))
/-- The scalar and the nonce that RFC 8032 and RFC 9381 derive from the secret key. -/
def edKey (sk : Nat) : L := res _ (Ed25519.secretScalar (vec 32 sk))
def edNonce (sk : Nat) (Q : Nat × Nat) : L := res _ (swap 64 (sha512 (⟨32, sha512 ⟨32, sk⟩ % 2 ^ 256⟩ ++ ⟨32, edEnc (point _ Q)⟩)))
/-- The 80 bytes of a proof. -/
def vrfBytes (Q : Nat × Nat) (o : (L × L) × L × L) : Nat :=
  (edAt Q o.1 ++ ⟨16, swap 16 (o.2.1 : Fin _).val⟩ ++ ⟨32, swap 32 (o.2.2 : Fin _).val⟩).val
/-- The proof with the point x Q and the scalars c and s of the bytes π. -/
def vrfProof (x : L) (π : Nat) : (L × L) × L × L := ((0, x), res _ (swap 16 (π / 2 ^ 256)), res _ (swap 32 π))

/-- The same, for the kernel. -/
def edAt' (Q : Nat × Nat) (R : L × L) : Bytes := ⟨32, edEnc (Standards.Rfc7748.edwards25519.add
  (edMulP (R.1 : Fin _).val Ed25519.B) (edMulP (R.2 : Fin _).val (point _ Q)))⟩
theorem edAt_eq : edAt = edAt' := by delta edAt; rw [ed_mul]; rfl
def edKey' (h : Vector Standards.Byte 64) : L :=
  let b := Standards.first 32 h.toList; let b := b.set 0 (b[0] &&& 0xF8); let b := b.set 31 (b[31] &&& 0x7F)
  res _ (Standards.natOfBytesLE (b.set 31 (b[31] ||| 0x40)).toList)
theorem edKey_eq (sk : Nat) : edKey sk = edKey' (vec 64 (sha512 ⟨32, sk⟩)) := by
  rw [sha512, digest, dif_pos (by rw [Sha.length_list]; show 32 < 2 ^ 125; decide), vec_nat (n := 64), edKey, Ed25519.secretScalar, edKey']
  simp only [Id.run_pure, Bytes.list]
theorem gives_one {HX HY α : Type} {H : HX → HY} {K : Type} (k : K) (f : K → Prog HX HY α) (b : α) :
    Gives H (.coin (unif [k]) f) b ↔ Gives H (f k) b := by
  simp only [Gives, Eqv, Prog.out, fn, Prog.run, E_map, E_bind, E_pure, E_one]
theorem gives_vf (H) (V : Vrf L (L × L) Unit Bytes Nat) (y Γ c s b) : Gives H (V.vf (Pt := Unit) (.key y) () (Γ, c, s)) b ↔
    let Q := V.point (H (V.encQ y ()))
    (c = V.chal (H (V.encC y Q Γ (commit V.P y c s) (commit Q Γ c s))) ↔ b = true) := by
  rw [Vrf.vf, gives_ask, gives_ask, gives_test]

/-- Secret key, public key, the point Q (computed from the key and the point in the proof), the proof, and the proof in draft 10
of the RFC, whose challenge left out the public key. -/
def vrfVectors : List (Nat × Nat × (Nat × Nat) × Nat × Nat) := [
  (0x9d61b19deffd5a60ba844af492ec2cc44449c5697b326919703bac031cae7f60,
    0xd75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a,
    (0x3afc03eb8a907c6770f3279358a81eb0e43fd971f8d1483e943aa6b182145c61,
      0x59bac1001201059f6bc200b1ea6995126f27a3e4240339642bc706b7bb6e06b8),
    0x7d9c633ffeee27349264cf5c667579fc583b4bda63ab71d001f89c10003ab46f14adf9a3cd8b8412d9038531e865c341cafa73589b023d14311c331a9ad15ff2fb37831e00f0acaa6d73bc9997b06501,
    0x7d9c633ffeee27349264cf5c667579fc583b4bda63ab71d001f89c10003ab46f25898f6bd7d4ed4c75f0282b0f7bb9d0e61b387b76db60b3cbf34bf09109ccb33fab742a8bddc0c8ba3caf5c0b75bb04),
  (0x4ccd089b28ff96da9db6c346ec114e0f5b8a319f35aba624da8cf6ed4fb8a6fb,
    0x3d4017c3e843895a92b70aa74d1b7ebc9c982ccf2ec4968cc0cd55f12af4660c,
    (0x4c3413164832694bf491dc7d3bd54022c1c185176482d05bd2652431bee5851e,
      0x578ec0589b6d35c9139bb376fd05d3263429cab119f8df04918a1586cb3cac76),
    0x47b327393ff2dd81336f8a2ef10339112401253b3c714eeda879f12c509072ef055b48372bb82efbdce8e10c8cb9a2f9d60e93908f93df1623ad78a86a028d6bc064dbfc75a6a57379ef855dc6733801,
    0x47b327393ff2dd81336f8a2ef10339112401253b3c714eeda879f12c509072ef9bf1a234f833f72d8fff36075fd9b836da28b5569e74caa418bae7ef521f2ddd35f5727d271ecc70b4a83c1fc8ebc40c),
  (0xc5aa8df43f9f837bedb7442f31dcb7b166d38535076f094b85ce3a2e0b4458f7,
    0xfc51cd8e6218a1a38da47ed00230f0580816ed13ba3303ac5deb911548908025,
    (0x3767343fd42e6bcebb83792ed430b7fd86f63a421bf19651ea8f66dc76c0456d,
      0x519e184e7a946a389a8758e04443966c8ca056f6614a09987edb32cab5a8d213),
    0x926e895d308f5e328e7aa159c06eddbe56d06846abf5d98c2512235eaa57fdce35b46edfc655bc828d44ad09d1150f31374e7ef73027e14760d42e77341fe05467bb286cc2c9d7fde29120a0b2320d04,
    0x926e895d308f5e328e7aa159c06eddbe56d06846abf5d98c2512235eaa57fdce6187befa109606682503b3a1424f0f729ca0418099fbd86a48093e6a8de26307b8d93e02da927e6dd5b73c8f119aee0f)]
/-- **RFC 9381, the three examples of this suite.** The point Q enters as a pair of numbers. The prover gives the published proof under the published
key, and the verifier accepts it. The verifier refuses the proof of the earlier draft. -/
theorem rfc9381_ell2 : ∀ v ∈ vrfVectors,
    let x := edKey v.1; let Q := v.2.2.1; let V := ecvrf Q (edNonce v.1 Q)
    (edAt Q (x, 0)).val = v.2.1 ∧ vrfBytes Q (vrfProof x v.2.2.2.1) = v.2.2.2.1 ∧ vrfBytes Q (vrfProof x v.2.2.2.2) = v.2.2.2.2 ∧
      Gives sha512 ((V.alg (Pt := Unit)).eval x ()) (vrfProof x v.2.2.2.1) ∧
      Gives sha512 (V.vf (Pt := Unit) (.key (x, 0)) () (vrfProof x v.2.2.2.1)) true ∧
      Gives sha512 (V.vf (Pt := Unit) (.key (x, 0)) () (vrfProof x v.2.2.2.2)) false := by
  simp only [vrfProof, gives_vf, Vrf.alg, gives_ask, show ∀ Q k, (ecvrf Q k).uK = [k] from fun _ _ => rfl, gives_one, gives_ret]
  simp only [vrfBytes, ecvrf, edNonce, edAt_eq, edKey_eq, sha512_eq]; decide +kernel

end Frm.Vec
