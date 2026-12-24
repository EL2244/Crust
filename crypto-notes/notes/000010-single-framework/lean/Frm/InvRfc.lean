import Frm.InvVec
import Standards.Rfc6979
namespace Frm.Vec
open Skel Skel.Dist Lean.Grind Arith Frm.Inv Standards Standards.Sp800186 Standards.Rfc6979

theorem res_val {n : Nat} [NeZero n] (k : Range n) : (res n k : Fin n).val = k.val := Nat.mod_eq_of_lt (by have := k.2; omega)
theorem pair_of {n : Nat} [FermatPrime n] {conv : Zp n → Zp n} {R : Range n → GF n} (x k : Range n) (h1 : Bits) (r : conv (res n k) = R k) :
    Eqv ((((ecdsa [res n k] 1 conv id id).alg (Pt := Unit)).eval (res n x) ()).out (const Unit (res n (bits2int n h1))))
      (.pure (pair R x h1 k)) := by
  have hk : res n k ≠ 0 := fun e => by have : k.val = 0 := (res_val k).symm.trans (congrArg Fin.val e); have := k.2; omega
  have r : conv (res n k * 1) = R k := by rwa [Semiring.mul_one]
  have d (a b : Zp n) : @HDiv.hDiv (GF n) (GF n) (GF n) _ a b = a * b⁻¹ :=
    congrArg (a * ·) (GF.ext ((GF.val_pow _ _).trans (Fp.val_pow _ _).symm))
  have c : ∀ k h r x : Zp n, k⁻¹ * (h + r * x) = (h + x * r) * k⁻¹ := by grind
  refine fun F => (ecdsa_one 1 conv _ _ hk F).trans (congrArg (fun o => (Dist.pure o).E F) (Prod.ext r ?_))
  exact (congrArg (fun r => (res n k)⁻¹ * (_ + r * res n x)) r).trans ((c _ _ _ _).trans (d _ _).symm)
/-- **The signer and RFC 6979, 2.4.** On P-256, for each key x, nonce k and hash value h1, it gives the pair (r, s). -/
theorem rfc6979_pair (x k : Range P256.n) (h1 : Bits) :
    Eqv ((((ecdsa [res P256.n k] 1 abs256 id id).alg (Pt := Unit)).eval (res P256.n x) ()).out
      (const Unit (res P256.n (bits2int P256.n h1)))) (.pure (pair (ECDSA.prime P256.weierstrass P256.n P256.G).r x h1 k)) :=
  pair_of x k h1 (by
    rw [abs256, ECDSA.r, res_val, show P256.mul k.val (some P256.G) = (ECDSA.prime P256.weierstrass P256.n P256.G).mul k.val from rfl]
    cases (ECDSA.prime P256.weierstrass P256.n P256.G).mul k.val <;> rfl)

/-- The signer that draws again keeps the nonces that RFC 6979 keeps, with erratum 3812. -/
theorem rfc6979_suitable (x k : Range P256.n) (h1 : Bits) :
    res P256.n k ∈ good (univ (Zp P256.n)) 1 abs256 (res P256.n x) (res P256.n (bits2int P256.n h1)) ↔
      suitable (ECDSA.prime P256.weierstrass P256.n P256.G).r x h1 k = true := by
  have hk : res P256.n k ≠ 0 := fun e => by have : k.val = 0 := (res_val k).symm.trans (congrArg Fin.val e); have := k.2; omega
  have e := fun F => (ecdsa_one 1 abs256 (res P256.n x) (res P256.n (bits2int P256.n h1)) hk F).symm.trans (rfc6979_pair x k h1 F)
  have inj {α : Type} {a b : α} (h : ∀ F, (Dist.pure a).E F = (Dist.pure b).E F) : a = b := Classical.byContradiction fun c => by
    have := h fun o => open Classical in if o = b then 1 else 0
    rw [E_pure, E_pure, if_neg c, if_pos rfl] at this; cases this
  have e := inj e
  simp only [good, nz, List.mem_filter, mem_univ, hk, suitable, ← e, decide_eq_true_eq, ne_eq, not_false_iff, true_and]
  exact Iff.rfl

theorem derive_eq (H : Vector Byte 32) : Sec1.deriveInteger P256 H = natOfBytesBE H.toList := by
  have o : ∀ x : Fin 256, Sec1.octet (fun j => (BitVec.ofFin x : Byte).getMsbD j) = .ofFin x := by decide +kernel
  have (n) (B : Vector Bool n) (e : n = 256) (h : ∀ i (h : i < 256), B[i] = H[i / 8].getMsbD (i % 8)) :
      (Sec1.bitsToOctets B).toList = H.toList := by
    subst e
    refine congrArg Vector.toList (Vector.ext fun i hi => ?_ : Sec1.bitsToOctets B = H)
    have hi : i < 32 := hi
    rw [Sec1.bitsToOctets, Vector.getElem_ofFn]
    refine (congrArg _ (funext fun j => ?_)).trans (o H[i].toFin)
    have c : Standards.ceilDiv 256 8 = 32 := rfl
    have g : ∀ t (_ : t = 8 * i + j.val) p, B[t]'p = H[i].getMsbD j := fun t e p => by
      have := j.2
      rw [h t p]; simp only [show t / 8 = i by omega, show t % 8 = j.val by omega]
    dsimp only; split
    · exact g _ (by omega) _
    · rw [dif_neg (by omega)]; exact g _ (by omega) _
  rw [Sec1.deriveInteger, dif_pos (by decide +kernel)]
  exact congrArg _ (this _ _ Vector.length_toList fun i hi => by
    simp [Sec1.octetsToBits, first, BitVec.getMsbD, Nat.mod_lt, BitVec.getLsbD_eq_getElem (show 7 - i % 8 < 8 by omega)])
theorem ok_pair {K : Type} [Field K] (conv : K × K → K) (h r s : K) :
    EcdsaOk (1, 0) conv (0, 1) h (r, s) ↔ r ≠ 0 ∧ s ≠ 0 ∧ conv (h * s⁻¹, r * s⁻¹) = r := by
  show ((0, 1) : K × K) ≠ (0, 0) ∧ r ≠ 0 ∧ s ≠ 0 ∧ (h * s⁻¹ * 1 + r * s⁻¹ * 0, h * s⁻¹ * 0 + r * s⁻¹ * 1) ≠ (0, 0) ∧
    conv (h * s⁻¹ * 1 + r * s⁻¹ * 0, h * s⁻¹ * 0 + r * s⁻¹ * 1) = r ↔ _
  rw [show h * s⁻¹ * 1 + r * s⁻¹ * 0 = h * s⁻¹ by grind, show h * s⁻¹ * 0 + r * s⁻¹ * 1 = r * s⁻¹ by grind]
  have := Field.zero_ne_one (α := K)
  grind
theorem verify_iff {K : Fq} (D : Domain K) [FermatPrime D.n] (H : Hash) (M l) (R : Nat → Nat → Point K) (r s : Nat) :
    Sec1.verifyWith D H M r s R = true ↔ (r < D.n ∧ s < D.n) ∧ EcdsaOk (1, 0)
      (fun U : Zp D.n × Zp D.n => res D.n (((R (U.1 : Fin _).val (U.2 : Fin _).val).val.map (·.1)).getD 0)) (0, 1)
      (res D.n (Sec1.deriveInteger D (H M l))) (res D.n r, res D.n s) := by
  have md (x : Nat) : ((x : Int) mod D.n) = res D.n x := Fin.ext (by show ((x : Int) % (D.n : Nat)).toNat = x % _; omega)
  have iv (a : Zp D.n) : @Inv.inv (GF D.n) _ a = a⁻¹ := GF.ext ((GF.val_pow _ _).trans (Fp.val_pow _ _).symm)
  have v {x y : Nat} (h : y < D.n) : res D.n x = res D.n y ↔ x % D.n = y := Fin.ext_iff.trans (by
    show x % _ = y % _ ↔ _; rw [Nat.mod_eq_of_lt h])
  have z {x : Nat} (h : x < D.n) : res D.n x = 0 ↔ x = 0 := Fin.ext_iff.trans (by show x % _ = 0 ↔ _; rw [Nat.mod_eq_of_lt h])
  simp only [Sec1.verifyWith, Sec1.hash, dif_pos l, md, iv, Id.run, ok_pair]
  split
  · exact ⟨nofun, fun ⟨⟨a, b⟩, c, d, _⟩ => by have := mt (z a).2 c; have := mt (z b).2 d; omega⟩
  · have a : r < D.n := by omega
    have b : s < D.n := by omega
    have c : res D.n r ≠ 0 := mt (z a).1 (by omega)
    have d : res D.n s ≠ 0 := mt (z b).1 (by omega)
    simp only [a, b, c, d, ne_eq, not_false_iff, true_and, v a]
    split
    · rename_i x; erw [x]; simp [Point.val, Sec1.elementToInteger, Pure.pure]; exact decide_eq_true_iff.trans (by omega)
    · rename_i x
      have : R _ _ = none := Option.eq_none_iff_forall_ne_some.2 fun p => x p.1 p.2
      erw [this]; simp [Point.val, Pure.pure]; omega
/-- **The verifier on bytes answers as SEC 1, 4.1.4**, on P-256 with SHA-256, for each key, each message that is not too long and
each σ. -/
theorem sec1_verify (Q : Nat × Nat) (m : Vec.Bytes) (hm : m.len < 2 ^ 61) (σ : Nat) :
    Gives sha256 (ecdsaBytes Q m σ)
      (Sec1.verify P256 Fips180.SHA256.bytes (some (point _ Q)) m.list (σ / 2 ^ 256 : Nat) (σ % 2 ^ 256 : Nat)) := by
  have l : m.list.length < Fips180.SHA256.bytes.max := Sha.length_list m ▸ hm
  have := verify_iff P256 _ _ l (fun a b => P256.add (P256.mul a (some P256.G)) (P256.mul b (some (point _ Q)))) (σ / 2 ^ 256) (σ % 2 ^ 256)
  rw [derive_eq] at this
  unfold ecdsaBytes; split
  · rw [ecdsaVf, gives_ask, gives_test, sha256, id, digest, dif_pos l]; exact ⟨fun h => this.2 ⟨‹_›, h⟩, fun h => (this.1 h).2⟩
  · exact gives_ret.2 (Bool.eq_false_iff.2 fun h => absurd (this.1 h).1 ‹_›).symm

end Frm.Vec
