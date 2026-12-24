import Rust.Proof.Math.Defs

/-! The lemmas of the Verus module frodo::math::encrypt. -/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

theorem lemma_encaps (p : Params) (pk u salt : Seq u8) :
    (
    let t1 : Seq u8 × Seq u8 := cut (derive p (shake p pk p.len_sec) u salt) (p.len_se / 8)
    let seed_se : Seq u8 := t1.1
    let k : Seq u8 := t1.2
    let t4 : Seq (Seq Int) × Seq (Seq Int) := encrypt p pk u seed_se
    let b1 : Seq (Seq Int) := t4.1
    let c : Seq (Seq Int) := t4.2
    let ct : Seq u8 := Seq.add (Seq.add (pack p b1 p.n_hat p.n) (pack p c p.n_hat p.n_hat)) salt
    encaps p pk u salt = (ct, shake p (Seq.add ct k) p.len_sec)) := by
  grind [vd, encaps, encrypt]

theorem lemma_decaps (p : Params) (c s pk st pkh : Seq u8)
    (h1 : Seq.len c = ct_len p)
    (h2 : Seq.len s = p.len_sec / 8)
    (h3 : Seq.len pk = pk_len p)
    (h4 : Seq.len st = 2 * p.n_hat * p.n) :
    (
    let t1 : Seq u8 × Seq u8 := cut c (packed_len p)
    let c1 : Seq u8 := t1.1
    let rest : Seq u8 := t1.2
    let t2 : Seq u8 × Seq u8 := cut rest (c2_len p)
    let c2 : Seq u8 := t2.1
    let salt : Seq u8 := t2.2
    let b1 : Seq (Seq Int) := unpack p c1 p.n_hat p.n
    let big_c : Seq (Seq Int) := unpack p c2 p.n_hat p.n_hat
    let u1 : Seq u8 := decrypt p (st_from_bytes p st) b1 big_c
    let t3 : Seq u8 × Seq u8 := cut (derive p pkh u1 salt) (p.len_se / 8)
    let seed_se1 : Seq u8 := t3.1
    let k1 : Seq u8 := t3.2
    let again : Seq (Seq Int) × Seq (Seq Int) := encrypt p pk u1 seed_se1
    let k_hat : Seq u8 := if b1 = again.1 ∧ big_c = again.2 then k1 else s
    decaps p c (Seq.add (Seq.add (Seq.add s pk) st) pkh) = shake p (Seq.add c k_hat) p.len_sec) := by
  let sk : Seq u8 := Seq.add (Seq.add (Seq.add s pk) st) pkh
  let t4 : Seq u8 × Seq u8 := cut c (packed_len p)
  let c1 : Seq u8 := t4.1
  let rest : Seq u8 := t4.2
  let t5 : Seq u8 × Seq u8 := cut rest (c2_len p)
  let c2 : Seq u8 := t5.1
  let salt : Seq u8 := t5.2
  have h5 : Seq.add (Seq.add c1 c2) salt = c := by (apply Seq.ext <;> grind (splits := 30) (ematch := 10) (gen := 12) [vd, vr, decaps, encrypt, decrypt])
  let t6 : Seq u8 × Seq u8 := cut sk (p.len_sec / 8)
  let s0 : Seq u8 := t6.1
  let r0 : Seq u8 := t6.2
  let t7 : Seq u8 × Seq u8 := cut r0 (p.len_a / 8)
  let a0 : Seq u8 := t7.1
  let r1 : Seq u8 := t7.2
  let t8 : Seq u8 × Seq u8 := cut r1 (packed_len p)
  let b0 : Seq u8 := t8.1
  let r2 : Seq u8 := t8.2
  let t9 : Seq u8 × Seq u8 := cut r2 (2 * p.n_hat * p.n)
  let t0 : Seq u8 := t9.1
  let h0 : Seq u8 := t9.2
  have h6 : s0 = s := by (apply Seq.ext <;> grind [vd, decaps, encrypt, decrypt])
  have h7 : a0 = (cut pk (p.len_a / 8)).1 := by (apply Seq.ext <;> grind [vd, decaps, encrypt, decrypt])
  have h8 : b0 = (cut pk (p.len_a / 8)).2 := by (apply Seq.ext <;> grind [vd, decaps, encrypt, decrypt])
  have h9 : t0 = st := by (apply Seq.ext <;> grind (splits := 30) (ematch := 10) (gen := 12) [vd, vr, decaps, encrypt, decrypt])
  have h10 : h0 = pkh := by (apply Seq.ext <;> grind [vd, decaps, encrypt, decrypt])
  grind [vd, decaps, encrypt, decrypt]

end FrodoAsm.Verus.Kem
