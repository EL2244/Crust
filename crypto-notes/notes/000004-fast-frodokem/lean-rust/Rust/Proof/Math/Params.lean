import Rust.Proof.Math.Division

/-! The lemmas of the Verus module frodo::math::params. -/

set_option linter.unusedVariables false
set_option maxHeartbeats 1000000

namespace FrodoAsm.Verus.Kem

variable [Unspecified]

theorem lemma_params (set : ParamSet) :
    q (params set) = column set.level 32768 65536 65536 ∧
    pow2 (params set).b = column set.level 4 8 16 ∧
    packed_len (params set) = column set.level 9600 15616 21504 ∧
    c2_len (params set) = column set.level 120 128 128 ∧
    pk_len (params set) = column set.level 9616 15632 21520 ∧
    sk_len (params set) = column set.level 19888 31296 43088 ∧
    ct_len (params set) = (if set.ephemeral = true then column set.level 9720 15744 21632 else column set.level 9752 15792 21696 : Nat) := by
  have h1 := pow2_values
  match h2 : set.level with
  | .N640 =>
    have h3 : (15 : Nat) * 640 * 8 / 8 = 9600 ∧ (15 : Nat) * 8 * 8 / 8 = 120 ∧ (2 : Nat) * 8 * 640 = 10240 := by decide
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · grind [vd]
    · grind [vd]
    · grind [vd]
    · grind [vd]
    · grind [vd]
    · grind [vd]
    · grind [vd]
  | .N976 =>
    have h4 : (16 : Nat) * 976 * 8 / 8 = 15616 ∧ (16 : Nat) * 8 * 8 / 8 = 128 ∧ (2 : Nat) * 8 * 976 = 15616 := by decide
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · grind [vd]
    · grind [vd]
    · grind [vd]
    · grind [vd]
    · grind [vd]
    · grind [vd]
    · grind [vd]
  | .N1344 =>
    have h5 : (16 : Nat) * 1344 * 8 / 8 = 21504 ∧ (16 : Nat) * 8 * 8 / 8 = 128 ∧ (2 : Nat) * 8 * 1344 = 21504 := by decide
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · grind [vd]
    · grind [vd]
    · grind [vd]
    · grind [vd]
    · grind [vd]
    · grind [vd]
    · grind [vd]

theorem lemma_sizes (set : ParamSet) :
    (
    let p : Params := params set
    8 * packed_len p = p.log_q * (8 * p.n) ∧ 8 * packed_len p = p.log_q * (p.n * 8) ∧ 8 * packed_len p = p.log_q * p.n * 8 ∧ 8 * c2_len p = p.log_q * ((8 : Nat) * 8) ∧ p.n * 8 = 8 * p.n ∧ 2 * p.n_hat * p.n = 16 * p.n ∧ p.n % 16 = 0 ∧ mod (ct_len p : Int) (rate set : Int) + ((p.len_sec / 8 : Nat) : Int) < (rate set : Int) ∧ mod (pk_len p : Int) (rate set : Int) < (rate set : Int)) := by
  have h1 := lemma_params set
  match h2 : set.level with
  | .N640 =>
    have h3 : 15 * ((8 : Nat) * 640) = 76800 ∧ 15 * ((640 : Nat) * 8) = 76800 ∧ (15 : Nat) * 640 * 8 = 76800 ∧ 15 * ((8 : Nat) * 8) = 960 ∧ (2 : Nat) * 8 * 640 = (16 : Nat) * 640 ∧ (9720 : Int) % 168 = 144 ∧ (9752 : Int) % 168 = 8 ∧ (9616 : Int) % 168 = 40 := by decide
    grind [vd]
  | .N976 =>
    have h4 : 16 * ((8 : Nat) * 976) = 124928 ∧ 16 * ((976 : Nat) * 8) = 124928 ∧ (16 : Nat) * 976 * 8 = 124928 ∧ 16 * ((8 : Nat) * 8) = 1024 ∧ (2 : Nat) * 8 * 976 = (16 : Nat) * 976 ∧ (15744 : Int) % 136 = 104 ∧ (15792 : Int) % 136 = 16 ∧ (15632 : Int) % 136 = 128 := by decide
    grind [vd]
  | .N1344 =>
    have h5 : 16 * ((8 : Nat) * 1344) = 172032 ∧ 16 * ((1344 : Nat) * 8) = 172032 ∧ (16 : Nat) * 1344 * 8 = 172032 ∧ 16 * ((8 : Nat) * 8) = 1024 ∧ (2 : Nat) * 8 * 1344 = (16 : Nat) * 1344 ∧ (21632 : Int) % 136 = 8 ∧ (21696 : Int) % 136 = 72 ∧ (21520 : Int) % 136 = 32 := by decide
    grind [vd]

end FrodoAsm.Verus.Kem
