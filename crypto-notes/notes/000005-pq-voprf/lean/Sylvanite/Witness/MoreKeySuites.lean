import Sylvanite.Spec.Suite
import Sylvanite.Witness.Par
import Meta.Num
import Sylvanite.Witness.MoreKey
import Sylvanite.Witness.ClientSuites
import Sylvanite.Witness.LiveSuites
/-! Each weakened client loses the key game with probability at least `1 - 2 ^ -70`. -/
open ENNReal
namespace Sylvanite.Suites
open Witness Final
set_option maxRecDepth 8000

theorem KeyClauses.mono {P : Params} {C : Consts P} {N} {T : Setting C N} {p p'}
    (h : KeyClauses T p) (e : p' ≤ p) : KeyClauses T p' :=
  have m := fun {S g} (h : KeyLost S g p) => (h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, e.trans h.2.2.2⟩ :
    KeyLost S g p')
  ⟨m h.proof, fun κ g => m (h.id κ g), fun g => m (h.short g), fun g => m (h.pin g)⟩

set_option exponentiation.threshold 500 in
theorem keyErr_le {a b c : ℕ} (ha : 80 ≤ a) (hb : 76 ≤ b) (hc : 100 ≤ c) :
    2 * (1 / 2 ^ a + 1 / 2 ^ b + (0 + 128 : ℕ) * (2 ^ c)⁻¹ + (2 ^ 42 : ℕ) ^ 2 / 2 ^ num(digestBits - 6) + 1 / 2 ^ 231)
      + 1 / 2 ^ num(digestBits - 23) ≤ (1 / 2 ^ 70 : ℝ≥0∞) := by
  calc _ ≤ 2 * (1 / 2 ^ 80 + 1 / 2 ^ 76 + (0 + 128 : ℕ) * (2 ^ 100)⁻¹ + (2 ^ 42 : ℕ) ^ 2 / 2 ^ num(digestBits - 6)
        + 1 / 2 ^ 231) + (1 / 2 ^ num(digestBits - 23) : ℝ≥0∞) := by gcongr <;> norm_num
    _ ≤ _ := by
      rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
      simp (disch := finiteness) only [ENNReal.toReal_add, ENNReal.toReal_mul, ENNReal.toReal_div,
        ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat,
        ENNReal.toReal_one]
      norm_num

/-- log2 of about q / 2. -/
@[reducible] protected def _root_.Sylvanite.SuiteId.half : SuiteId → ℕ
  | .P192T => num(half_P192T) | .V192 => num(half_V192) | .V192T => num(half_V192T) | .B192 => num(half_B192)

protected theorem _root_.Sylvanite.SuiteId.noWitness (s : SuiteId) (A) : ¬ ∃ w : s.P.PkWit,
    w.Encrypts ⟨badKey s.P s.col fun _ => 2 ^ s.half, A⟩ ∧ s.priv.Good w := by
  cases s <;> [have t : Neg.nsq P192T.t = _ := nsq_t256; have t : Neg.nsq V192.t = _ := nsq_t64;
    have t : Neg.nsq V192T.t = _ := nsq_t64; have t : Neg.nsq B192.t = _ := nsq_t64] <;>
  [refine badKey_noWitness _ (a := num(rootV_P192T)) (b := num(rootK_P192T)) (t ▸ ?_) ?_ ?_ ?_ A;
    refine badKey_noWitness _ (a := num(rootV_V192)) (b := num(rootK_V192)) (t ▸ ?_) ?_ ?_ ?_ A;
    refine badKey_noWitness _ (a := num(rootV_V192T)) (b := num(rootK_V192T)) (t ▸ ?_) ?_ ?_ ?_ A;
    refine badKey_noWitness _ (a := num(rootV_B192)) (b := num(rootK_B192)) (t ▸ ?_) ?_ ?_ ?_ A] <;>
  decide +kernel

protected theorem _root_.Sylvanite.SuiteId.keyClauses (s : SuiteId) : KeyClauses s.setting (1 - 1 / 2 ^ 70) :=
  KeyClauses.mono (keyClauses s.lens (by cases s <;> rfl) s.small_clientsuites.card s.costs.keyGen s.noWitness
    (s.once (t := []) (xs := List.replicate s.P.nMain []) ⟨by decide, fun _ => rfl, by simp, by simp⟩))
    (tsub_le_tsub_left (keyErr_le (by cases s <;> decide) (by cases s <;> decide) (by cases s <;> decide)) _)

end Sylvanite.Suites
