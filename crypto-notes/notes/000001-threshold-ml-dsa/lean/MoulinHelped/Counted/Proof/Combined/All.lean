import MoulinHelped.Counted.Proof.Combined.Rows
import MoulinHelped.Counted.Proof.Combined.Top
set_option exponentiation.threshold 400
namespace MoulinHelped.Counted.Combined.Numbers

theorem parts : Kem c ∧ Key c ∧ Sis c :=
  parts_at (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem claims : Claims := ⟨claims_of c parts.1 parts.2.1 parts.2.2, rows⟩
end MoulinHelped.Counted.Combined.Numbers
