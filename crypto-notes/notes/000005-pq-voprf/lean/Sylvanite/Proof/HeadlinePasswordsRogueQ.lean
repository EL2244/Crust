import Sylvanite.Spec.Suite
import Sylvanite.Proof.HeadlinePasswordsCode
import Sylvanite.Spec.Forms.PasswordsNoted
import Sylvanite.Proof.Math.Passwords.LeakInst
import Sylvanite.Spec.Traced.PwMarked.Defs
import Sylvanite.Proof.Leak.MarksAll
import Sylvanite.Proof.Leak.MarksTokens
import Sylvanite.Proof.Impl.Tokens.MachineDir
import Sylvanite.Proof.Leak.PasswordsLimit
import Sylvanite.Proof.Math.Passwords.InstFree
/-! Steps towards the claims of Challenge/Hardening.lean, which states their limits. -/
namespace Sylvanite.Headline
open Final Final.Uc Suites Pw Pw.Harden Impl Impl.Pw Quantum Nizk sylvanite_core ENNReal
set_option maxRecDepth 8000

private theorem price_le (q) : mixedCost q ≤ callPrice (2 ^ 47) q := by
  cases q <;> simp only [mixedCost, callPrice] <;> norm_num

theorem pw_q_rogue_free {Leak : Type} (f : ℕ → Leak) (hard : Stretch → Final.Bytes → Final.Bytes → Final.Bytes)
    (shape : Final.Bytes → Option Pw.Shape) (M : Reg Final.Bytes) (s : SuiteId) (ht : s.tagged) : let w := rogueWork 57 (2 ^ 47)
    (let o : Oprf _ Leak := qfreeOprf M s.plain false
    Oblivious (s.D.played f hard) shape o w (fun _ => qromErr 0) ∧ Unveiled (s.D.played f hard) shape o w (qromErr 0)) ∧
    (s.verifiable → Undeniable (M := Qrom M) (s.D.played f hard) shape (qfreeOprf M s.plain true)) := by
  have a := rogue_free s.std f hard shape (s.uc_lite_foreign_costs M) price_le (s.foreignLite ht M (v := false) nofun)
  exact ⟨⟨a.1, a.2.1⟩, fun hv =>
    (rogue_free s.std f hard shape (s.uc_lite_foreign_costs M) price_le (s.foreignLite ht M (v := true) fun _ => hv)).2.2 rfl⟩

end Sylvanite.Headline
