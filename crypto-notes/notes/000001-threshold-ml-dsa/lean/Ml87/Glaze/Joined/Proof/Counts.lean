import Ml87.Glaze.Joined.Proof.Tools
-- Lemmas of `Common/Tools/Prog` and `Common/Hops` that the copies in `Ml87/Glaze/Common` leave out.
/-! # Draws and counts -/
namespace Common
variable {Q α γ : Type} {R : Q → Type} {c : Q → Bool}
theorem Prog.draw_eq (p : PMF γ) (k : γ → Prog Q R α) : Prog.draw p k = sample p >>= k := rfl
theorem Hop.calls_one (x : Q) : Law.Calls c (call x : Prog Q R (R x)) 1 := Hop.calls_call x (Bool.toNat_le _)
end Common
