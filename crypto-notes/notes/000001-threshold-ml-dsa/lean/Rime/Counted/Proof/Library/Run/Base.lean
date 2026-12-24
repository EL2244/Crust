import Common.Laws
noncomputable section
namespace Rime.Counted.Library
open Classical Function Common
variable {Q₀ Q : Type} {R : Q → Type} {α β γ δ ε : Type}

section
variable {Q : Type} {R : Q → Type}
theorem bind_ret' (p : Prog Q R α) : p.bind Prog.ret = p := by
  induction p with
  | ret a => rfl
  | draw l k ih => simp only [Prog.bind, ih]
  | ask x k ih => simp only [Prog.bind, ih]
theorem bind_assoc' (p : Prog Q R α) (f : α → Prog Q R β) (g : β → Prog Q R γ) :
    (p.bind f).bind g = p.bind fun a => (f a).bind g := by
  induction p with
  | ret a => rfl
  | draw l k ih => simp only [Prog.bind, ih]
  | ask x k ih => simp only [Prog.bind, ih]
end

end Rime.Counted.Library
