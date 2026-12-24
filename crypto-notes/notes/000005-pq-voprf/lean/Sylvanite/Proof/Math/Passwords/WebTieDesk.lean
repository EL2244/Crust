import Sylvanite.Proof.Math.Passwords.WebTieRel
/-! Steps that use the ledger only. -/
namespace Sylvanite.Pw.Web
open Final Harden

variable {α β : Type}

/-- `p` makes no call and ignores the records. -/
def Desky (p : ∀ {K St SK}, Act K St SK α) : Prop := ∃ f : Desk → Except Why α × Desk,
  (∀ K St SK d, (p (K := K) (St := St) (SK := SK)).run d = pure (f d)) ∧
    ∀ d r, f { d with records := r } = ((f d).1, { (f d).2 with records := r })

namespace Desky
theorem read : Desky read := ⟨_, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
theorem write (x) : Desky (write x) := ⟨_, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
theorem charged (x) : Desky (charged x) := ⟨_, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
theorem pure (a : α) : Desky (pure a) := ⟨fun d => (.ok a, d), fun _ _ _ _ => rfl, fun _ _ => rfl⟩
theorem fail (e) : Desky (α := α) (Web.fail e) := ⟨fun d => (.error (some e), d), fun _ _ _ _ => rfl, fun _ _ => rfl⟩
theorem bind {p : ∀ {K St SK}, Act K St SK α} {k : α → ∀ {K St SK}, Act K St SK β} (x : Desky @p) (y : ∀ a, Desky (@k a)) :
    Desky (p >>= fun a => k a) := by
  obtain ⟨f, e, l⟩ := x
  choose g e' l' using y
  refine ⟨fun d => match f d with | (.ok a, d) => g a d | (.error w, d) => (.error w, d), fun K St SK d => ?_, fun d r => ?_⟩
  · show (p.run d >>= _) = _
    rw [e]; dsimp only
    rcases f d with ⟨_ | a, d⟩
    exacts [rfl, e' a ..]
  · dsimp only; rw [l]
    rcases f d with ⟨_ | a, d⟩
    exacts [rfl, l' a ..]
theorem every {k : ℕ → ∀ {K St SK}, Act K St SK β} (y : ∀ a, Desky (@k a)) : Desky (get >>= fun g => k g.rate.every) := by
  choose g e l using y
  exact ⟨fun d => g d.rate.every d, fun _ _ _ d => e _ _ _ _ d, fun d r => l ..⟩
theorem ready : Desky ready := bind read fun _ => bind (charged _) fun r => bind (write _) fun _ => by
  cases r; exacts [fail _, pure _]
theorem back : Desky (do Web.write ((← Web.read) - (← get).rate.every)) := bind read fun _ => every fun _ => write _
end Desky

end Sylvanite.Pw.Web
