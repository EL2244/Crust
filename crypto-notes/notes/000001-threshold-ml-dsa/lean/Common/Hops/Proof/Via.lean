import Quantum.Proof.BuiltTools
import Quantum.Proof.BuiltTableTop
/-! # Programs that make marked calls alone -/
noncomputable section
namespace Quantum
open Classical Common
variable {G G' α β τ : Type} {RG : G → Type} {RG' : G' → Type}
/-- The program makes calls that b marks alone, with no draw. -/
def Just (b : G → Bool) : Prog G RG α → Prop
  | .ret _ => True | .draw .. => False | .ask x k => b x ∧ ∀ r, Just b (k r)
theorem Just.call {b : G → Bool} {x : G} (h : b x) : Just b (call x : Prog G RG _) := ⟨h, fun _ => trivial⟩
theorem Just.bind {b : G → Bool} {p : Prog G RG α} {f : α → Prog G RG β} (h : Just b p) (h' : ∀ a, Just b (f a)) : Just b (p >>= f) := by
  induction p with
  | ret a => exact h' a
  | draw l k ih => exact h
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Just.map {b : G → Bool} {p : Prog G RG α} (f : α → β) (h : Just b p) : Just b (f <$> p) := h.bind fun _ => trivial
theorem Just.via {b : G → Bool} {b' : G' → Bool} {r : (x : G) → Prog G' RG' (RG x)} (hr : ∀ x, b x → Just b' (r x))
    {p : Prog G RG α} (h : Just b p) : Just b' (p.via r) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact h
  | ask x k ih => exact (hr x h.1).bind fun y => ih y (h.2 y)
theorem Just.serve {b : G → Bool} {g : (x : G) → τ → Prog G' RG' (RG x × τ)} {r : (x : G) → Prog G' RG' (RG x)} {t : τ}
    (e : ∀ x, b x → g x t = (·, t) <$> r x) {p : Prog G RG α} (h : Just b p) : p.serve g t = (·, t) <$> p.via r := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact h.elim
  | ask x k ih =>
    show (g x t).bind _ = _ <$> ((r x) >>= _)
    rw [e x h.1, _root_.map_bind]
    exact (Law.map_bind ..).trans (congrArg (Prog.bind (r x)) (funext fun y => ih y (h.2 y)))
theorem Just.via_congr {b : G → Bool} {r r' : (x : G) → Prog G' RG' (RG x)} (e : ∀ x, b x → r x = r' x) {p : Prog G RG α}
    (h : Just b p) : p.via r = p.via r' := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact h.elim
  | ask x k ih => exact congrArg₂ Prog.bind (e x h.1) (funext fun y => ih y (h.2 y))
theorem plain_via {m : G → Bool} {m' : G' → Bool} {r : (x : G) → Prog G' RG' (RG x)} {b : G → Bool} {j k : ℕ}
    (hr : ∀ x, b x → Law.Plain m' (r x) j) {p : Prog G RG α} (h : Just b p) (u : Law.Plain m p k) : Law.Plain m' (p.via r) (k * j) := by
  induction p generalizing k with
  | ret a => trivial
  | draw l f ih => exact h.elim
  | ask x f ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero u.2.1.ne'
    exact ((hr x h.1).bind fun y => ih y (h.2 y) (u.2.2 y)).mono (by simp [Nat.succ_mul, Nat.add_comm])
end Quantum
