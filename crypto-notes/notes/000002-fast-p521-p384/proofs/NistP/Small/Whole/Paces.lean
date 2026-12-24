import NistP.Small.Check.Shim
/-! # PACE depends on the low bits of cpu only -/
namespace NistP.Small.Text

/-- PACE where function a may call a routine: in its first runs (Check/Any compares them), and after verify_prepared as in verify (behind[23] there) -/
def routing (D : Dump) (cpu a : Nat) : List Nat := paces D cpu (if a = 4 then 3 else a)

theorem paces_low {D : Dump} {q : Nat → List Nat → Prop} [∀ a l, Decidable (q a l)]
    (h : (List.range 16384).all fun cpu => (List.range 5).all fun a => q a (routing D cpu a)) (cpu : Nat) :
    ∀ a < 5, q a (routing D cpu a) := fun a ha => by
  have := List.all_eq_true.1 (List.all_eq_true.1 h (cpu % 16384) (List.mem_range.2 (Nat.mod_lt _ (by decide)))) a (List.mem_range.2 ha)
  have e : Prep.paceOf (cpu % 16384) = Prep.paceOf cpu := by unfold Prep.paceOf; omega
  simpa only [routing, paces, e, decide_eq_true_eq, show cpu % 16384 / 8192 % 2 = cpu / 8192 % 2 by omega, show cpu % 16384 / 1024 % 2 = cpu / 1024 % 2 by omega,
    show cpu % 16384 / 32 % 2 = cpu / 32 % 2 by omega, show cpu % 16384 % 2 = cpu % 2 by omega] using this

end NistP.Small.Text
