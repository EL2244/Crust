import Sylvanite.Proof.Defs.Ind.HolderClaims
import Sylvanite.Proof.Math.Ind.HolderTie
import Sylvanite.Proof.Math.Ind.HolderStops
import Sylvanite.Proof.Math.Ind.Compose
/-! The claims for the holder, from `Blinding`. -/
open ENNReal
namespace Sylvanite.Ind.Holder
open Final Final.Model Final.Scheme
variable {Q : Type} {R : Q → Type} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]
  {Leak : Type} {M : Model Q R} {S : Scheme Q R Leak} {X : S.ClientSim}

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem calls_nil {F : Face} {Λ : Leakage F} {α} (A : M.Adv (Obs Λ) (Obs.Ans Λ) α) :
    Calls A (Obs.weight fun _ => 0) 0 := (Calls.zero A).mono_weight fun q => by cases q <;> rfl

theorem holds {Γ : Play M Leak} {ideal ok work ε slack v tries}
    (h : Blinding X Γ ideal ok work ε slack v tries)
    (nil : ∀ e (B : M.Adv _ _ Bool), ideal e ⊤ ((fun _ => false) <$> B) = 0) :
    Holds X Γ ideal ok work ε slack v tries := by
  have hX := h.laws
  have z := fun e lim shows A => (congrArg (ideal e ⊤) (split_false (lim := lim) shows X.one A)).trans (nil e _)
  rintro (_ | _) hv lim u p n N T play errors fit bound
  · have c := h.plain _ _ _ _ _ _ _ _ (tied (lim := lim) (shows := false) hX id)
    have e : bound = ε n.start n T + ε 0 n T + slack N + 0 := by simp [bound]
    refine ⟨fun A a => e ▸ c.obs A (n, N, T) 0 ⟨a.1, a.2.1⟩ (calls_nil A),
      fun A a => e ▸ c.swap A (n, N, T) 0 fun b => ⟨⟨(a b).1, (a b).2.1⟩, calls_nil _⟩, fun A a => ?_⟩
    exact (c.split _ _ _ A (n, N, T) 0 ⟨a.1, a.2.1⟩ (calls_nil _)).trans_eq
      ((congrArg (· + _) (z ..)).trans ((zero_add _).trans e.symm))
  · have c := h.shown (hv rfl) (lim * (u + p)) _ _ _ _ _ _ _ _ (tied (lim := lim) (shows := true) hX id)
    have e : bound = tries (lim * (u + p)) T + ε n.start n T + ε 0 n T + slack N + 0 := (add_zero _).symm
    have s := fun A (a : fit A) => stops (lim := lim) true (a.2.2 rfl).1 (a.2.2 rfl).2
    refine ⟨fun A a => e ▸ c.obs A (n, N, T) 0 ⟨a.1, a.2.1, s A a⟩ (calls_nil A),
      fun A a => e ▸ c.swap A (n, N, T) 0 fun b => ⟨⟨(a b).1, (a b).2.1, s _ (a b)⟩, calls_nil _⟩, fun A a => ?_⟩
    exact (c.split _ _ _ A (n, N, T) 0 ⟨a.1, a.2.1, s _ a⟩ (calls_nil _)).trans_eq
      ((congrArg (· + _) (z ..)).trans ((zero_add _).trans e.symm))

end Sylvanite.Ind.Holder
