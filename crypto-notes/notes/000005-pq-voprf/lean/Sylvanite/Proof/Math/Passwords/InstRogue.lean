import Sylvanite.Proof.Math.Passwords.InstCore
import Sylvanite.Proof.Math.Passwords.HardenObl
import Sylvanite.Proof.Math.Passwords.HardenRogueBind
import Sylvanite.Proof.Math.Passwords.HardenRogueDeny
/-! The claims about a malicious hardening service from a simulation theorem. -/
open ENNReal
namespace Sylvanite.Pw.Harden
open Final Final.Model Final.Uc

variable {Leak α : Type} {M : Model Bytes H} (shape : Bytes → Option Shape)

def rogue_covered (win : ∀ {K St}, Shop K St → Bool) (U) : Covered (rogue shape win) Rogue.weights U where
  v := Rogue.cost
  u _ := 0
  costed a := have C := (rogue_costed shape win a).relax (Nat.zero_le a.rand)
    { I := fun _ => C.I 0, init := C.init, step := fun q _ s h => C.step q 0 s h, tick := fun n _ => C.tick n 0 }
  u_le _ := Nat.zero_le _
  none q := by cases q <;> simp [Rogue.cost]
  gen q := by cases q <;> simp [Rogue.cost, Rogue.weights]
  eval q := by cases q <;> simp [Rogue.cost, Rogue.weights]
  load q := by cases q <;> simp [Rogue.cost, Rogue.weights]
  start q := by cases q <;> simp [Rogue.cost, Rogue.weights]
  fin q := by cases q <;> simp [Rogue.cost, Rogue.weights]
  corrupt q := by cases q <;> simp [Rogue.cost, Rogue.weights]
  block q := by cases q <;> simp [Rogue.cost, Rogue.weights]

def blind_covered (b U) : Covered (oblivious shape b) Blind.weights U where
  v := Blind.cost
  u _ := 0
  costed a := have C := oblivious_costed shape b a
    { I := fun _ => C.I 0, init := C.init, step := fun q _ s h => C.step q 0 s h, tick := fun n _ => C.tick n 0 }
  u_le _ := Nat.zero_le _
  none q := by cases q <;> simp [Blind.cost]
  gen q := by cases q <;> simp [Blind.cost, Blind.weights]
  eval q := by cases q <;> simp [Blind.cost, Blind.weights]
  load q := by cases q <;> simp [Blind.cost, Blind.weights]
  start q := by cases q <;> simp [Blind.cost, Blind.weights]
  fin q := by cases q <;> simp [Blind.cost, Blind.weights]
  corrupt q := by cases q <;> simp [Blind.cost, Blind.weights]
  block q := by cases q <;> simp [Blind.cost, Blind.weights]

variable {shape} {Γ : Played M Leak} {S : Scheme Bytes H Leak} {hard : Stretch → Bytes → Bytes → Bytes} {a c : ℕ}
  {ver off : Bool} {o : Oprf M Leak} {L lossP lossR A B I}

theorem undeniable_of (h : Worlds hard Γ S a c true o Class.all off L lossP lossR I) : Undeniable Γ shape o :=
  fun Z b T ⟨hA, f⟩ => by
    obtain ⟨-, -, -, -, -, N⟩ := h _ _ _ f hA.pos
    simpa [Oprf.at'] using one_le (a := 0) (d := 0) (N rfl rfl (denying_linear _) trivial (rogue_covered ..) hA)
      ((denying_zero S hard _ shape (Effect.pointwise ..) Z).le.trans zero_le)

theorem binding_of {ok} (hM : M.Pointwise ok) (u : Terms L lossP A B) (hc : CollB M L.coll) (hs : SearchB M L.search)
    {cL cB cF} (hS : S.ClientCosts cL cB cF) (ha : 1 ≤ a) (h : cL + 2 * cB + 2 * cF + 4 ≤ 2 * c + 6) :
    Binding (fun g => g.play (M := M) S hard) shape (rogueWork a c) fun _ T => 2 * A T := fun Z b hA => by
  have w : b.hash + (cL + 2 * cB + 2 * cF + 4) * b.calls + 2 ≤ rogueWork a c b := by unfold rogueWork; nlinarith
  exact (binding_le S hard shape hM hc hs hS hA.hash hA.calls).trans
    ((add_le_add (u.coll w) (u.search w)).trans_eq (two_mul _).symm)

end Sylvanite.Pw.Harden
