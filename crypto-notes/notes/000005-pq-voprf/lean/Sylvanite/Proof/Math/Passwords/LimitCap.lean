import Sylvanite.Proof.Math.Passwords.LimitInst
import Sylvanite.Proof.Math.Passwords.InstUses
import Sylvanite.Spec.Passwords.LimitClaims
/-! From terms with `tries` to terms for at most `R` refused responses. -/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Uc Nizk Quantum

section
variable {Leak : Type} {M : Model Bytes H} (hard : Stretch → Bytes → Bytes → Bytes)
/-- For environments that stop after `R` refusals, the two terms are equal. -/
def Oprf.Caps (o' o : Oprf M Leak) (R : ℕ) : Prop := o'.fits = o.fits ∧
  ∀ {G RG α} (g : Game G RG α) (A : Adv M Leak G RG α) n k T, Stops (env hard g A) R →
    o'.err g A n k T = o.err g A n k T
theorem Oprf.Caps.refl (o : Oprf M Leak) (R) : o.Caps hard o R := ⟨rfl, fun _ _ _ _ _ _ => rfl⟩

variable {hard} {o' o : Oprf M Leak} {R : ℕ} (h : o'.Caps hard o R) {G G' α : Type} {RG : G → Type} {RG' : G' → Type}
  {F : Front G RG G' RG'} {w : Weights G} {w' : Weights G'} {A : Adv M Leak G' RG' α} {b T}
include h
theorem Oprf.Caps.covers (l : F.Light w w') (c : o.Covers w' b T A) : o'.Covers w b T (F.adv A) := by
  obtain ⟨x, y, z⟩ := F.bounds l c.1
  exact ⟨x, by rw [h.1, y, z]; exact c.2⟩
theorem Oprf.Caps.at' {g : Game G RG α} (s : (g.through F).Sparing R) :
    o'.at' w b T g (F.adv A) = o.at' w b T g (F.adv A) := h.2 _ _ _ _ _ (s.stops hard A)
end

variable {Leak : Type} {P : Params} {C : Consts P} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K]
  {c : ClientCfg P K} {k : KeyCfg P} (f : ℕ → Leak) (hard : Stretch → Bytes → Bytes → Bytes) (R : ℕ)

theorem caps_rom [Nonempty (Fin (C.suite (proofs C.hashes c k)).P.m)] (D : Data C (proofs C.hashes c k)) (κ) :
    (D.limOprf f hard R κ).Caps hard ((D.verOprf f hard κ).cap R) R :=
  ⟨rfl, fun g A n k T s => by
    have e : tries R n (env hard g A) = min R n.finish := if_pos s
    simp only [limOprf, verOprf, oprfOf, Oprf.cap, e, bound]⟩

end Sylvanite.Pw
